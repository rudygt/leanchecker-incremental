import IncCheck.Key
import IncCheck.Store
import IncCheck.Replay
import IncCheck.Shard
import IncCheck.Sha256
import IncCheck.IdCache

/-!
`leanchecker-inc` replays the given modules and everything they import into an empty kernel environment, like
`leanchecker --fresh`, and skips the kernel for declarations whose check key is in the verdict store.
-/

open Lean System

namespace IncCheck.Cli

/-- Where the store and the id cache live by default, relative to the project root. -/
def stateDir : FilePath := ".lake" / "leanchecker-inc"

def help : String := "leanchecker-inc: check a Lean project with Lean's kernel, reusing earlier verdicts

usage: lake exe leanchecker-inc [OPTIONS] [MODULE...]

Imports MODULE (default: the project's root module, from lake-manifest.json) and everything it imports, and replays
every declaration into an empty kernel environment, like `leanchecker --fresh`. A declaration whose check key is in
the verdict store is added without the kernel. After a run in which the kernel accepts everything, the new verdicts
are added to the store. Exit code 0: accepted. 1: the kernel rejected something. 2: usage error.

options:
  --store FILE          verdict store (default: .lake/leanchecker-inc/verdicts.bin)
  --no-store            check every declaration, and neither read nor write a store
  --no-record           read the store but do not add verdicts to it
  --prune               rewrite the store (and id cache) to keep only live verdicts/modules from this run
  --id-cache FILE       cache of declaration ids per module (default: .lake/leanchecker-inc/ids.bin)
  --no-id-cache         hash every declaration again
  -j, --threads N       threads for hashing .olean files and kernel replay (default: all hardware threads)
  --shard I/N           check only shard I of N (a weight-balanced partition of modules) and assume the rest.
                        A shard's result means nothing alone: the project is checked once a run without --shard
                        accepts with all the shards' stores merged. That run still checks declarations whose
                        check read a proof, which are never stored.
  --check-modules FILE  check only modules listed in FILE (one per line) and assume the rest; imports only their
                        closure when no MODULE is given
  -q, --quiet           print only the result
  -h, --help            show this text

diagnostics:
  --log-checked FILE  write the names of the declarations and inductive blocks the kernel checked
  --dump-keys FILE    write every check key as `name hex` lines
  --hash-only         compute the keys and stop before the replay

The store and the id cache are trusted: keep them where only this tool writes, and run with --no-store from time
to time."

structure Options where
  modules : Array Name := #[]
  store : Option FilePath := some (stateDir / "verdicts.bin")
  record : Bool := true
  prune : Bool := false
  idCache : Option FilePath := some (stateDir / "ids.bin")
  quiet : Bool := false
  help : Bool := false
  logChecked : Option FilePath := none
  dumpKeys : Option FilePath := none
  hashOnly : Bool := false
  /-- Check only shard `i` of `n`, as `(i, n)`. -/
  shard : Option (Nat × Nat) := none
  /-- Check only modules listed in this file and assume the rest. -/
  checkModules : Option FilePath := none
  /-- Threads for hashing `.olean` files and kernel replay. -/
  threads : Nat := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--store" :: p :: rest, o => parseArgs rest { o with store := some p }
  | "--no-store" :: rest, o => parseArgs rest { o with store := none }
  | "--no-record" :: rest, o => parseArgs rest { o with record := false }
  | "--prune" :: rest, o => parseArgs rest { o with prune := true }
  | "--id-cache" :: p :: rest, o => parseArgs rest { o with idCache := some p }
  | "--no-id-cache" :: rest, o => parseArgs rest { o with idCache := none }
  | "-q" :: rest, o | "--quiet" :: rest, o => parseArgs rest { o with quiet := true }
  | "-h" :: rest, o | "--help" :: rest, o => parseArgs rest { o with help := true }
  | "--log-checked" :: p :: rest, o => parseArgs rest { o with logChecked := some p }
  | "--dump-keys" :: p :: rest, o => parseArgs rest { o with dumpKeys := some p }
  | "--hash-only" :: rest, o => parseArgs rest { o with hashOnly := true }
  | "--shard" :: s :: rest, o => match (s.splitOn "/").map String.toNat? with
    | [some i, some n] =>
      if i < n then parseArgs rest { o with shard := some (i, n) }
      else .error s!"--shard expects I/N with I < N, got {s}"
    | _ => .error s!"--shard expects I/N, got {s}"
  | "--check-modules" :: p :: rest, o => parseArgs rest { o with checkModules := some p }
  | "-j" :: k :: rest, o | "--threads" :: k :: rest, o => match k.toNat? with
    | some j => parseArgs rest { o with threads := max 1 j }
    | none => .error s!"-j expects a number, got {k}"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"unknown option {arg}"
    else parseArgs rest { o with modules := o.modules.push arg.toName }

/-- The root module of the project in the current directory: its package name from `lake-manifest.json`,
capitalized, as `leanchecker` does. -/
def rootModule : IO Name := do
  let path : FilePath := "lake-manifest.json"
  unless ← path.pathExists do
    throw <| .userError "no MODULE given, and no lake-manifest.json here to find the project's root module"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let name ← IO.ofExcept <| json.getObjValAs? String "name"
  return name.capitalize.toName

/-- `1234567` as `1,234,567`. -/
def fmt (n : Nat) : String :=
  let rec go (cs : List Char) : List Char :=
    if cs.length ≤ 3 then cs else go (cs.take (cs.length - 3)) ++ [','] ++ cs.drop (cs.length - 3)
  termination_by cs.length
  String.ofList (go (toString n).toList)

def secs (ms : Nat) : String := s!"{ms / 1000}.{(ms % 1000) / 100} s"

def readModuleList (path : FilePath) : IO (Array Name) := do
  let content ← IO.FS.readFile path
  let mut mods := #[]
  for raw in content.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    mods := mods.push line.toName
  if mods.isEmpty then
    throw <| .userError s!"{path}: module list is empty"
  return mods

/-- Discover `.olean` (plus `.olean.server` and `.olean.private` when present) on the search path, omitting `.ir` and
`.ir.sig` files which the kernel never reads. Preserves `SearchPath` precedence (first directory wins). -/
def discoverOleanArtifacts : IO (NameMap ImportArtifacts) := do
  let sp ← searchPathRef.get
  let mut arts : NameMap ImportArtifacts := {}
  for dir in sp do
    unless ← dir.isDir do continue
    let files ← dir.walkDir
    let mut fileSet : Std.HashSet String := {}
    let mut oleans : Array FilePath := #[]
    for f in files do
      fileSet := fileSet.insert f.toString
      if f.extension == some "olean" then
        oleans := oleans.push f
    for mFile in oleans do
      if let some mod ← searchModuleNameOfFileName mFile [dir] then
        unless arts.contains mod do
          let sFile := OLeanLevel.server.adjustFileName mFile
          let pFile := OLeanLevel.private.adjustFileName mFile
          let oleanParts :=
            if fileSet.contains sFile.toString && fileSet.contains pFile.toString then
              #[mFile, sFile, pFile]
            else
              #[mFile]
          arts := arts.insert mod (.ofArrays #[oleanParts, #[]])
  return arts

unsafe def withImportModulesNoIR {α : Type} (imports : Array Import) (opts : Lean.Options)
    (act : Environment → IO α) (trustLevel : UInt32 := 0) : IO α := do
  let arts ← discoverOleanArtifacts
  let env ← importModules (loadExts := false) (arts := arts) imports opts trustLevel
  try act env finally env.freeRegions

unsafe def run (o : Options) : IO Unit := do
  let say (msg : String) : IO Unit := unless o.quiet do IO.eprintln s!"leanchecker-inc: {msg}"
  initSearchPath (← findSysroot)
  let checkModList ← match o.checkModules with
    | some p => pure (some (← readModuleList p))
    | none => pure none
  let modules ←
    if !o.modules.isEmpty then pure o.modules
    else if let some ms := checkModList then pure ms
    else pure #[← rootModule]
  let what := ", ".intercalate (modules.map toString).toList
  say s!"importing {what}"
  let t0 ← IO.monoMsNow
  withImportModulesNoIR (modules.map ({ module := · })) {} fun env => do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for (n, ci) in env.constants.map₁ do
      constants := constants.insert n ci
    let t1 ← IO.monoMsNow
    say s!"{fmt constants.size} constants imported in {secs (t1 - t0)}, computing declaration ids"
    let (decls, refs, inexact) ← match o.idCache with
      | some p =>
        let pruneIds := o.prune && o.record && o.shard.isNone && o.checkModules.isNone
        let c ← computeIdsCached env (← loadIdCache p) o.threads pruneIds
        if c.hashed > 0 || c.pruned > 0 || !(← p.pathExists) then
          saveIdCache p c.cache
        say s!"ids: {fmt c.reused} modules reused from the id cache, {fmt c.hashed} hashed"
        pure (c.decls, c.interfaces, c.inexact)
      | none =>
        let c ← computeIdsCached env {} o.threads
        pure (c.decls, c.interfaces, c.inexact)
    let pre? := keyPrefix refs constants.contains (← IO.getEnv "LEAN_NAT_MAX_SIZE")
    if pre?.isNone then
      say "a constant the kernel uses by name has no exact id, so every declaration will be checked"
    let mut keys : Std.HashMap Name ByteArray := {}
    if let some pre := pre? then
      for (n, d) in decls do
        keys := keys.insert n (checkKey pre d)
    -- An inductive block is the types of one `all` list, their constructors, and the recursors generated for them.
    let mut recursorsOf : Std.HashMap (List Name) (Array Name) := {}
    for (n, ci) in constants do
      if let .recInfo v := ci then
        recursorsOf := recursorsOf.insert v.all ((recursorsOf.getD v.all #[]).push n)
    -- The kernel names the auxiliary types of a nested inductive `_nested.<type>_<i>` while checking it, and rejects
    -- the block if a constant already has one of those names (`src/kernel/inductive.cpp`). A nested block that skips
    -- the kernel never meets that check, so it may skip only when no constant is named under `_nested`.
    let underNested := constants.keys.any (·.getRoot == `_nested)
    let mut blocks : Std.HashMap Name InductiveBlock := {}
    let mut unskippable : Array Name := #[]
    for (n, ci) in constants do
      if let .inductInfo v := ci then
        if v.all.head? == some n then
          let recursors := recursorsOf.getD v.all #[]
          let ctors := v.all.foldl (init := []) fun acc t => match constants[t]? with
            | some (.inductInfo tv) => acc ++ tv.ctors
            | _ => acc
          let members := (v.all ++ ctors ++ recursors.toList).toArray
          let generated := generatedRecursors v
          let complete := recursors.size == generated.length && generated.all recursors.contains
          -- The replay never compares an `unsafe` or `partial` constructor or recursor with the one the kernel
          -- generates, so a block may skip only if every member is safe.
          let safe := members.all fun m => (constants[m]?).any fun c => !c.isUnsafe && !c.isPartial
          let eligible := complete && safe && (v.numNested == 0 || !underNested)
          unless eligible do unskippable := unskippable.push n
          if eligible && members.all keys.contains then
            let key := blockKey (members.map fun m => (m, keys[m]!))
            for t in v.all do
              blocks := blocks.insert t { key, recursors }
    let t2 ← IO.monoMsNow
    if inexact > 0 then
      say s!"{fmt inexact} declarations have no exact key and will always be checked"
    unless unskippable.isEmpty do
      say s!"{fmt unskippable.size} inductive blocks will always be checked: they do not store exactly the recursors \
        the kernel generates, have an unsafe or partial member, or are nested while a constant is named under `_nested` \
        ({unskippable.toList.take 3})"
    if let some p := o.dumpKeys then
      let hex (b : ByteArray) : String := b.foldl (fun acc x =>
        let d := "0123456789abcdef".toList
        acc.push d[(x / 16).toNat]! |>.push d[(x % 16).toNat]!) ""
      IO.FS.writeFile p <| String.join <| (keys.toList.map fun (n, k) => s!"{n} {hex k}\n").mergeSort (· ≤ ·)
    if o.hashOnly then
      IO.println s!"{what}: {fmt keys.size} keys for {fmt constants.size} constants in {secs (t2 - t0)}"
      return
    let store ← match o.store with
      | some p => loadStore p
      | none => pure {}
    -- A shard treats the verdicts of the other shards' declarations as stored. A key counts as assumed only if no
    -- declaration of this shard has it: identical declarations share a key, and each key must be checked somewhere.
    let s ← match o.shard, checkModList with
      | some (i, n), _ =>
        let modToShard := assignModules env constants keys blocks n
        let others := assumedKeys constants keys blocks (fun c => modToShard.getD (moduleOf env c) 0 == i) store.contains
        let shardStore := others.fold (init := store) (·.insert ·)
        say s!"shard {i}/{n}: assuming {fmt others.size} keys of other shards"
        say s!"keys computed in {secs (t2 - t1)}, {fmt shardStore.size} stored verdicts, replaying into the kernel"
        replay constants keys shardStore (← mkEmptyEnvironment).toKernelEnv blocks
      | none, some ms =>
        let checkSet := ms.foldl (init := ({} : NameSet)) (·.insert ·)
        let others := assumedKeys constants keys blocks (fun c => checkSet.contains (moduleOf env c)) store.contains
        let shardStore := others.fold (init := store) (·.insert ·)
        say s!"check-modules: checking {fmt checkSet.size} modules, assuming {fmt others.size} keys of other modules"
        say s!"keys computed in {secs (t2 - t1)}, {fmt shardStore.size} stored verdicts, replaying into the kernel"
        replay constants keys shardStore (← mkEmptyEnvironment).toKernelEnv blocks
      | none, none =>
        let parallelThreshold : Nat := 200
        let (uncachedUnits, uncachedMods, storedSingle, storedBlocks) := countWork env constants keys blocks store
        let numWorkers := if o.threads > 1 && uncachedUnits > parallelThreshold then
          min o.threads (max 1 (uncachedUnits / 50))
        else 1
        if numWorkers > 1 then
          let workerAssumed :=
            if uncachedMods ≥ numWorkers * 2 then
              let modToShard := assignModules env constants keys blocks numWorkers store.contains
              (Array.range numWorkers).map fun i =>
                assumedKeys constants keys blocks (fun c => modToShard.getD (moduleOf env c) 0 == i) store.contains
            else
              let unitToShard := assignUnits constants keys blocks numWorkers store.contains
              (Array.range numWorkers).map fun i =>
                assumedKeys constants keys blocks (fun c => unitToShard.getD c 0 == i) store.contains
          let shareBase := !store.isEmpty && uncachedUnits * 20 < storedSingle + storedBlocks
          say s!"keys computed in {secs (t2 - t1)}, {fmt store.size} stored verdicts, replaying into the kernel ({numWorkers} threads)"
          replayParallel constants keys store blocks workerAssumed shareBase
        else
          say s!"keys computed in {secs (t2 - t1)}, {fmt store.size} stored verdicts, replaying into the kernel"
          replay constants keys store (← mkEmptyEnvironment).toKernelEnv blocks
    let t3 ← IO.monoMsNow
    unless s.readProofs.isEmpty do
      say s!"{fmt s.readProofs.size} checks read a theorem's proof, so their verdicts are not stored \
        ({s.readProofs.toList.take 3})"
    if let some p := o.logChecked then
      let lines := s.checkedNames.toList.map (·.toString) ++ s.checkedBlocks.toList.map (s!"inductive {·}")
      IO.FS.writeFile p <| String.join <| (lines.map (· ++ "\n")).mergeSort (· ≤ ·)
    let recorded := o.record && o.store.isSome
    -- Declarations with identical content share a key, so keep each new key once.
    let (newKeys, _) := s.accepted.foldl (init := (#[], store)) fun (acc, seen) k =>
      if seen.contains k then (acc, seen) else (acc.push k, seen.insert k)
    let mut storeMsg := ""
    if recorded then
      if let some p := o.store then
        if o.prune then
          let allAccepted := s.accepted.foldl (init := store) (·.insert ·)
          let mut keptKeys : Array ByteArray := #[]
          let mut keptSeen : Std.HashSet ByteArray := {}
          for (c, ci) in constants do
            if ci.isUnsafe || ci.isPartial then continue
            let k? :=
              if isSingleDecl ci then keys[c]?
              else match ci with
                | .inductInfo v => if v.all.head? == some c then blocks[c]?.map (·.key) else none
                | _ => none
            if let some k := k? then
              if allAccepted.contains k && !keptSeen.contains k then
                keptSeen := keptSeen.insert k
                keptKeys := keptKeys.push k
          writeStore p keptKeys
          let pruned := store.size + newKeys.size - keptKeys.size
          storeMsg := s!"; {fmt keptKeys.size} verdicts stored ({fmt pruned} pruned)"
        else
          appendStore p newKeys
          storeMsg := s!"; {fmt newKeys.size} new verdicts stored"
    IO.println s!"{what}: accepted. The kernel checked {fmt s.checkedNames.size} definitions and theorems and \
      {fmt s.checkedBlocks.size} inductive blocks \
      (and {fmt (s.checked - s.checkedNames.size - s.checkedBlocks.size)} quotient declarations), and skipped {fmt s.skipped} declarations and \
      {fmt s.skippedBlocks} inductive blocks with stored verdicts{storeMsg} ({secs (t3 - t0)})."

end IncCheck.Cli

open IncCheck.Cli in
unsafe def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"leanchecker-inc: {e}\nRun with --help for usage."
    return 2
  | .ok o =>
    if o.help then
      IO.println help
      return 0
    if o.prune && o.shard.isSome then
      IO.eprintln "leanchecker-inc: --prune cannot be used with --shard\nRun with --help for usage."
      return 2
    if o.prune && o.checkModules.isSome then
      IO.eprintln "leanchecker-inc: --prune cannot be used with --check-modules\nRun with --help for usage."
      return 2
    if o.shard.isSome && o.checkModules.isSome then
      IO.eprintln "leanchecker-inc: --shard cannot be used with --check-modules\nRun with --help for usage."
      return 2
    try
      run o
      return 0
    catch e =>
      IO.eprintln s!"leanchecker-inc: the check failed.\n{e}"
      return 1
