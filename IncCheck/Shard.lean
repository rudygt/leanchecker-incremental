import IncCheck.Replay

/-!
# Deterministic weight-balanced sharding

Partitions modules (or, when uncached work is concentrated in few modules, individual declarations and inductive
blocks) into `n` buckets by descending estimated check weight, using `Expr.approxDepth` as a fast `O(1)` proxy. Every
shard computes the exact same partition from `env` alone with no coordination. Inductive blocks are always assigned as
a whole on their head type `v.all.head?`, so a block is never split across shards.
-/

open Lean

namespace IncCheck

def isSingleDecl : ConstantInfo → Bool
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => true
  | _ => false

/-- Fast `O(1)` proxy for kernel check cost using term depth. -/
def declWeight (ci : ConstantInfo) : Nat :=
  let valDepth := match ci.value? (allowOpaque := true) with
    | some v => v.approxDepth.toNat
    | none => 0
  1 + ci.type.approxDepth.toNat + valDepth

/-- Estimated check cost of an inductive block (types, constructors, and recursors). -/
def blockWeight (constants : Std.HashMap Name ConstantInfo) (v : InductiveVal) (recursors : Array Name) : Nat :=
  Id.run do
    let mut w := 10
    for t in v.all do
      if let some ci@(.inductInfo tv) := constants[t]? then
        w := w + declWeight ci
        for ctor in tv.ctors do
          if let some cci := constants[ctor]? then
            w := w + declWeight cci
    for r in recursors do
      if let some rci := constants[r]? then
        w := w + declWeight rci
    return w

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => .anonymous

/-- Greedy LPT bin-packing into `n` buckets: heaviest items first, tie-broken deterministically by name. -/
def packBuckets (items : Array (Name × Nat)) (n : Nat) : Std.HashMap Name Nat := Id.run do
  let mut out : Std.HashMap Name Nat := {}
  if n ≤ 1 then
    for (name, _) in items do
      out := out.insert name 0
    return out
  let sorted := items.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else Name.cmp a.1 b.1 == .lt
  let mut loads := Array.replicate n 0
  for (name, w) in sorted do
    let mut best := 0
    let mut bestLoad := loads[0]!
    for i in [1:n] do
      let l := loads[i]!
      if l < bestLoad then
        best := i
        bestLoad := l
    loads := loads.set! best (bestLoad + w)
    out := out.insert name best
  return out

/-- Assign each module with unskipped work to one of `n` shards by total estimated weight.
External `--shard` runs pass `skip := fun _ => false` so every shard computes the exact same partition from `env`
regardless of its local verdict store. -/
def assignModules (env : Environment) (constants : Std.HashMap Name ConstantInfo)
    (keys : Std.HashMap Name ByteArray) (blocks : Std.HashMap Name InductiveBlock)
    (n : Nat) (skip : ByteArray → Bool := fun _ => false) : Std.HashMap Name Nat := Id.run do
  let mut modWeights : Std.HashMap Name Nat := {}
  for (c, ci) in constants do
    if isSingleDecl ci then
      if let some k := keys[c]? then
        unless skip k do
          let m := moduleOf env c
          modWeights := modWeights.insert m (modWeights.getD m 0 + declWeight ci)
    else if let .inductInfo v := ci then
      if v.all.head? == some c then
        if let some b := blocks[c]? then
          unless skip b.key do
            let m := moduleOf env c
            modWeights := modWeights.insert m (modWeights.getD m 0 + blockWeight constants v b.recursors)
  return packBuckets modWeights.toArray n

/-- Assign individual declarations and inductive blocks (by head type) to `n` buckets when uncached work is
concentrated in too few modules for module-level balancing. -/
def assignUnits (constants : Std.HashMap Name ConstantInfo) (keys : Std.HashMap Name ByteArray)
    (blocks : Std.HashMap Name InductiveBlock) (n : Nat)
    (skip : ByteArray → Bool := fun _ => false) : Std.HashMap Name Nat := Id.run do
  let mut units : Array (Name × Nat) := #[]
  for (c, ci) in constants do
    if isSingleDecl ci then
      if let some k := keys[c]? then
        unless skip k do
          units := units.push (c, declWeight ci)
    else if let .inductInfo v := ci then
      if v.all.head? == some c then
        if let some b := blocks[c]? then
          unless skip b.key do
            units := units.push (c, blockWeight constants v b.recursors)
  return packBuckets units n

/-- Keys of declarations and inductive blocks outside this shard (`!inShard`), excluding any key already in
`alreadyStored` or also belonging to a unit inside this shard. -/
def assumedKeys (constants : Std.HashMap Name ConstantInfo) (keys : Std.HashMap Name ByteArray)
    (blocks : Std.HashMap Name InductiveBlock) (inShard : Name → Bool)
    (alreadyStored : ByteArray → Bool := fun _ => false) : Std.HashSet ByteArray := Id.run do
  let mut mine : Std.HashSet ByteArray := {}
  for (c, ci) in constants do
    if isSingleDecl ci then
      if inShard c then
        if let some k := keys[c]? then
          unless alreadyStored k do
            mine := mine.insert k
    else if let .inductInfo v := ci then
      if v.all.head? == some c && inShard c then
        if let some b := blocks[c]? then
          unless alreadyStored b.key do
            mine := mine.insert b.key
  let mut others : Std.HashSet ByteArray := {}
  for (c, ci) in constants do
    if isSingleDecl ci then
      unless inShard c do
        if let some k := keys[c]? then
          unless alreadyStored k || mine.contains k do
            others := others.insert k
    else if let .inductInfo v := ci then
      if v.all.head? == some c && !inShard c then
        if let some b := blocks[c]? then
          unless alreadyStored b.key || mine.contains b.key do
            others := others.insert b.key
  return others

/-- Returns `(uncachedUnits, uncachedModuleCount, storedSingleCount, storedBlockCount)`. -/
def countWork (env : Environment) (constants : Std.HashMap Name ConstantInfo)
    (keys : Std.HashMap Name ByteArray) (blocks : Std.HashMap Name InductiveBlock)
    (store : Std.HashSet ByteArray) : Nat × Nat × Nat × Nat := Id.run do
  let mut uncachedUnits := 0
  let mut uncachedMods : NameSet := {}
  let mut storedSingle := 0
  let mut storedBlocks := 0
  for (c, ci) in constants do
    if ci.isUnsafe || ci.isPartial then continue
    if isSingleDecl ci then
      match keys[c]? with
      | some k =>
        if store.contains k then
          storedSingle := storedSingle + 1
        else
          uncachedUnits := uncachedUnits + 1
          uncachedMods := uncachedMods.insert (moduleOf env c)
      | none =>
        uncachedUnits := uncachedUnits + 1
        uncachedMods := uncachedMods.insert (moduleOf env c)
    else if let .inductInfo v := ci then
      if v.all.head? == some c then
        match blocks[c]? with
        | some b =>
          if store.contains b.key then
            storedBlocks := storedBlocks + 1
          else
            uncachedUnits := uncachedUnits + 1
            uncachedMods := uncachedMods.insert (moduleOf env c)
        | none =>
          uncachedUnits := uncachedUnits + 1
          uncachedMods := uncachedMods.insert (moduleOf env c)
  return (uncachedUnits, uncachedMods.size, storedSingle, storedBlocks)

end IncCheck
