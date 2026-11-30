# Reducing Sharded Memory Usage

On AWS Lambda (10,240 MB limit), 16 shards of full Mathlib peaked at 9.4–10.17 GB because each shard imported all
11,190 modules at `OLeanLevel.private` (`33,570` `.olean` / `.olean.server` / `.olean.private` files), plus `.ir` /
`.ir.sig` files where `importModules` loaded them. This note records what `leanchecker-inc` already cuts and how
remote sharding (`leanmr/src/leanmr/check_shard.py`) can cut shard RSS well below 6 GB.

## 1. Measured savings on `Lean` (`v4.37.0-rc1`, 224,589 constants)

### Toolchain artifact breakdown (`v4.37.0-rc1/lib/lean`)

| File type | Count | Disk size | Needed by `leanchecker-inc`? |
|---|---:|---:|---|
| `.olean` (exported) | 2,657 | 376.1 MiB | Yes |
| `.olean.server` | 2,654 | 32.9 MiB | Required by `ImportArtifacts.oleanParts` when `.olean.private` is present |
| `.olean.private` | 2,654 | 1,415.5 MiB | Only for modules checked by this shard (or `import all` / non-`module`) |
| `.ir` | 2,654 | 445.0 MiB | **No** (kernel never executes IR) |
| `.ir.sig` | 2,654 | 0.6 MiB | **No** |

### Omitting `.ir` / `.ir.sig` (`withImportModulesNoIR` in `IncCheck/Main.lean`)

`withImportModulesNoIR` passes `NameMap ImportArtifacts` to `Lean.importModules` with empty IR arrays (`#[oleanParts, #[]]`).
`ImportedModule.irData?` falls back to `mainModule?`, so no `.ir` or `.ir.sig` `CompactedRegion` is mapped:

| Run (`Lean`, `--no-store --no-id-cache`) | Before (Milestone 2) | After (no-IR) | RSS delta |
|---|---:|---:|---:|
| `Lean -j 1` | 1,803 MB (1,802,724 KB) | 1,613 MB (1,613,256 KB) | **−189 MB (−10.5%)** |
| `Lean -j 8` | 2,070 MB (2,070,492 KB) | 1,890 MB (1,890,032 KB) | **−180 MB (−8.7%)** |

### Closure-aware sharding (`--check-modules FILE`)

When `--check-modules FILE` is given without positional `MODULE` arguments, `leanchecker-inc` imports only the
transitive closure of the modules listed in `FILE`, checks those modules, and assumes the rest. Partitioning `Lean`'s
2,484 imported modules into 4 prefix/topological groups (`Init`, `Std`, first half of `Lean.*`, second half of `Lean.*`)
and merging their stores:

| Shard | Modules | Constants imported | Checked (defns/thms, blocks) | Peak RSS | Wall |
|---|---:|---:|---|---:|---:|
| `s0` (`Init.*`, default `-j`) | 678 | 69,422 | 66,674 decls, 614 blocks | **613 MB** (613,052 KB) | 56.6 s |
| `s1` (`Std.*`, default `-j`) | 504 | 117,262 | 50,631 decls, 459 blocks | **948 MB** (948,440 KB) | 53.6 s |
| `s2` (`Lean.*` half 1, default `-j`) | 651 | 179,710 | 57,655 decls, 1,360 blocks | **1,146 MB** (1,146,056 KB) | 52.3 s |
| `s3` (`Lean.*` half 2, `-j 1`, `nice 19`) | 651 | 224,589 | 33,448 decls, 732 blocks | **1,433 MB** (1,433,280 KB) | 63.9 s |
| Merged full `Lean` run (`-j 1`, `nice 19`) | 2,484 | 224,589 | replay 1.7 s (211,565 stored verdicts) | 1,434 MB (1,433,520 KB) | 57.2 s |

## 2. Blueprint: omitting `.olean.private` for non-owned `module`-system modules

In `Lean`, `.olean.private` accounts for **77%** of `.olean*` disk bytes (`1,415.5 MiB` of `1,824.5 MiB`). For a remote
shard checking only its assigned `module`-system modules, non-owned modules imported without `import all` can omit
`.olean.private` (and `.olean.server`) via `ImportArtifacts`, subject to the two requirements below:

1. **Public weakening changes check keys:** In `M.olean` (exported level), public theorems become `.axiomInfo` and
   non-`@[expose]` definitions omit their bodies (`is_delta` / `interfaceId` sees less). Therefore, a shard that omits
   `M.olean.private` cannot re-derive `M`'s `interfaceId`s from `M.olean` alone—its owned declarations must look up
   `M`'s precomputed `interfaceId`s from the full `ids.bin` staged alongside the closure (which `leanmr.check_shard`
   already ships in `/tmp/lean/bin/ids.bin`).
2. **Which modules must keep `.olean.private`:**
   - Every module owned by the shard (so its theorems, private definitions, and proofs are present to replay).
   - Every module transitively imported via `import all` by an owned module, or imported by a non-`module` file
     (`!md.isModule`), because `importModules` / the kernel expects private bodies/proofs for those edges.
   - Any dependency whose non-`@[expose]` body is unfolded during kernel checking of an owned module is only needed
     when `import all` is used (which the rule above keeps).
3. **Soundness invariant (proof cycles):** A shard that omits `.olean.private` for assumed modules cannot observe
   cross-module proof cycles involving those modules in `onCycles`. That remains safe **only because** the sharding
   protocol requires a final full-closure run without `--shard` / `--check-modules` over the merged stores: that
   completion run loads all `.olean.private` parts, runs global `onCycles` across all 823k+ constants, excludes any
   cycle from `keys`, and sends any cyclic constant to the kernel, rejecting just like `leanchecker --fresh`.
