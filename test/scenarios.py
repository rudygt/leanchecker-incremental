"""Edit the toy project, rebuild it, and check which declarations `leanchecker-inc` sends to the kernel.

Run from anywhere: `python3 test/scenarios.py [--id-cache]`. With `--id-cache` every check also reuses declaration ids through
`--id-cache`, so the scenarios cover the cached path. Every build and check runs under `nice -n 19`.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOY = ROOT / "test/toy"
WORK = ROOT / "test/work"
STORE = WORK / "scenarios.store"
LOG = WORK / "checked.txt"
IDS = WORK / "scenarios.ids"
USE_ID_CACHE = "--id-cache" in sys.argv
A, B, BAD = TOY / "Toy/A.lean", TOY / "Toy/B.lean", TOY / "Bad.lean"

BAD_SOURCE = """import Toy
import Lean
open Lean Elab Command

-- `1 = 2` with `Eq.refl 1` as its proof, added without a kernel check.
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  addDecl (.thmDecl { name := `bad, levelParams := [], type := ty, value := val })
"""


def sh(args: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(["nice", "-n", "19", *args], cwd=TOY, capture_output=True, text=True, **kw)


def build(target: str = "Toy") -> None:
    p = sh(["lake", "build", target])
    assert p.returncode == 0, p.stdout + p.stderr


def check(module: str = "Toy", record: bool = True, prune: bool = False) -> tuple[int, set[str], str]:
    args = ["lake", "exe", "leanchecker-inc", "--store", str(STORE), "--log-checked", str(LOG), module]
    if not record:
        args.insert(-1, "--no-record")
    if prune:
        args.insert(-1, "--prune")
    args[-1:-1] = ["--id-cache", str(IDS)] if USE_ID_CACHE else ["--no-id-cache"]
    LOG.unlink(missing_ok=True)
    p = sh(args)
    names = {line for line in LOG.read_text().splitlines() if line and not line.startswith("inductive ")} \
        if LOG.exists() else set()
    return p.returncode, names, (p.stdout + p.stderr).strip()


def id_counts(out: str) -> tuple[int, int]:
    m = re.search(r"ids: ([\d,]+) modules reused from the id cache, ([\d,]+) hashed", out)
    assert m, out
    return int(m.group(1).replace(",", "")), int(m.group(2).replace(",", ""))


def reset() -> None:
    A.write_text((TOY / "A.base").read_text())
    B.write_text((TOY / "B.base").read_text())
    BAD.unlink(missing_ok=True)


def edit(path: Path, old: str, new: str) -> None:
    text = path.read_text()
    assert old in text, old
    path.write_text(text.replace(old, new))


def scenario(title: str) -> None:
    print(f"\n== {title}", flush=True)


def main() -> None:
    WORK.mkdir(parents=True, exist_ok=True)
    STORE.unlink(missing_ok=True)
    IDS.unlink(missing_ok=True)
    reset()
    build()

    scenario("empty store: the kernel checks everything")
    code, names, out = check()
    print(out.splitlines()[0])
    assert code == 0 and len(names) > 60000 and "and skipped 0 declarations and 0 inductive blocks" in out, out

    # A check that read a theorem's proof stores no verdict, so it runs every time (docs/soundness.md). Lean v4.37's
    # kernel reads none in this project; v4.36's reads a few hundred, through recursors on proofs.
    scenario("same build again: only checks that read a proof are re-checked, no inductive blocks")
    code, always, out = check()
    reported = re.search(r"([\d,]+) checks read a theorem's proof", out)
    assert code == 0 and len(always) == (int(reported.group(1).replace(",", "")) if reported else 0), (always, out)
    assert "and 0 inductive blocks" in out, out
    print(f"checked: {len(always)} that read a proof")

    if USE_ID_CACHE:
        base_reused, base_hashed = id_counts(out)
        scenario("checking another module preserves untouched entries in the id cache")
        build("Collide.Good")
        code, _, out = check("Collide.Good")
        assert code == 0 and id_counts(out)[1] >= 1, out
        code, names, out = check("Toy")
        names -= always
        reused, hashed = id_counts(out)
        print(f"ids: {reused} reused, {hashed} hashed (baseline: {base_reused} reused, {base_hashed} hashed)")
        assert code == 0 and names == set(), (names, out)
        assert (reused, hashed) == (base_reused, base_hashed), ((reused, hashed), (base_reused, base_hashed), out)

    scenario("proof edit that elaborates to the same term up to binder names: nothing is re-checked")
    edit(A, "unfold double; omega", "show n + n = 2 * n; omega")
    build()
    code, names, out = check()
    names -= always
    print("checked:", sorted(names))
    assert code == 0 and names == set(), (names, out)

    scenario("proof of double_eq changed: only double_eq is re-checked, not the theorems that use it")
    edit(A, "show n + n = 2 * n; omega", "unfold double; exact (Nat.two_mul n).symm")
    build()
    code, names, out = check()
    names -= always
    print("checked:", sorted(names))
    assert code == 0 and names == {"double_eq"}, (names, out)

    scenario("body of double changed: its dependents are re-checked, Color is not")
    edit(A, "unfold double; exact (Nat.two_mul n).symm", "unfold double; omega")
    edit(A, "def double (n : Nat) : Nat := n + n", "def double (n : Nat) : Nat := 2 * n")
    build()
    code, names, out = check()
    names -= always
    print("checked:", sorted(names))
    must = {"double", "double_eq", "Box.twice", "twice_val", "quadruple", "quadruple_eq"}
    assert code == 0 and must <= names, (must - names, out)
    assert not any("olor" in n for n in names), names

    scenario("--prune drops dead verdicts and untouched id-cache entries while preserving live reuse")
    p_bad = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(STORE), "--prune", "--shard", "0/2", "Toy"])
    assert p_bad.returncode == 2, p_bad.stdout + p_bad.stderr
    before_store = STORE.stat().st_size
    before_ids = IDS.stat().st_size if USE_ID_CACHE else 0
    code, _, out = check(record=False, prune=True)
    assert code == 0 and STORE.stat().st_size == before_store, out
    code, _, out = check(prune=True)
    print(out.splitlines()[0])
    assert code == 0 and "pruned)" in out, out
    after_store = STORE.stat().st_size
    assert 0 < after_store < before_store and after_store % 32 == 0, (before_store, after_store)
    if USE_ID_CACHE:
        assert IDS.stat().st_size < before_ids, (before_ids, IDS.stat().st_size)
    code, names, out = check()
    names -= always
    assert code == 0 and names == set() and "and 0 inductive blocks" in out, (names, out)
    if USE_ID_CACHE:
        assert id_counts(out) == (base_reused, base_hashed), out

    scenario("a false theorem added without a kernel check is rejected, and nothing is recorded")
    BAD.write_text(BAD_SOURCE)
    build("Bad")
    before = STORE.stat().st_size
    code, names, out = check("Bad")
    print(out.splitlines()[-1] if out else "")
    assert code == 1 and "bad" in out, out
    assert STORE.stat().st_size == before, "a failed run must not append to the store"
    fresh = sh(["lake", "env", "leanchecker", "--fresh", "Bad"])
    assert fresh.returncode != 0, "official leanchecker --fresh should reject Bad too"

    scenario("balanced --shard 0/2 and 1/2 check balanced shares and merge cleanly")
    s0, s1, sm = WORK / "shard0.store", WORK / "shard1.store", WORK / "merged.store"
    for p in (s0, s1, sm):
        p.unlink(missing_ok=True)
    shard_counts = []
    for i, sp in enumerate((s0, s1)):
        p = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(sp), "--shard", f"{i}/2", "Toy"])
        out_s = (p.stdout + p.stderr).strip()
        assert p.returncode == 0, out_s
        m = re.search(r"The kernel checked ([\d,]+) definitions and theorems", out_s)
        assert m, out_s
        cnt = int(m.group(1).replace(",", ""))
        shard_counts.append(cnt)
        print(f"shard {i}/2 checked {cnt} definitions and theorems")
    total = sum(shard_counts)
    assert total > 60000, shard_counts
    for i, cnt in enumerate(shard_counts):
        assert 0.35 * total <= cnt <= 0.65 * total, (i, cnt, total)
    sm.write_bytes(s0.read_bytes() + s1.read_bytes())
    LOG.unlink(missing_ok=True)
    pm = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(sm), "--no-record",
             "--log-checked", str(LOG), "Toy"])
    out_m = (pm.stdout + pm.stderr).strip()
    assert pm.returncode == 0, out_m
    merged_names = {line for line in LOG.read_text().splitlines() if line and not line.startswith("inductive ")} \
        if LOG.exists() else set()
    merged_names -= always
    assert merged_names == set() and "and 0 inductive blocks" in out_m, (merged_names, out_m)

    reset()
    build()

    scenario("--check-modules imports only the listed closure and merges cleanly")
    m1, m2 = WORK / "m1.mods", WORK / "m2.mods"
    cm1, cm2, cm_merged = WORK / "cm1.store", WORK / "cm2.store", WORK / "cm_merged.store"
    for p in (cm1, cm2, cm_merged):
        p.unlink(missing_ok=True)
    m1.write_text("Toy.A\n")
    m2.write_text("Toy.B\nToy\n")
    LOG.unlink(missing_ok=True)
    p1 = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(cm1),
             "--log-checked", str(LOG), "--check-modules", str(m1)])
    out1 = (p1.stdout + p1.stderr).strip()
    assert p1.returncode == 0, out1
    n1 = {line for line in LOG.read_text().splitlines() if line and not line.startswith("inductive ")}
    assert {"double", "double_eq"} <= n1 and "quadruple" not in n1, n1
    LOG.unlink(missing_ok=True)
    p2 = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(cm2),
             "--log-checked", str(LOG), "--check-modules", str(m2)])
    out2 = (p2.stdout + p2.stderr).strip()
    assert p2.returncode == 0, out2
    n2 = {line for line in LOG.read_text().splitlines() if line and not line.startswith("inductive ")}
    assert {"quadruple", "quadruple_eq"} <= n2 and "double" not in n2, n2
    cm_merged.write_bytes(STORE.read_bytes() + cm1.read_bytes() + cm2.read_bytes())
    LOG.unlink(missing_ok=True)
    pm = sh(["lake", "exe", "leanchecker-inc", "--no-id-cache", "--store", str(cm_merged), "--no-record",
             "--log-checked", str(LOG), "Toy"])
    out_m = (pm.stdout + pm.stderr).strip()
    assert pm.returncode == 0, out_m
    merged_names = {line for line in LOG.read_text().splitlines() if line and not line.startswith("inductive ")} \
        if LOG.exists() else set()
    merged_names -= always
    assert merged_names == set() and "and 0 inductive blocks" in out_m, (merged_names, out_m)

    print("\nall scenarios passed")


if __name__ == "__main__":
    try:
        main()
    finally:
        reset()
        sys.stdout.flush()
