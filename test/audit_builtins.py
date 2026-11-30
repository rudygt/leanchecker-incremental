"""Audit Lean's kernel constant-name lookups, FFI hooks, and environment variables.

Usage:
  python3 test/audit_builtins.py                # verify IncCheck/Key.lean matches docs/kernel-builtins.md
  python3 test/audit_builtins.py LEAN4_SRC_DIR  # also scan Lean's src/kernel/ and src/Lean/Expr.lean
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KEY_LEAN = ROOT / "IncCheck/Key.lean"
DOC_MD = ROOT / "docs/kernel-builtins.md"

# Names appearing in src/kernel/ that are NOT kernel-assumed constants (with explicit reasons).
EXEMPT_NAMES: dict[str, str] = {
    "Eq": "read only by add_quot, and Quot always goes to the kernel",
    "outParam": "stripped from inductive types by name only (declaration mentions it)",
    "semiOutParam": "stripped from inductive types by name only (declaration mentions it)",
    "optParam": "stripped from inductive types by name only (declaration mentions it)",
    "autoParam": "stripped from inductive types by name only (declaration mentions it)",
    "_nested": "prefix for auxiliary types of nested inductives (guarded by underNested)",
    "_ind_fresh": "internal fresh name generator prefix for inductive elaboration",
    "_nested_fresh": "internal fresh name generator prefix for nested inductives",
    "_kernel_fresh": "internal fresh name generator prefix in type_checker",
    "dontcare": "internal dummy placeholder expr in type_checker",
    "__expr_for_default_constructor__": "internal default-constructor dummy expr in expr.cpp",
    "rec": "suffix appended by mk_rec_name (covered by generatedRecursors)",
    "trace": "trace option prefix in src/kernel/trace.cpp",
    "a": "default binder name in src/kernel/expr.cpp (kernel ignores binder names)",
    "u": "universe parameter name in src/kernel/quot.cpp / inductive.cpp",
    "v": "universe parameter name in src/kernel/quot.cpp",
}

DOC_EXEMPTIONS = ("Eq", "outParam", "semiOutParam", "optParam", "autoParam", "_nested")

ALLOWED_EXTERNS = {
    "lean_environment_add",
    "lean_environment_find",
    "lean_environment_mark_quot_init",
    "lean_environment_quot_init",
    "lean_kernel_record_unfold",
    "lean_kernel_get_diag",
    "lean_kernel_set_diag",
    "lean_kernel_diag_is_enabled",
    "lean_lit_type",
    "lean_expr_consume_type_annotations",
    "lean_expr_hash",
    "lean_expr_has_fvar",
    "lean_expr_has_expr_mvar",
    "lean_expr_has_level_mvar",
    "lean_expr_has_level_param",
    "lean_expr_loose_bvar_range",
    "lean_expr_mk_lit",
    "lean_expr_mk_mdata",
    "lean_expr_mk_proj",
    "lean_expr_mk_bvar",
    "lean_expr_mk_fvar",
    "lean_expr_mk_const",
    "lean_expr_mk_app",
    "lean_expr_mk_sort",
    "lean_expr_mk_lambda",
    "lean_expr_mk_forall",
    "lean_expr_mk_let",
    "lean_expr_is_have",
    "lean_expr_binder_info",
    "lean_reducibility_hints_get_height",
    "lean_axiom_val_is_unsafe",
    "lean_mk_definition_val",
    "lean_definition_val_get_safety",
    "lean_opaque_val_is_unsafe",
    "lean_mk_quot_val",
    "lean_mk_inductive_val",
    "lean_inductive_val_is_rec",
    "lean_inductive_val_is_unsafe",
    "lean_inductive_val_is_reflexive",
    "lean_mk_constructor_val",
    "lean_constructor_val_is_unsafe",
    "lean_mk_recursor_val",
    "lean_recursor_k",
    "lean_recursor_is_unsafe",
    "lean_mk_inductive_decl",
    "lean_is_unsafe_inductive_decl",
    "lean_mk_local_decl",
    "lean_mk_let_decl",
    "lean_local_decl_binder_info",
    "lean_mk_empty_local_ctx",
    "lean_local_ctx_num_indices",
    "lean_local_ctx_mk_local_decl",
    "lean_local_ctx_mk_let_decl",
    "lean_local_ctx_find",
    "lean_level_hash",
    "lean_level_depth",
    "lean_level_has_mvar",
    "lean_level_has_param",
    "lean_level_mk_zero",
    "lean_level_mk_succ",
    "lean_level_mk_param",
    "lean_level_mk_max",
    "lean_level_mk_imax",
    "lean_level_instantiate_params",
    "lean_is_trace_class_enabled",
    "lean_io_eprint",
}

ALLOWED_ENV_VARS = {"LEAN_NAT_MAX_SIZE"}


def parse_key_builtins() -> list[str]:
    text = KEY_LEAN.read_text(encoding="utf-8")
    m = re.search(r"def\s+kernelBuiltins\s*:\s*Array\s+Name\s*:=\s*#\[(.*?)\]", text, re.S)
    assert m, f"could not locate kernelBuiltins in {KEY_LEAN}"
    return re.findall(r"`+([A-Za-z_][A-Za-z0-9_.]*)", m.group(1))


def parse_doc_builtins() -> tuple[list[str], str]:
    text = DOC_MD.read_text(encoding="utf-8")
    names: list[str] = []
    for line in text.splitlines():
        if not line.startswith("|"):
            continue
        cols = [c.strip() for c in line.strip("|").split("|")]
        if len(cols) < 3 or cols[0] == "Constants" or set(cols[0]) <= set("-: "):
            continue
        names.extend(re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)`", cols[0]))
    return names, text


def parse_library_constants(lean_src: Path) -> dict[str, str]:
    """Map `get_<id>_name` to the dotted Lean constant name from src/library/constants.cpp."""
    cpp = lean_src / "src/library/constants.cpp"
    if not cpp.exists():
        return {}
    text = cpp.read_text(encoding="utf-8")
    vars_map: dict[str, str] = {}
    for var, parts in re.findall(r"(g_[a-zA-Z0-9_]+)\s*=\s*new\s+name\s*\{([^}]+)\}", text):
        comps = re.findall(r'"([^"]+)"', parts)
        if comps:
            vars_map[var] = ".".join(comps)
    fn_map: dict[str, str] = {}
    for fn, var in re.findall(r"name\s+const\s*&\s*(get_[a-zA-Z0-9_]+_name)\s*\(\s*\)\s*\{\s*return\s*\*(g_[a-zA-Z0-9_]+)\s*;\s*\}", text):
        if var in vars_map:
            fn_map[fn] = vars_map[var]
    return fn_map


def parse_lean_expr_callbacks(lean_src: Path) -> set[str]:
    expr_lean = lean_src / "src/Lean/Expr.lean"
    if not expr_lean.exists():
        return set()
    text = expr_lean.read_text(encoding="utf-8")
    found: set[str] = set()
    for export_name in ("lean_lit_type", "lean_expr_consume_type_annotations"):
        m = re.search(rf'@\[export\s+{export_name}\]\s*\n(?:partial\s+)?def\s+(.*?)(?=\n\s*\n|\n(?:/--|@\[|def\s|private\s|public\s|end\s))', text, re.S)
        if m:
            body = m.group(1)
            # Also include Literal.type if lean_lit_type delegates to it
            if "Literal.type" in body:
                m2 = re.search(r"def\s+Literal\.type\b.*?\n(.*?)(?=\n\s*\n|\n@\[export\s+lean_lit_type\])", text, re.S)
                if m2:
                    body += "\n" + m2.group(1)
            found.update(re.findall(r"`+([A-Za-z_][A-Za-z0-9_.]*)", body))
    return found


def scan_kernel(lean_src: Path) -> tuple[set[str], set[str], set[str], list[str]]:
    kernel_dir = lean_src / "src/kernel"
    if not kernel_dir.is_dir():
        raise SystemExit(f"error: {kernel_dir} is not a directory")
    fn_map = parse_library_constants(lean_src)
    names: set[str] = set()
    externs: set[str] = set()
    env_vars: set[str] = set()
    errors: list[str] = []

    for path in sorted(kernel_dir.iterdir()):
        if path.suffix not in (".cpp", ".h"):
            continue
        text = path.read_text(encoding="utf-8")

        for parts in re.findall(r"(?:name|new_persistent_expr_const)\s*(?:\(\s*)?\{([^}]+)\}", text):
            comps = re.findall(r'"([^"]+)"', parts)
            if comps:
                names.add(".".join(comps))

        for pat in (
            r'new_persistent_expr_const\s*\(\s*"([^"]+)"\s*\)',
            r'\bname\s*\(\s*"([^"]+)"\s*\)',
            r'\benv\.get\s*\(\s*"([^"]+)"\s*\)',
            r'\bmk_const(?:ant)?\s*\(\s*"([^"]+)"',
        ):
            names.update(re.findall(pat, text))

        for fn in re.findall(r"(?<![.\w>&])\b(get_[a-zA-Z0-9_]+_name)\s*\(\s*\)(?!\s*(?:const)?\s*\{)", text):
            if fn in fn_map:
                names.add(fn_map[fn])
            else:
                errors.append(f"{path.name}: unmapped constant getter {fn}()")

        if re.search(r"\bmk_bool_true\s*\(", text):
            names.add("Bool.true")
        if re.search(r"\bmk_bool_false\s*\(", text):
            names.add("Bool.false")

        for ext in re.findall(r'extern\s+"C"(?!\s+LEAN_EXPORT)\s+[A-Za-z0-9_:*&\s]+?\b(lean_[a-zA-Z0-9_]+)\s*\(', text):
            externs.add(ext)

        for ev in re.findall(r'(?:getenv|read_nat_size_env)\s*\(\s*"([^"]+)"', text):
            env_vars.add(ev)

    names.update(parse_lean_expr_callbacks(lean_src))

    env_cpp = (kernel_dir / "environment.cpp").read_text(encoding="utf-8")
    if not re.search(r'extern\s+"C"\s+object\s*\*\s*lean_environment_add\s*\(\s*object\s*\*\s*,\s*object\s*\*\s*\)', env_cpp):
        errors.append("src/kernel/environment.cpp: expected 2-arg extern \"C\" object* lean_environment_add(object*, object*) not found")

    return names, externs, env_vars, errors


def main() -> int:
    key_builtins = parse_key_builtins()
    doc_builtins, doc_text = parse_doc_builtins()
    errors: list[str] = []

    if len(key_builtins) != len(set(key_builtins)):
        errors.append("IncCheck/Key.lean: duplicate entry in kernelBuiltins")
    if len(doc_builtins) != len(set(doc_builtins)):
        errors.append("docs/kernel-builtins.md: duplicate entry in table")
    if set(key_builtins) != set(doc_builtins):
        only_key = sorted(set(key_builtins) - set(doc_builtins))
        only_doc = sorted(set(doc_builtins) - set(key_builtins))
        errors.append(f"kernelBuiltins vs docs/kernel-builtins.md mismatch: only_key={only_key}, only_doc={only_doc}")
    for ex in DOC_EXEMPTIONS:
        if f"`{ex}`" not in doc_text:
            errors.append(f"docs/kernel-builtins.md: missing documented exemption `{ex}`")

    print(f"ok   docs/kernel-builtins.md matches IncCheck/Key.lean ({len(key_builtins)} builtins)")

    if len(sys.argv) > 1:
        lean_src = Path(sys.argv[1])
        names, externs, env_vars, scan_errs = scan_kernel(lean_src)
        errors.extend(scan_errs)

        key_set = set(key_builtins)
        unknown = sorted(n for n in names if n not in key_set and n not in EXEMPT_NAMES)
        if unknown:
            errors.append(f"kernel constant names missing from kernelBuiltins and EXEMPT_NAMES: {unknown}")

        bad_externs = sorted(e for e in externs if e not in ALLOWED_EXTERNS)
        if bad_externs:
            errors.append(f"unexpected extern \"C\" symbols in src/kernel/: {bad_externs}")

        bad_env = sorted(v for v in env_vars if v not in ALLOWED_ENV_VARS)
        if bad_env:
            errors.append(f"unexpected environment variables read in src/kernel/: {bad_env}")

        print(f"ok   scanned {lean_src / 'src/kernel'}: {len(names)} names ({len(names & key_set)} builtins, "
              f"{len(names & EXEMPT_NAMES.keys())} exempt), {len(externs)} externs, env={sorted(env_vars)}")

    for e in errors:
        print(f"FAIL {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
