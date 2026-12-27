#!/usr/bin/env python3
"""
AST, Orthogonality, and Cleanroom Hygiene Audit for C_81a v2 Verifiers.

Enforces:
  1. Strict import whitelists:
       V1 <= {__future__, fractions, json, pathlib, sys, time}
       V2 <= {__future__, json, pathlib, sys, time}  (NO fractions/math/decimal/ast/re/bisect)
  2. Zero shared top-level function or class names outside main() between V1 and V2.
  3. Zero floating-point literals, zero float() calls, zero ast.Div ('/'), zero assert statements
     in BOTH V1 and V2.
  4. Pure LF line endings (0 CR bytes), zero em/en dashes (U+2013/U+2014), zero '@' handles,
     zero local absolute paths across all cleanroom repo text files.
"""
from __future__ import annotations

import ast
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent
V1_PATH = ROOT / "verify_c81a_v2_v1.py"
V2_PATH = ROOT / "verify_c81a_v2_v2.py"

V1_ALLOWED = {"__future__", "fractions", "json", "pathlib", "sys", "time"}
V2_ALLOWED = {"__future__", "json", "pathlib", "sys", "time"}

TEXT_EXTS = {".py", ".md", ".json", ".txt", ".cff", ""}
LOCAL_PATH_RE = re.compile(r"(?:[A-Za-z]:\\Users\\|/Users/|/home/|/tmp/)")
HANDLE_RE = re.compile(r"(?:^|[\s(])@[A-Za-z0-9_-]+")


def audit_verifier_ast(path: pathlib.Path, allowed_imports: set[str]) -> tuple[set[str], list[str]]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    errors: list[str] = []
    defs: set[str] = set()

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name != "main":
                defs.add(node.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod not in allowed_imports:
                    errors.append(f"{path.name}:L{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod not in allowed_imports:
                errors.append(f"{path.name}:L{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            errors.append(f"{path.name}:L{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                errors.append(f"{path.name}:L{node.lineno}: forbidden float() call")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            errors.append(f"{path.name}:L{node.lineno}: forbidden ast.Div ('/') operator")
        elif isinstance(node, ast.Assert):
            errors.append(f"{path.name}:L{node.lineno}: forbidden assert statement")

    return defs, errors


def audit_hygiene(root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    for p in sorted(root.iterdir()):
        if p.is_dir() or p.name.startswith(".") and p.name != ".gitignore":
            continue
        if p.suffix not in TEXT_EXTS and p.name not in ("LICENSE", ".gitignore"):
            continue
        raw = p.read_bytes()
        if b"\r" in raw:
            errors.append(f"{p.name}: contains CR byte(s)")
        text = raw.decode("utf-8")
        if "\u2014" in text or "\u2013" in text:
            errors.append(f"{p.name}: contains em/en dash (U+2013/U+2014)")
        if p.name != "audit_verifiers_ast.py" and LOCAL_PATH_RE.search(text):
            errors.append(f"{p.name}: contains local filesystem path")
        if p.name != "audit_verifiers_ast.py" and HANDLE_RE.search(text):
            errors.append(f"{p.name}: contains '@'-handle token")
    return errors


def main() -> int:
    v1_defs, e1 = audit_verifier_ast(V1_PATH, V1_ALLOWED)
    v2_defs, e2 = audit_verifier_ast(V2_PATH, V2_ALLOWED)
    shared = sorted(v1_defs & v2_defs)
    errors = e1 + e2
    if shared:
        errors.append(f"shared non-main definitions between V1 and V2: {shared}")
    errors.extend(audit_hygiene(ROOT))

    if errors:
        for err in errors:
            print("AUDIT_FAIL:", err)
        return 1

    print(
        f"AUDIT_PASS: V1_defs={len(v1_defs)} V2_defs={len(v2_defs)} "
        f"shared_non_main=0 zero_floats=True zero_div=True zero_assert=True hygiene=CLEAN"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
