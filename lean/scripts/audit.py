#!/usr/bin/env python3
"""audit.py — verify #print axioms for all 27 headline theorems in LubricationLaws.Paper.
Copyright (C) Dave Goel 2026--now. See LICENSE.

Usage:
  python3 scripts/audit.py          # run `lake env lean PrintAxioms.lean` and verify standard axioms only
  python3 scripts/audit.py --test   # parser self-test
"""
import re
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
STATEMENTS = PROJECT / "LubricationLaws" / "Paper" / "Statements.lean"
PRINT_AXIOMS = PROJECT / "PrintAxioms.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "LubricationLaws.Paper"


def parse_statements(text: str) -> list[str]:
    return re.findall(r"^theorem\s+([A-Za-z0-9_']+)", text, re.M)


def parse_axioms_output(out: str) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for m in re.finditer(
        r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.M
    ):
        name = m.group(1)
        ax_raw = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found[name] = set(ax_raw)
    for m in re.finditer(r"^'([^']+)'\s+does not depend on any axioms", out, re.M):
        found[m.group(1)] = set()
    return found


def run_test() -> int:
    sample = (
        "'LubricationLaws.Paper.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        "'LubricationLaws.Paper.bar' does not depend on any axioms\n"
    )
    parsed = parse_axioms_output(sample)
    assert parsed["LubricationLaws.Paper.foo"] == STANDARD
    assert parsed["LubricationLaws.Paper.bar"] == set()
    print("audit.py self-test PASSED")
    return 0


def main() -> int:
    if len(sys.argv) > 1 and sys.argv[1] == "--test":
        return run_test()
    names = parse_statements(STATEMENTS.read_text(encoding="utf-8"))
    if not names:
        print("ERROR: no theorems found in Statements.lean", file=sys.stderr)
        return 2
    proc = subprocess.run(
        ["lake", "env", "lean", str(PRINT_AXIOMS.relative_to(PROJECT))],
        cwd=PROJECT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(proc.stdout, end="")
        print(proc.stderr, end="", file=sys.stderr)
        print(f"ERROR: lake env lean PrintAxioms.lean exited {proc.returncode}", file=sys.stderr)
        return 1
    parsed = parse_axioms_output(proc.stdout)
    violations = 0
    for short in names:
        full = f"{NAMESPACE}.{short}"
        if full not in parsed:
            print(f"MISSING  {full}", file=sys.stderr)
            violations += 1
            continue
        extra = parsed[full] - STANDARD
        if extra:
            print(f"VIOLATION {full}: extra axioms {sorted(extra)}", file=sys.stderr)
            violations += 1
        else:
            ax_list = ", ".join(sorted(parsed[full])) or "(none)"
            print(f"PROVED   {full} [{ax_list}]")
    if violations:
        print(f"AUDIT FAILED: {violations} violation(s)", file=sys.stderr)
        return 1
    print(f"AUDIT PASSED: {len(names)}/{len(names)} theorems use only Lean standard axioms.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
