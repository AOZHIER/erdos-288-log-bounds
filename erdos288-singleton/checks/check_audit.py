"""Check the declaration inventory and an actual Lean Audit.lean transcript.

Usage: python -B checks/check_audit.py [path/to/transcript]
The default is the shipped transcript. Lean checks the mathematics.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b")
DECL = re.compile(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure) (\w+)")
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def inventory():
    names = set()
    modules = sorted((ROOT / "Erdos288").glob("*.lean"))
    for src in modules + [ROOT / "Erdos288.lean", ROOT / "Audit.lean",
                          ROOT / "checks" / "StatementCheck.lean"]:
        ns = []
        for i, line in enumerate(src.read_text(encoding="utf-8").splitlines(), 1):
            if src.name != "Audit.lean":
                require(not FORBIDDEN.search(line), f"Review {src.name} line {i}")
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and ns[-1] == line.split()[1]:
                ns.pop()
            elif m := DECL.match(line):
                names.add(".".join(ns + [m.group(1)]))
    print(f"Source scan passed for {len(modules)} library modules, root and checks")
    return names


def main():
    expected = inventory()
    lines = (ROOT / "Audit.lean").read_text(encoding="utf-8").splitlines()
    targets = [s.removeprefix("#print axioms ") for s in lines if s.startswith("#print axioms ")]
    require(len(targets) == len(expected) and set(targets) == expected,
            f"Inventory mismatch {set(targets) ^ expected}")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "checks" / "axioms.txt"
    report = " ".join(path.read_text(encoding="utf-8-sig").split())
    rows = REPORT.findall(report)
    require(not REPORT.sub("", report).strip(), "Unexpected output in audit transcript")
    require([name for name, _ in rows] == targets, "Missing or reordered audit output")
    for name, text in rows:
        axioms = set(text.split(", ")) if text else set()
        require(axioms <= ALLOWED, f"Unexpected dependency in {name} {axioms - ALLOWED}")
    print(f"All {len(rows)} public declarations checked, only standard axioms or subsets")


if __name__ == "__main__":
    main()
