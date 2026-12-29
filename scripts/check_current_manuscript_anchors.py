#!/usr/bin/env python3
"""Check exact source lines and direct axiom reports for the manuscript snapshot."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

from check_axiom_report import axiom_commands, check_report

ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    data = json.loads((ROOT / "scripts/current_manuscript_anchors.json").read_text())
    anchors = data["anchors"]
    if not anchors:
        raise ValueError("empty current manuscript snapshot")
    audit = {}
    for name, log in [("CheckCore", sys.argv[1]), ("CheckAbstractEllentuck", sys.argv[2])]:
        src = (ROOT / "scripts" / (name + ".lean")).read_text()
        check_report(src, Path(log).read_text())
        audit[name] = set(axiom_commands(src))
    for a in anchors:
        path = ROOT / a["path"]
        actual = subprocess.check_output(["git", "hash-object", str(path)], text=True).strip()
        if actual != a["blob"]:
            raise ValueError(f"source blob changed: {a['path']}")
        lines = path.read_text().splitlines()
        name = a["declaration"].split(".")[-1]
        if not 1 <= a["line"] <= len(lines) or not re.search(
            r"\b(?:theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+(?:[\w.]+\.)?"
            + re.escape(name) + r"(?![\w'])", lines[a["line"] - 1]
        ):
            raise ValueError(f"source anchor drift: {a}")
        if a["declaration"] not in audit[a["audit"]]:
            raise ValueError(f"no direct axiom report for {a['declaration']}")
        if a["status"] not in {"verified", "relative", "partial"}:
            raise ValueError(f"invalid manuscript marker: {a}")
    print(f"PASS: {len(anchors)} current manuscript anchors: "
          f"{dict(Counter(a['status'] for a in anchors))}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, IndexError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"FAIL: {exc}")
