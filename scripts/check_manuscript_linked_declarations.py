#!/usr/bin/env python3
"""Historical manuscript crosswalk: verify exact blobs and directly audited declarations."""
import json
from pathlib import Path
import subprocess
import sys
from check_axiom_report import axiom_commands, check_report

ROOT = Path(__file__).resolve().parents[1]

def check(log):
    audit = (ROOT / 'scripts/CheckCore.lean').read_text()
    check_report(audit, Path(log).read_text())
    commands = set(axiom_commands(audit))
    items = json.loads((ROOT / 'scripts/manuscript_linked_declarations.json').read_text())
    if not items:
        raise ValueError('empty manuscript linkage')
    seen = set()
    for r in items:
        key = (r['path'], r['declaration'])
        if key in seen:
            raise ValueError(f'duplicate reference: {key}')
        seen.add(key)
        blob = subprocess.check_output(['git', 'hash-object', str(ROOT / r['path'])], text=True).strip()
        if blob != r['blob']:
            raise ValueError(f'linked source changed; review correspondence: {r["path"]}')
        if r['declaration'] not in commands:
            raise ValueError(f'missing direct axiom audit: {r["declaration"]}')
        if r['status'] not in {'relative', 'partial', 'verified'}:
            raise ValueError(f'invalid marker status: {r["status"]}')
    print(f'PASS: {len(items)} manuscript-linked exact source declarations directly audited')

if __name__ == '__main__':
    try:
        check(sys.argv[1])
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f'FAIL: {exc}')
