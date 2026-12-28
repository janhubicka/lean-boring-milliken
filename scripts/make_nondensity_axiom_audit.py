#!/usr/bin/env python3
"""Generate the currently available non-density subset of CheckCore.

This is a partial local audit, not a substitute for the complete Lake gate.
The excluded density, abstract projection and generic fusion modules require
additional dependencies in a reduced-import reconstruction.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
OMIT_IMPORTS = {
    'BoringMilliken.RequirementFusion',
    'BoringMilliken.Density',
    'BoringMilliken.InfiniteExtraction',
    'BoringMilliken.ProjectionCore',
    'RamseySpace.ApproximationProjection',
}
OMIT_DECLARATION_PREFIXES = (
    'BoringMilliken.Density.',
    'BoringMilliken.RequirementPlan.',
    'RamseySpace.RamseyConclusions',
    'RamseySpace.projection_transfer',
    'RamseySpace.NeighborhoodProjection.',
)


def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: make_nondensity_axiom_audit.py OUTPUT.lean')
    source = (ROOT / 'scripts/CheckCore.lean').read_text(encoding='utf-8').splitlines()
    output = []
    for line in source:
        if line.startswith('import ') and line[7:] in OMIT_IMPORTS:
            continue
        if line.startswith('#print axioms ') and line[14:].startswith(OMIT_DECLARATION_PREFIXES):
            continue
        output.append(line)
    Path(sys.argv[1]).write_text('\n'.join(output) + '\n', encoding='utf-8')
    print(f'Wrote {sum(line.startswith("#print axioms ") for line in output)} partial audit queries')


if __name__ == '__main__':
    main()
