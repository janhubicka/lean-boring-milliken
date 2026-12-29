#!/usr/bin/env bash
# Strict local gate; no GitHub runners.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v lake >/dev/null
python3 scripts/check_lean_module_graph.py
python3 scripts/check_project_source_integrity.py
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 scripts/check_order_sensitivity.py
lake build BoringMilliken RamseySpace.AbstractEllentuck
mkdir -p proof-audit
lake env lean scripts/CheckConditionedExample.lean
lake env lean scripts/CheckBranchConditionedExample.lean
lake env lean scripts/CheckBranchCoupledReflection.lean
lake env lean scripts/CheckConditionedForestDense.lean
lake env lean scripts/CheckBranchSliceClaim.lean
lake env lean scripts/CheckSafetyTransport.lean
lake env lean scripts/CheckSublevelExample.lean
lake env lean scripts/CheckPartialConeVector.lean
lake env lean scripts/CheckPrefixConeVector.lean
lake env lean scripts/CheckPrefixVectorCoupled.lean
lake env lean scripts/CheckFreeConeCompletion.lean
lake env lean scripts/CheckFreeConeProductCompletion.lean
lake env lean scripts/CheckFreeConeInclusion.lean
lake env lean scripts/CheckAllLevelCompletion.lean
lake env lean scripts/CheckBoringConeRefinement.lean
lake env lean scripts/CheckPartialConeVectorRefinement.lean
lake env lean scripts/CheckStableVectorRefinement.lean
lake env lean scripts/CheckNewStableVectorRefinement.lean
lake env lean scripts/CheckFiniteStabilization.lean
lake env lean scripts/CheckLongMapExample.lean
lake env lean scripts/CheckLongGapSafety.lean
lake env lean scripts/CheckMonotoneSafety.lean
lake env lean scripts/CheckContinuation.lean
lake env lean scripts/CheckHomogeneousRestriction.lean
lake env lean scripts/CheckOneDimensionalBase.lean
lake env lean scripts/CheckNestedLevelFusion.lean
lake env lean scripts/CheckDefaultStrongTree.lean
lake env lean scripts/CheckStrongEvolution.lean
lake env lean scripts/CheckStrongBase.lean
lake env lean scripts/CheckStrongBoring.lean
lake env lean scripts/CheckStrongReflect.lean
lake env lean scripts/CheckStrongLift.lean
lake env lean scripts/CheckRequirementFusion.lean
lake env lean scripts/CheckBinaryEndpoint.lean
lake env lean scripts/CheckAbstractEllentuck.lean > proof-audit/abstract-ellentuck.log 2>&1
python3 scripts/check_axiom_report.py scripts/CheckAbstractEllentuck.lean proof-audit/abstract-ellentuck.log
lake env lean .lake/packages/ramsey-space-todorcevic/scripts/CheckApproximationProjection.lean > proof-audit/approximation.log 2>&1
python3 scripts/check_axiom_report.py .lake/packages/ramsey-space-todorcevic/scripts/CheckApproximationProjection.lean proof-audit/approximation.log
mkdir -p proof-audit
lake env lean scripts/CheckCore.lean > proof-audit/core.log 2>&1
python3 scripts/check_axiom_report.py scripts/CheckCore.lean proof-audit/core.log
python3 scripts/check_manuscript_linked_declarations.py proof-audit/core.log
python3 scripts/check_current_manuscript_anchors.py proof-audit/core.log proof-audit/abstract-ellentuck.log
lake env lean scripts/AuditExportedDeclarations.lean > proof-audit/exported-declarations.log 2>&1 || {
  cat proof-audit/exported-declarations.log; exit 1;
}
cat proof-audit/exported-declarations.log
lake env lean scripts/CheckPublicAPI.lean
printf 'PASS: local build, source pins, manuscript links, and transitive axiom audit.\n'
