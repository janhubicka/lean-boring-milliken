# Local verification checkpoint

Lean 4.35.0-rc3 (470d5ce1400764999581fd26d5d72b00d990b0f4), pinned Mathlib
cache. No GitHub-hosted runner was used. `bash scripts/audit_all_axioms_local.sh`
completed successfully for the exported library at this checkpoint.

The gate checks the dependency pins and source hygiene, local module
reachability, the full exported library build, 27 exact manuscript-linked
source/declaration references and 33 designated transitive axiom reports.
The report contained only the permitted standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`). It also ran 13 Python parser tests,
a coupled finite conditioning example, and the approximation-projection
identity example in the pinned RamseySpace library.

The newer `lean-ramsey-space-todorcevic` revision is pinned at the top level;
it is newer than the revision in the Milliken repository. Only the imported
Ramsey-space projection and its dependencies were rebuilt for this checkpoint.
A complete local rebuild of `lean-milliken` against this dependency revision
has not yet been performed. None of the HL or Milliken theorems with boring
extensions is claimed as kernel checked.

Mathlib warns that some imports are designed for the module system. The
current source is accepted by the pinned toolchain.
