# Local verification checkpoint

Lean 4.35.0-rc3 (470d5ce1400764999581fd26d5d72b00d990b0f4), pinned Mathlib cache.
No GitHub-hosted runner was used. `bash scripts/audit_all_axioms_local.sh`
completed successfully for the public library and its manuscript crosswalk.
The gate checked 20 exact source/declaration references and the 24 designated
transitive axiom reports; the report contained only the permitted standard axioms.
It also passed 13 Python parser tests and source-integrity checks including the
pinned Milliken, RamseySpace and successor library source. The upstream proof
modules were not all rebuilt; this is a dependency-source/pin audit, not a
fresh kernel verification of the full upstream theorem libraries. The two
unverified adapter drafts are explicitly excluded from the build.

Mathlib warns that several imports are designed for the module system. The
current source is accepted by the pinned toolchain; adopting `module` and
`public import` throughout is a possible future API change, not required for
this validation checkpoint.
