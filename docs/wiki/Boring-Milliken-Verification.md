<!-- managed by docs/wiki/Boring-Milliken-Verification.md -->

# Verification and manuscript correspondence

## Reproduce the verification

From a clean source checkout at the immutable revision of interest,
using the pinned toolchain and manifests:

```sh
lake exe cache get
bash scripts/audit_all_axioms_local.sh
```

The strict gate compiles the complete library, checks the exact pinned
dependency Git revisions and project source integrity, runs examples,
checks the source import graph, audits the named declarations, checks
the manuscript anchor index, and independently audits the exported
environment by originating module. The only permitted proof axioms are
`propext`, `Classical.choice`, and `Quot.sound`. The clean GitHub
workflow publishes the exact-revision proof-audit logs.

The latest proof-source snapshot is
[`410a5aed83568e53d04be8a75c054916c4c34069`](https://github.com/janhubicka/lean-boring-milliken/tree/410a5aed83568e53d04be8a75c054916c4c34069).
The corresponding Ramsey-space revision is
[`cbe9de967d2b7e404fa9b1e37c5b6d0b941e4474`](https://github.com/janhubicka/lean-ramsey-space-todorcevic/tree/cbe9de967d2b7e404fa9b1e37c5b6d0b941e4474).
The two repositories' workflow histories give the status of clean
standard Lake verification. A recovered local build is useful additional
evidence but is not claimed to be a clean standard dependency checkout.

## Read the manuscript marks

The manuscript's direct check mark identifies an actual checked
statement. Relative marks point to auxiliary representation or
interface lemmas, including intermediate geometric or induction
bridges. They do not signify the presence of a Lean `sorry` or
a new assumed proof axiom. In particular, the strong one-step density
theorem has the checked induced-forest formulation and the separate,
checked composition equivalences. The finite-colour and Ellentuck
main endpoints are directly marked.

The current anchor index has 296 links: 176 direct, 120 relative,
none partial. Two links point into the reusable Ramsey-space library.
Many links appear only in the supporting review detail layer. The
fingerprint and exact source-blob and declaration-line checks make
the snapshot reproducible without publishing the manuscript text.
Unmarked prose is not claimed to be individually formalized.

- [Exact anchor index](https://github.com/janhubicka/lean-boring-milliken/blob/main/scripts/current_manuscript_anchors.json)
- [Manuscript correspondence](https://github.com/janhubicka/lean-boring-milliken/blob/main/docs/manuscript-validation.md)
- [Adversarial release audit](https://github.com/janhubicka/lean-boring-milliken/blob/main/docs/release-audit.md)
- [Continuous integration](https://github.com/janhubicka/lean-boring-milliken/actions)
