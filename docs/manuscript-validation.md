# Manuscript validation (first local checkpoint)

| Manuscript item | Source | Status and exact boundary |
| --- | --- | --- |
| Boring extension system | `OrderedSafety.lean` | Relative: finite lexicographic level indexed by `Fin n`, dependent child types, hereditary and ordered-safe. |
| Forest and completion | `Forest.lean`, `ForestEnumeration.lean`, `LevelEnumeration.lean`, `OrderedSafety.lean`, `Paths.lean` | Relative: the forest adapter uses actual `Milliken.AmbientTree` nodes and edges. Coherent level enumerations are constructed from the given root order and local child orders, preserving parent and within-parent order, without a uniform branching bound. Completion and preservation of paths are checked. Transport to long maps and induced cone systems remains open. |
| Lemma `base-case` | `LeftStabilization.lean` | Partial: the finite color-vector pigeonhole step on left paths is checked; the fusion and the dense-map conclusion are not. |
| Claim `branches` | `Conditioning.lean`, `ConditionedCompletion.lean`, `SuffixConditioning.lean`, `SublevelConditioning.lean` | Relative: after fixing an admissible prescription, the one-level admissible maps on any order-preserving selection of disjoint free nodes form an ordered-safety system. The safe choice sees the fixed and free assignments strictly before it; fixed assignments to its right are not exposed. Joint free-coordinate completion is checked. Identification with the cone system, branch-diagonalization and coloring remain to be formalized. |
| At-most-one-right obstruction | `Examples.lean` | Partial: example is ordered-safe, not independent, and cannot have two distinct right choices. The two-level tree counterexample is not yet formalized. |
| Independence | `Conditioning.lean` | Relative: exact per-level singleton characterization and safe insertion. Full density corollary not proved. |
| Lemma `grid-amplification` | `Density.lean` | Partial: numerical telescoping conditional on the mixed-grid per-level difference bound; no grid probability estimate yet. |
| Lemma `dense-extensions` | `Density.lean`, `InfiniteExtraction.lean` | Partial finite average extraction; relative complete infinite implication under the finite-average hypothesis, with finite root families and zero for nonlater levels. |
| Lemma `ramsey-projection` (new abstract lemma) | `RamseySpace.ApproximationProjection` | Relative: the approximation-system formulation proves continuous openness, surjectivity and transfer of both Ramsey conclusions from the exact image and lift hypotheses. The geometric image and lift for boring schemes remain unverified. |
| Ordinary HL, Milliken, abstract Ellentuck | pinned existing libraries | Source inspected; complete upstream local replay unfinished; no new marker. |
| Boring HL, full extension scheme Milliken, strong-subtree Milliken and Ellentuck-space conclusions, density theorems | pending | No claim of verification. |

Use `scripts/manuscript_linked_declarations.json` to resolve marked source
identities. The script compares the exact source SHA and direct axiom audit.
The currently checked production library is imported by `BoringMilliken.lean`;
`drafts/` is deliberately not imported. The imported Mathlib revision and
upstream repository pins are recorded in `lake-manifest.json`.

## Order sensitivity

The induction re-labels the original first tree as the last coordinate. It
must retain the original lexicographic order. For an explicit two-node
example, take choices `{0,1,2}` on the first node and `{0,1}` on the second,
with full maps `(0,0)`, `(0,1)`, `(1,0)`, `(2,1)`, and allow their
restrictions. The forward order has a safe choice: choose `0` for the first
node; for the second choose `1` when the first is `2`, and `0` otherwise.
After reversal, no single choice at the second node works for both singleton
prescriptions `1` and `2` at the first node. The exhaustive check in
`scripts/check_order_sensitivity.py` verifies this finite example; this is a
finite computation, not a Lean formalization of the example.
