# Manuscript validation

| Manuscript item | Source | Status and exact boundary |
| --- | --- | --- |
| Boring extension system | `OrderedSafety.lean` | Relative: finite lexicographic level indexed by `Fin n`, dependent child types, hereditary and ordered-safe. |
| Root order | `ForestRootOrder.lean` | Relative: an arbitrary permutation of the coordinate roots is preserved in the level enumeration, independently of tuple coordinate order; the supplied local child orders are preserved. The original constructor remains available. |
| Default successors and monotone labels | `DefaultSuccessors.lean`, `DefaultGaps.lean`, `MonotoneSafety.lean` | Relative: the full default map is the safe completion of the empty map and is boring. A retained-level default follows the original default path. The monotone-label example is ordered-safe, and a node between two comparable nodes has no universally safe successor when two labels are available. |
| Forest and completion | `Forest.lean`, `ForestEnumeration.lean`, `LongMaps.lean`, `ForestEndpoints.lean` | Relative: every endpoint-defined map to ambient descendants at any pair of levels has a path representation, and its intermediate basic maps are independent of the representation. Restriction, safe addition of one node, and full boring completion preserve actual ambient descendants and prescribed endpoints. Each new path sees only the original earlier paths; nodes before the domain follow the default path. The formalized safety predicate is a supplied ordered-level system. |
| Boring product tuples | `RootTuples.lean`, `ForestTuples.lean` | Relative: actual synchronized level products correspond bijectively to component-preserving root-indexed tuples, and tuple boringness is exactly the boringness of the actual root-to-endpoint map. Boring tuples exist at every level and their coordinatewise prefixes remain boring. |
| Tuple image under a boring map | `RootTuples.lean`, `ForestTuples.lean`, `ProductAssembly.lean` | Relative: a boring partial endpoint map defined at every coordinate of an actual product tuple preserves and reflects its boringness. The product representation and endpoint-map theorem are assembled across the zero shift; the image is represented by its actual root-indexed paths. |
| Homogeneous extension map | `RootTuples.lean`, `ForestHomogeneousRestriction.lean`, `ProductColourTransport.lean`, `ProductHomogeneousRestriction.lean`, `CompressedOriginalHomogeneous.lean` | Relative: actual boring products and root tuples correspond bijectively with their colorings, coordinatewise product extension agrees with root-tuple extension, and the product image agrees with the actual endpoint map in every tree coordinate. Product homogeneity is equivalent to root-tuple homogeneity. Full homogeneous witnesses in a compressed forest lift to the original forest at corresponding retained levels, with the same base and color. |
| Identity and composition of boring maps | `PathComposition.lean`, `ForestComposition.lean` | Relative: the zero-gap identity is full and boring. Ordinary partial composition has the expected domain and endpoints, is independent of the safe-choice system used to construct it, and preserves boringness. No independence between nodes is assumed. |
| Induced system on a boring strong subtree | `StrongBoundary.lean`, `StrongSuccessors.lean`, `SafetyTransport.lean`, `DefaultForest.lean`, `SafeForest.lean` | Partial: actual selected next-level descendants are in order-preserving bijection with the ambient immediate children, independently of the boring-successor system. Ordered safety transports to these actual descendants. For one selected-level gap, each induced safe successor is the boundary-map image of the ambient safe successor for the pulled-back prescription; the default is the empty-prescription case. Assuming the boundary endpoint map is boring, the transported predicate is equivalent to boringness of a corresponding long path map whose endpoints are exactly the prescribed selected descendants. Packaging all levels as the manuscript's infinite induced system, including the initial root map and its refinement laws, remains open. |
| Lemma `base-case` | `NestedLevelFusion.lean`, `FinitePriority.lean`, `OneDimensionalBase.lean`, `ForestBase.lean` | Partial: nested infinite reservoirs give increasing levels with the default-path color vectors stabilized at every stage. Finite-color minimality and the ordered finite construction then give a homogeneous map when defaults preserve colors. Packaging the selected levels and paths as the required boring strong subtree, and transferring the map back to the original forest, remain open. |
| Lemma `sd-ds` | `LongGapSafety.lean`, `CompressedForest.lean`, `CompressedForestBoring.lean`, `CompressedProductNodes.lean`, `ProductFailureSchedule.lean`, `CompressedOriginalHomogeneous.lean` | Partial: retained levels form actual compressed forests with inherited safety and the same boring tuples; the product equivalence preserves actual ambient nodes in every coordinate. Full homogeneous product maps lift to the original forest, preserving base and color. The failure-schedule contradiction proves the universal ordered-forest formulation of `SD_d → DS_d`. Precise manuscript-fidelity review and a full standard-build replay remain open. |
| Claim `stabilize` | `RequirementFusion.lean` | Partial: generic finite hereditary requirements can be fused under fusion completeness and a local-refinement hypothesis. The tree-specific requirements and their refinement step are not yet instantiated. |
| Claim `branches` | `Conditioning.lean`, `ConditionedCompletion.lean`, `SuffixConditioning.lean`, `SublevelConditioning.lean` | Relative: after fixing an admissible prescription, the one-level admissible maps on any order-preserving selection of disjoint free nodes form an ordered-safety system. The safe choice sees the fixed and free assignments strictly before it; fixed assignments to its right are not exposed. Joint free-coordinate completion is checked. Identification with the cone system, branch-diagonalization and coloring remain to be formalized. |
| At-most-one-right obstruction | `Examples.lean` | Partial: example is ordered-safe, not independent, and cannot have two distinct right choices. The two-level tree counterexample is not yet formalized. |
| Independence | `Conditioning.lean` | Relative: exact per-level singleton characterization and safe insertion. Full density corollary not proved. |
| Lemma `grid-amplification` | `Density.lean` | Partial: numerical telescoping conditional on the mixed-grid per-level difference bound; no grid probability estimate yet. |
| Lemma `dense-extensions` | `Density.lean`, `InfiniteExtraction.lean` | Partial finite average extraction; relative complete infinite implication under the finite-average hypothesis, with finite root families and zero for nonlater levels. |
| Lemma `ramsey-projection` (new abstract lemma) | `RamseySpace.ApproximationProjection` | Relative: the approximation-system formulation proves continuous openness, surjectivity and transfer of both Ramsey conclusions from the exact image and lift hypotheses. The geometric image and lift for boring schemes remain unverified. |
| Abstract Ellentuck theorem | `RamseySpace.AbstractEllentuck` in the pinned Ramsey-space library | Verified relative to its typed presentation of the manuscript's A.1--A.4 and Tychonoff closedness: `abstractEllentuck_textbook` was rebuilt locally and its transitive axiom report contains only the standard permitted axioms. The concrete boring-scheme instance remains open. |
| Ordinary HL and Milliken | pinned existing Milliken library | Source inspected; complete upstream local replay against the current dependency pins is unfinished. These unrestricted statements do not prove the boring versions. |
| Boring HL, full extension scheme Milliken, strong-subtree Milliken and Ellentuck-space conclusions, density theorems | pending | No claim of verification. |

Current priority is boring Halpern–Läuchli and the Ellentuck application;
density is deferred while that part of the manuscript is under development.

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
