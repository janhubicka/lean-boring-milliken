# Historical manuscript-validation notes

Earlier partial statuses are historical. See [current manuscript validation](manuscript-validation.md) for the frozen current anchor index.

# Manuscript validation

**Current status.** All main theorem statements and the last two explicitly
partial manuscript marks have been checked. The detailed table below is
a development record; later sections supersede historical open tasks.
The marks distinguish direct statements from exact ordered-forest
interface formulations, not a proof of every unmarked sentence.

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
| Induced system on a boring strong subtree | `StrongEvolution.lean`, `StrongTupleComparison.lean`, `SelectedForestLevels.lean`, `SelectedForestSafety.lean` | Relative to the ordered-forest interface: the selected nodes form actual ambient trees with the inherited ancestry and order. The selected evolution and its transported boring system agree with the actual selected-forest evolution under dependent child equivalences. Selected and ambient boring tuples agree when the actual root and boundary maps are boring. General strong-subtree refinement laws remain open. |
| Default strong subtree | `SelectedForestPaths.lean`, `DefaultStrongProduct.lean`, `DefaultStrongUniqueness.lean` | Relative to the ordered-forest interface: the default paths generate actual synchronized boring strong subtrees, and agreement on the root and boundary paths uniquely determines the infinite product and every finite prefix. |
| Lemma `base-case` | `NestedLevelFusion.lean`, `DefaultStrongReflect.lean`, `DefaultStrongFullLift.lean`, `DefaultStrongTransfer.lean`, `FinitePriority.lean`, `OneDimensionalBase.lean` | Unconditional in the typed ordered-forest interface: `productSomewhereDense_one` proves the one-dimensional somewhere-dense statement for arbitrary finite colorings of actual boring products and full endpoint maps. It transfers a homogeneous witness from a selected default strong tree to the original forest and then removes the singleton-forest presentation. `productDense_one` applies the previously proved universal SD-to-DS reduction. Manuscript-fidelity review and a complete standard Lake build remain. |
| Observation `dense-transfer` | `StrongTupleComparison.lean`, `StrongBoundaryTuple.lean`, `StrongHomogeneousTransfer.lean` | Relative to the ordered-forest and induced-evolution interfaces: `strongEvolution_transfer_of_boringProduct` transfers a selected homogeneous witness in arbitrary finite dimension to a full boring ambient endpoint map, preserving base and original product colouring. `BoringStrongProduct` requires the actual root extension map and each boundary map to be boring. The source-to-manuscript correspondence and a complete standard Lake build remain to be reviewed. |
| Lemma `sd-ds` | `LongGapSafety.lean`, `CompressedForest.lean`, `CompressedForestBoring.lean`, `CompressedProductNodes.lean`, `ProductFailureSchedule.lean`, `CompressedOriginalHomogeneous.lean` | Partial: retained levels form actual compressed forests with inherited safety and the same boring tuples; the product equivalence preserves actual ambient nodes in every coordinate. Full homogeneous product maps lift to the original forest, preserving base and color. The failure-schedule contradiction proves the universal ordered-forest formulation of `SD_d → DS_d`. Precise manuscript-fidelity review and a full standard-build replay remain open. |
| Lemma `ds-ss` | `DenseWitnessSchedule.lean`, `SelectedForestPaths.lean`, `SelectedForestPreimage.lean`, `DenseStrongMonochrome.lean`, `DenseImpliesStrong.lean` | Relative to the ordered-forest interface: `productDense_implies_strong` constructs an actual boring synchronized strong product on which every ambient boring product tuple has the common color. It assumes the dense witness conclusion for the original product coloring, without additional assumptions on the color type. Manuscript-fidelity review and a complete standard Lake build remain. |
| Observation `refine`, Claim `stabilize` | `BoringConeRefinement.lean`, `BoringConeRefinementTuples.lean`, `PartialConeFullDefaults.lean`, `PartialConeStableVector.lean`, `PartialConeNewStability.lean`, `FiniteStabilization.lean`, `StabilizationSchedule.lean`, `StrongProductComposition.lean`, `FiniteStabilizationGeometry.lean`, `RefinementTupleGeometry.lean`, `SublevelComposition.lean`, `SublevelTransport.lean`, `RequirementFusion.lean` | Partial: the protected boring strong product fixes the prefix and agrees exactly with the selected cones; its root extension is a boring bijection and tuple boringness agrees in the refined product. `partialConeRefinement_all_default_paths` identifies the first-component default paths at every retained level. `partialCone_aligned_vector_preserving_stability` combines a lower-dimensional homogeneous vector, the actual protected graft, and preservation of all prior stability requirements at and below the protected level inside the refined product. `partialCone_aligned_vector_stabilizes` proves that every newly processed aligned tuple becomes stable in the very same refinement, with all prior stability retained. `exists_finite_stabilization_through` proves termination of the finite iteration through each frontier in a chain of actual protected strong-product refinements, using the exact tuple bijections and strict decrease of outstanding requirements. `stabilizationSchedule` constructs successive stable prefixes and actual finite chains between them. Geometric composition of actual strong subtrees is now proved, as are the exact carrier, source-level, ancestry and protected-prefix identities for the whole finite chain. The tuple pullback reads precisely the projected geometric nodes; the root of a two-step composite is boring. The exact finite-level safety algebra is now checked: ordered sublevel selection is associative and commutes with dependent child relabelling; two successive selections and relabellings equal their composite as an entire safety structure. Joint boundary boringness and geometric identification of the composite child labels (hence default paths) are still required, followed by the single fusion limit, arbitrary-root-set realization, and manuscript fidelity. |
| Claim `branches` | `BranchTupleMaps.lean`, `BranchTaskDiagonal.lean`, `BranchSliceClaim.lean`, `BranchSliceForest.lean` | Relative to the ordered-forest interface and `ProductDenseStatement d`: `branchProductClaim_of_productDense` proves the claim for actual boring product tuples and full boring ambient endpoint maps, with default continuation to the left of the distinguished point. It constructs and fuses a fair branch diagonalization, applies the lower-dimensional dense theorem to the induced colouring, and transports homogeneity back to the ambient branch slice. Parent uniqueness and the original coordinatewise tree order are used; independence is not assumed. Manuscript-fidelity review and a complete standard Lake build remain. |
| Lemma `ind-step`, after stabilization | `PrioritySlices.lean`, `SelectedForestLevels.lean`, `SelectedForestSafety.lean`, `RelabelDefaultStability.lean`, `SelectedForestInduction.lean` | Relative: lower-dimensional product density and the explicit assertion `ProductDefaultStabilizationStatement` imply the higher-dimensional somewhere-dense statement. The selected strong product is an actual ordered forest; its default stability survives relabelling and the lower-dimensional branch claim applies there. The final map transfers back to the original forest. Constructing the stabilizing product from the lower-dimensional strong theorem remains open. |
| At-most-one-right obstruction | `Examples.lean`, `OneRightCounterexample.lean` | Verified: the actual one-coordinate regular binary forest has only boring nodes, exact red walk mass one half at all positive levels, and no entirely red second frontier of a height-two boring strong tree. |
| Independence | `Conditioning.lean` | Relative: exact per-level singleton characterization and safe insertion. Full density corollary not proved. |
| Lemma `grid-amplification` | `Density.lean` | Partial: actual cone Jensen lower bound, surjective restriction, mixed-grid comparison and cone laws checked; assembly into local drift and telescoping remains. |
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

### Composing actual boring refinements

`StrongBoundaryComposition.lean` proves that one full boring path
family reaching the chosen carrier verifies the entire boundary map.
`StrongCompositionBoundaryGeometry.lean` identifies exact projected
membership and relabelled path nodes, and proves joint boringness of
every composite boundary. Together with the previously verified root
tuple, `RefinementComposition.lean` proves that two successive
geometric refinements compose to an actual boring strong refinement.
This advances the finite-stabilization passage; it does not yet verify
the identification of its induced safety, default paths, and
tuple/colour transport with iteration, or the infinite fusion.

### Canonical composition of the induced systems

`SublevelRange` and `RefinementIndexComposition` identify the ordered
selected ranges exactly. `RefinementSafetyComposition` identifies the
safe choices and child equivalences under those casts;
`RefinementTargetComposition` proves that each corresponding child
has the same target. `RefinementDefaultComposition` compares the actual
default paths from arbitrary tail levels. `RefinementColourComposition`
identifies the root indices and original tuple and colour projections
for canonically corresponding boring tuples. The existence of such a
bijection for all boring tuples and the infinite fusion identification
remain to be checked; the manuscript marks are consequently partial.

### Single actual fusion of the finite stabilization stages

`RefinementTupleComposition` constructs the unconditional bijection
on all boring tuples of the composite and twice-selected systems.
`RefinementStabilityComposition` proves that this correspondence
preserves and reflects both coordinatewise extension and stability.
`ActualStabilization` turns any nonempty finite stabilization chain
into one actual boring refinement with the required stable levels.
`ActualStabilizationSchedule` gives the nested sequence in one fixed
original forest, and `FrozenStrongFusion` proves that the single
diagonal is a strong product, with exactly the frozen levels and
contained in every stage. Its jointly boring root tuple is checked
in `ActualFusionBoring`. The joint boundary maps and the final
stability transfer to the limit remain partial; the last sentence of
the fusion proof is not marked fully verified.

### Boring Halpern–Läuchli in positive finite dimension

The previous partial stabilization and dimension-induction marks are
superseded. `FrozenBoundary` constructs the actual jointly boring
fusion refinement. `FrozenPrefix`, `FrozenPrefixStability` and
`FrozenDefaultPaths` prove the finite-prefix identification of all
boring tuples, their colour, extension relation and actual selected
default paths. `ActualFusionStability` proves stability in the limit
and derives the stabilization hypothesis from the vector strong theorem.
`BoringHalpernLauchli` closes the dimension induction uniformly over
finite colour types; its three positive-dimensional theorems implement
SD, DS and SS, including the conclusion of `thm:boring-hl`, in the
ordered-forest product interface. No extra stabilization hypothesis
is needed. The manuscript's exact hypotheses and the standard full
Lake build still need an audit, so the marks distinguish the verified
interface from a fully audited manuscript match. This does not yet
prove the concrete topological Ramsey space of full extension schemes,
or the resulting Milliken theorem.

### Full extension schemes, absolute projection and A.1/A.2

The definitions use absolute source/target levels and the existing
actual boring endpoint maps. A full map is determined by its actual
endpoints, and a full map with source zero is exactly a boring product
tuple. `FullScheme.projection` constructs the manuscript's infinite
strong product and proves its boringness; `projection_boundary_agrees`
identifies the restriction of the full map on the selected boundary.
`FullScheme.projection_surjective` proves absolute surjectivity, not
yet Observation es-str's relative surjectivity inside a fixed
containing scheme. That relative condition remains essential for
both the Milliken height-one step and the neighbourhood projection.

`FiniteScheme` constructs the actual height-indexed prefixes,
including the empty prefix and extension by successive identity
maps. A.1 is packaged using `schemeApproximationSystem`;
`schemePrefixes_closed` proves the compatible-prefix reconstruction
criterion. The finite and infinite `RangeSubscheme` comparisons
are defined by level selection and ancestor membership in the range
of every crossed block. `schemeFinitization` checks all three A.2
conditions for this order, without assuming A.3 or A.4. The
correspondence to the composition-of-full-and-basic-maps definition
in the manuscript is an outstanding obligation, so marks at the
manuscript's A.2 and partial-order claims are partial.

### Exact depth, relative realization, and amalgamation

`FiniteScheme.hasDepth_iff_cut` identifies the ambient index of the
next source level with depth, and `FullScheme.extend_at_depth` gives
an actual infinite subscheme with the prescribed finite prefix.
`FullScheme.splice` preserves its prefix and the exact chosen tail.
`schemeAmalgamation_nonempty` proves A.3(1);
`schemeAmalgamation_refine_eq` proves neighbourhood equality in A.3(2)
and `schemeAmalgamation_refine` gives the required inclusion.
`schemeIsMetricallyClosed` and `schemeFusionComplete` prove the actual
upstream interfaces, not merely an informal reconstruction principle.
All are for the range-ancestor order. The new
`ExtensionBlock.respects_iff_traverses` proves the local equivalence
between the range comparison and the map equation along the unique
ancestor route of each final node. This is not yet a witness for the
simultaneous intervening boring basic maps and whole composition.
Accordingly marks on the manuscript's composition, tail equivalence,
and A.1--A.3 argument remain partial. Relative strong-product
projection, A.4, and the final two concrete Ellentuck theorems remain open.

### Omitted-map order correspondence

The remaining order correspondence in the preceding entries is now
proved for boring full schemes, including the empty finite prefix.
`RawIntervalComposition` represents the exact consecutive composition
with unrestricted basic choices on the preceding ranges (parametrized
by the injective full maps' sources). The start, step, and finish
equations are ancestry at equal absolute levels; `ancestor_iff_index_eq`
identifies these with literal index equality after transport.
`FullScheme.rangeSubscheme_iff_rawComposition` and
`FiniteScheme.rangeSubscheme_iff_rawComposition` establish the
manuscript order; their boring-choice variants produce simultaneous
safe choices on all skipped boundaries, restrictable to the ranges.
The A.1--A.3, depth, and closedness proofs therefore apply to the
composition order, not merely an unchecked alternative definition.

`EndpointMap.exists_basicChoice_preserving_endpoints` proves that
a partial boring map admits one common full boring basic choice at
each intermediate level that preserves every prescribed endpoint route.
`FullExtensionMap.compose` and `BasicChoice.toFullMap` give actual
typed full boring composition. The remaining relative completeness
construction must alternate containing full maps with these choices;
the relative strong-product projection, tail forest reindexing,
A.4 and final concrete Ellentuck theorems are not proved yet.

### Relative completion and relative surjectivity

`FullScheme.relativeCompletion` gives a full boring map on an
arbitrary nonempty interval of a containing scheme, extending any
compatible boring partial endpoint map. It preserves prescribed
endpoints, and every new endpoint descends from the range of every
crossed ambient block. The construction alternates the actual
ambient full maps with simultaneous safely completed basic choices.
`AbsoluteFullMap` is a reusable wrapper with typed composition at
absolute levels; existing gap-indexed map APIs are unchanged.

`FullScheme.projection_node_in_range` proves every selected
projected node lies in its full map's range, and
`endpointMap_respectsBlock_of_projection` proves compatibility at
all earlier crossed blocks. The generic
`ofMaps_projection_of_agrees` criterion now serves both absolute
and relative completion; existing absolute lift theorem signatures
are retained. In positive dimension
`FullScheme.relativeProjection_surjective` proves the converse of
Observation es-str for infinite schemes: every contained boring
strong product is exactly the projection of a boring full
subscheme of the given containing scheme. Level inclusion follows
from carrier inclusion. The forward projection-monotonicity
direction, finite-height case, tail-forest reindexing, A.4,
and final Ellentuck applications remain unproved.


### Projection order and finite relative projection

`FullScheme.projection_of_earlier_ranges` proves that a node at a
selected level belongs to the projection whenever its ancestor at
each earlier selected level lies in the corresponding ambient full
map's range. The converse follows from
`projection_ancestor_in_range`. `projection_respects_earlier` propagates
range comparison through the actual selected predecessor nodes of a
subscheme, proving `projection_mono`.

`FiniteScheme.projectionCarrier` takes the initial part of a projection
of an infinite extension. `projectionCarrier_eq_of_extension` and
`projectionCarrier_approx` prove independence of the extension and
commutation with approximation. Finite comparison implies finite
projection inclusion, by relative extension at the exact depth.
`FullScheme.finiteRelativeProjection_surjective` completes just the
prescribed finite boundaries inside the ambient scheme while
allowing arbitrary behavior beyond the requested height. Its input
is a boring infinite strong product whose **finite initial part**
is contained in the ambient projection; its infinite continuation
need not be contained. `finiteRelativeProjection_iff` and
`relativeProjection_iff` give both relative image equalities (in
positive dimension, for the realized finite-prefix representation).
The manuscript's intrinsic finite strong product representation
still needs its realization bridge independently formalized.
Tail rebasing, the one-level extension identification, A.4 and
the final concrete Ellentuck applications remain.

### Actual cone tails, relative Halpern–Läuchli, and A.4

`TailMapTransport` and `TailBlockTransport` prove the invertible
transport of full boring maps and blocks to all the cones of a cut,
preserving the ancestor-range comparison. `FullScheme.rebaseTail`
constructs the actual shifted tail; `rebaseTail_mono` preserves
subscheme comparison. `FiniteScheme.graftCones` preserves the
specified prefix and recovers the rebased tail, and
`graftCones_rangeSubscheme` proves containment in the ambient scheme.
`oneStep_iff_tail` establishes the infinite-neighbourhood one-step
correspondence; `exists_relative_rootBlock` lifts an intrinsic
height-one boring product in the projected tail, without requiring
an infinite realization of that product as input.

`productStrong_relative` proves the local strong
product version of boring HL by applying the theorem to the
induced ordered forest inside the specified product and lifting
back. `schemePigeonhole` colors the root tuples
of the rebased projection according to the given subset of one-step
approximations, invokes relative boring HL, lifts the monochromatic
product into that tail, and grafts this lift onto the fixed ambient
prefix. This proves exactly the upstream A.4 predicate.
`schemeAbstractRamseySpace` assembles A.1–A.4 for full boring schemes
in positive dimension. The previously checked
`schemeIsMetricallyClosed` supplies the metric closedness hypothesis.
The final abstract Ellentuck theorem instantiation has not yet been
compiled locally. The finite-height general tail equivalence,
intrinsic finite-product realization beyond height one, and exact
nonempty strong-product neighbourhood lift remain distinct proof
obligations. No density statement is covered by this update.

### Exact projection of basic neighbourhoods and Milliken conclusions

`FullScheme.projection_eq_of_matching_projected_prefix_tail` is a
replacement lemma: equal finite projected carriers and equal blocks
after the fixed prefix imply equal infinite projections. For a target
product in a nonempty projected basic neighbourhood, first lift it
relatively with arbitrary full prefix, then replace that prefix with
the specified full scheme. Equality of the projected prefixes forces
the last selected absolute level (hence the cut) to agree, by the
upstream maximal-level and coherence results. The graft preserves
ambient subscheme comparison and the projected product. This proves
`relativeProjection_surjective_with_prefix` and
`projection_neighborhood_iff`; it simplifies the manuscript's
cone-by-cone nonempty-prefix completion.

`BoringStrongPoint` and `BoringStrongApprox` are subtypes of the
upstream synchronized strong vector and finite vector approximations.
`strongApproximationSystem` proves A.1;
`strongProjection_commutes`, `strongProjection_image_eq` and
`strongProjection_cover` are precisely the three concrete hypotheses
of the upstream projection structure. The final topological
instantiations require compilation of the remaining topology imports.

`finitePrefixBoring_realized` shows that finite boringness of the
root and all finite boundaries suffices for a boring infinite
realization of a prefix of an ordinary synchronized strong vector;
the ordinary continuation may be nonboring. This is stronger than
assuming a boring realization, but the independent bridge from the
intrinsic finite ordinary definition to an ordinary realization
is still needed.

`cylinder_isAbstractBaire` and `finiteColourApproximation` derive
the finite-colour approximation theorem in the abstract interface
from the already checked combinatorial Baire theorem. The concrete
`schemeMilliken_relative` proves the literal finite-colouring
statement for full schemes; `strongMilliken_finite` and
`strongMilliken_global` prove the finite-colour claims for realized
finite boring strong products, including products not supplied with
a relative infinite continuation. This is an alternate abstract
proof, not a line-by-line validation of the direct induction in
the manuscript. Density is deferred.


### Intrinsic finite realization, finite tails and direct induction

`IntrinsicFiniteStrongProduct.realize_initialPart` retains exactly the
intrinsic frontiers in an ordinary synchronized strong vector.
`boring_realized`, `boring_relative_realized` and `boring_approx` convert
finite boring data to the existing approximation interface without
assuming an infinite boring realization. `graftFiniteCones_rangeSubscheme_iff`
establishes the exact finite tail comparison, including the empty tail.
`oneStep_finiteColour`, `oneStep_colour_stabilizes`,
`directFiniteColourApproximation` and `schemeMilliken_direct` replay the
direct proof by repeated binary A.4 and the general protected-fusion
interface. These are checked in addition to the earlier abstract
combinatorial proof. The final topology instantiations require the
remaining upstream import closure. Density is deferred.


### Concrete Ellentuck applications

`OrderedForest.schemeEllentuck` applies the actual upstream abstract
Ellentuck theorem to the concrete A.1--A.4 interface and checked metric
closedness. `strongNeighborhoodProjection` assembles the checked
commutation, exact-image and target-neighbourhood covering hypotheses;
`strongEllentuck` applies the existing topology transfer. Both yield
the literal nonempty basic-neighbourhood conclusion. The two
`*_characterization` theorems give the full Baire/Ramsey and
meagre/Ramsey-null equivalences, not only the forward implications.
The topological applications compile in the recovered pinned-source
local replay. This does not yet certify every textual detail of the
manuscript or an ordinary Lake build.

## Density validation: first numerical and probability interfaces

The 2026-12-29 manuscript (`main(20261229-141435).tex`) has the
following new partial correspondences:

- `DensityPathPairs.ordered_hit_pairs` and `path_pair_average` prove
  the finite-path pair count and the weighted terminal-space estimate.
  The identity with the actual tree cone probabilities is still needed.
- `DensityGridDrift.weighted_power_jensen` proves finite weighted
  Jensen for integer powers. `mixed_grid_drift` gives both drift
  inequalities from the pointwise AM–GM comparison, the surjective
  prescription mass and the conditional marginal assumptions.
  `grid_amplification_of_local_drift` telescopes the actual numerical
  loss with the level conservation identity supplied explicitly.
- `DensityAveraging.dense_extension_average` gives exactly the finite
  root-selection conclusion, given the pair moment and grid
  amplification inequalities. The supporting-line proof dispenses
  with the small-level-count case and Bernoulli's inequality.
- `DensityThreshold.finite_height_threshold` gives the quantitative
  tail-selection conclusion with the original budget and constant
  7/8; initializing the threshold at half alpha avoids real roots
  and infinite sums. `many_large_of_average` proves the finite
  correlation counting step.

These are reusable finite weighted inequalities, not yet a theorem
for actual tree grids. The concrete random-walk distributions,
prescription AM–GM/count/marginal hypotheses, cone-step induction,
and independent-boring/fat-density transfers remain outstanding.

## Density validation: actual forest walks and uniform prescription marginals

The numerical interfaces above are now instantiated on finite uniform-successor
walks and actual ambient trees:

- `DensityWalk` constructs positive walk weights from a normalized positive
  initial law; proves the child-fibre conservation, all earlier-level
  marginals, and normalized cone continuation probabilities.
- `DensityForestWalk` constructs finite levels and actual order-theoretic
  parent fibres for Milliken/Mathlib rooted trees. The product parent has
  Cartesian child fibres; its weight is exactly the product of the
  coordinate walks. The ancestor fibre is precisely the product of actual
  ambient cones, and the conditional density is the sum of products of
  coordinate weight ratios (`forest_coneProbability_eq_sum`).
- `DensityWalkPairs.walk_pair_moment` and
  `DensityForestWalk.forest_walk_pair_moment` prove the pair estimate on
  these actual distributions. No marginal or joint-mass hypothesis is
  supplied by the caller.
- `DensityWalkDrift.walkWeight_childAverage` and
  `walk_grid_amplification` prove conservation and telescope on dependent
  finite levels. Local grid drift remains a hypothesis.
- `DensityWalkAverage.walk_dense_extension_average` assembles the actual
  walk and pair estimate with the numerical root-average theorem; only
  the grid-loss bound remains as a hypothesis.
- `DensityPrescriptions.prescription_uniform_average` proves the uniform
  joint readout of arbitrary selected list positions conditional on
  surjectivity, by the coordinatewise swap bijections.
  `factorial_fraction_antitone` proves the claimed monotonicity of
  the permutation fraction.

Next: define the actual independent random lists and goodness event;
prove the Jensen iteration and pointwise mixed-grid AM–GM comparison
for them, the lower surjective fraction bound, and the good-grid
restriction to one entry per successor. Then close finite and infinite
cone induction and the density transfers. No full density theorem is
claimed yet.

## Density validation: surjective counts and the full mixed-grid comparison

The remaining numerical comparison and count now have concrete finite
probability proofs:

- `DensityPrescriptionCount.ontoPrefix_injective` injects the product of
  a bijective initial block and an arbitrary tail into onto lists.
  It uses Mathlib's `Fintype.card_equiv` (from
  `Mathlib.Data.Fintype.Perm`, recovered from the pinned revision).
  `onto_prescription_fraction_lower` gives the exact product lower bound
  for unequal branching.
- `DensityFiniteAMGM.prod_le_mean_of_powers` proves the pointwise AM–GM
  inequality in the needed finite power form using elementary finite
  equalization and integer-power Jensen, without analytic imports.
- `DensityIndependent` gives normalization, monotonicity, slotwise event
  factorization, mixture (total probability), projection, conditioning,
  and resampling identities for arbitrary finite heterogeneous slots.
- `DensityGridLaw.gridProbability_condition_row` proves the exact
  conditional factorization of the good-grid event on fixing other rows.
  `gridProbability_row_amgm` yields its comparison with the average
  of constant-prescription rows.
- `DensityGridCompare.gridProbability_mixed_le` proves the full
  mixed-grid comparison by finite induction over rows and the resampling
  identity. Its conclusion is precisely the generic finite grid
  comparison (Q_s\le R_s); it assumes nonnegative slot weights and
  nonempty lists, but no additional AM–GM or comparison hypotheses.

Next: instantiate the slot weights with actual finite cone laws, prove
the Jensen lower bound for repeated identical draws, connect the
surjective-prescription grid to the event with one entry per successor,
and assemble the actual grid drift and amplification. The full density
Halpern–Läuchli theorem is not claimed yet.

## Density validation: Jensen, surjective restriction and actual cone laws

- `DensityIndependentMap` proves independent coordinate pushforwards,
  single-entry readouts and exact injective row restrictions, preserving
  the product law under unequal slot distributions.
- `DensityGridJensen.gridProbability_jensen` proves the complete
  rectangular-grid Jensen lower bound by activating rows one at a time,
  with the remaining readouts fixed. It includes unequal row lengths
  and the empty family of rows.
- `DensityGridRestrict.gridProbability_surjective` selects one slot
  per prescribed label using a right inverse and proves the precise
  good-grid probability upper bound after restriction.
- `DensityConeLaw` identifies the normalized conditional continuation
  law, its mixture over children and its product over forest coordinates.
- `DensityConeGrid.forestGridProbability_jensen` and
  `forestGridProbability_terminal` establish the actual manuscript
  potential's lower bound and final-level indicator.

These results remove the remaining independent probability and
conditional measure estimates, but do not yet assemble the concrete
prescription averages into the local drift theorem. The cone induction
and boring density transfers remain open in Lean.

## Density validation: generic mixed-grid assembly

- `DensityGridMixture` proves that uniformly mixing each entry of
  a rectangular grid gives the actual uniform average of its conditional
  prescription probabilities. It also proves the full and surjective
  prescription readout-sum identities.
- `DensityMixedGrid.gridProbability_mixture_drift` proves both local
  drift inequalities for independent finite mixtures. It requires only
  a lower bound on the onto prescription fraction and a lower bound
  on the original mixed potential; the pointwise comparison, mixture
  and all prescription averages are conclusions of checked lemmas.
- `DensityUniformGridDrift` proves nonnegativity and normalization
  of the uniform mixture and its grid Jensen bound.

The generic drift remains an interface, not a proof of
`lem:grid-amplification` on ambient forest levels. The final specialization
to integer branching bounds and actual forest child averages needs
further elaboration work. No new mathematical error was identified.

## Poset applications: first checked layer

- `PosetWords` proves that the reflexive closure of the written L,R
  witness relation is a partial order, and proves the finite alphabet
  endpoint identities.
- `PosetWords.universalEmbedding` proves the exact two-coordinate
  construction in Proposition `prop:poset-universal` for every
  bijectively enumerated partial order. No homogeneity assumption is
  required. It reuses Mathlib's `OrderEmbedding`.
- `MonotoneBits.system` is a reusable ordered-safe system on
  finite enumerated partial orders. The safe choice sees only the earlier
  prescribed bits. `PosetBinary` checks that the binary endpoint model
  has the required order, its strict comparisons respect lex order, only
  valid intervals decode, and the repeat-bit and constant-letter maps
  are monotone. `BinaryForestModel.boringSystem` transports to the
  actual forest API given a model with the stated level and child
  equivalences; `preserves_reflects` is the actual one-edge equivalence
  under those hypotheses. `PosetWords.concreteBinaryModel` supplies those hypotheses for the actual
  regular binary forest, using Mathlib's `RootedTree` and the existing
  `AmbientTree` interface via `RegularWordTree`.
- `PosetWordSteps` proves the local boring and free-split comparison
  identities. `PosetWords.BinaryScheme.orderEmbedding` now assembles
  the actual full extension scheme into an order embedding of the
  entire ternary-word poset, with no supplied-model hypothesis.
  `image_prec_iff` also handles unequal word lengths.
  `PosetWords.BinaryScheme.nodeImage_iff` identifies the map exactly
  with the selected source levels, with unique preimage;
  `image_eq_of_initialPart_eq` proves that its finite restriction is
  independent of completions. `PosetWords.strongProduct_embedding`
  and `PosetWords.intrinsicFinite_embedding` prove the infinite and
  finite forms of `lem:poset-embedding`. The word-range containment
  equivalence is checked by `image_range_subset_iff`. The stronger
  induced-system correspondence in the preceding paragraph still
  needs the compressed scheme transport and composition argument.
- `PosetWords.Envelope` proves the marked-level bound `1+k+4^k`
  and repeated-column property. `OrderedForest.FullScheme.compress`
  composes actual full boring maps with common basic choices at omitted
  splits and proves the relative subscheme and route-retention laws.
  `PosetWords.Envelope.boundedEnvelope` now constructs the actual
  finite subscheme of height exactly `1+k+4^k` and proves coverage of
  every prescribed word, including the empty family. Its projection
  gives the boring finite strong product in `lem:poset-envelopes`.
- `PosetWords.bigRamsey_poset` and `PosetWords.bigRamsey_universal`
  prove `thm:poset-brd` via the actual bounded envelope, scheme
  Milliken and the finite colour vector indexed by genuine embeddings.
  The bound is `|V|^|A|` with `V` the finite word poset of height
  `1+|A|+4^|A|`. Universality of the countably infinite partial order
  supplies an embedding of the countable word poset, and its own
  enumeration supplies the reverse embedding. No geometric cover or
  envelope Ramsey hypothesis remains.
- `PosetWords.DenseCoding.block_cover` proves the initial
  block-cover construction in `thm:poset-coding` with strictly
  increasing boundaries.
- `OrderedForest.compressedFullMapEquiv` and
  `sampleCompressedAbsolute_image` prove exact two-way transport
  of full boring maps between any retained levels.
- `PosetWords.DenseCoding.codingMap_pair` and `paddingMap_word`
  verify the manuscript's pre-split map and zero padding, including
  their exact endpoint words. `exists_compressedBasicChoice` proves
  that composing those maps with a full boring split gives a genuine
  compressed basic choice with the required endpoint equality.
- `DenseCoding.BlockWords.lift_image_suffix`,
  `DenseCoding.selectedWords_unique` and `DenseCoding.codingLift_prefix`
  prove the temporary prefix construction, unique choice of coding
  words and independence of finite extensions.
- `FullScheme.intervalScheme_refines`,
  `DenseCoding.BlockWords.intervalMap_val` and
  `DenseCoding.BlockWords.exists_relativeLift` justify the exact
  regrouping of omitted maps, on every source node.
- `FiniteBinaryScheme.exists_relative_with_embedding` turns containment
  of finite poset word ranges into a relative scheme realizing the same
  word map. `DenseCoding.finiteCodingLift_factor` and
  `DenseCoding.finiteCodingTreeRamsey` prove the full coding-tree theorem,
  coloring the actual maps, not their presentations. The finite source
  coding tree is extended arbitrarily past its height; prefix coherence
  proves that the choice is immaterial.
- `DenseCoding.codingNodes_universal` proves the concluding claim
  that dense coding nodes contain every countably infinite partial order.

Both poset Ramsey theorems are now proved. The stronger induced-system
correspondence (that transport by the binary embeddings identifies the
boring systems in both directions, on all maps) is still a separate
pending statement; it is not required by the formalized coding Ramsey
proof, which uses range containment and exact relative projection.


## Density validation: actual grid amplification and dense extensions

This supersedes the earlier partial grid-drift and dense-root entries.

- `gridProbability_mixture_drift_natCard` avoids a dependent Fintype
  instance conversion by using Mathlib's `Nat.card`;
  `uniform_mixed_grid_drift` gives the integer-bounded local estimate.
- `forestConeWeight_uniform_mixture` and
  `forest_childAverage_eq_uniform` identify the genuine coordinate
  successor laws and the ambient forest child average.
- `forestGridProbability_drift` proves both inequalities in
  equation `eq:mixed-grid` for actual forests.
- `forest_grid_amplification` proves all of Lemma
  `lem:grid-amplification`; `forest_dense_extension_average` and
  `forest_infinite_dense_extensions` prove both parts of Lemma
  `lem:dense-extensions`, no local drift assumption remaining.
- `forestExtensionProbability_pos_exists` gives actual continuation
  nodes above every immediate successor with every readout in the
  terminal dense event. `forest_dense_two_level_grid` proves the
  height-two grid conclusion with the explicit numerical budget.
- `forest_many_dense_extensions` verifies the finite count of high
  success levels used in strong correlation. The split-coordinate
  conditioning in that corollary still requires formalization.

The following update closes the shifted cone measure transport, geometric gluing, and qualitative finite induction. Still open: the quantitative branching arithmetic and bound, infinite coherent induction, the full density corollaries and independent boring transfers. The threshold selection
inequality is checked by the geometric alternative, rather than the
new rank-integral proof. No mathematical error was identified in this
pass.


## Density validation: split cone measure, gluing and uniform finite height

- `coneChildEquiv` and `cone_treeWeight_eq_coneWeight` identify every
  child fibre and the random-walk law of the actual re-rooted cone.
- `splitConeForest_branching` verifies the inherited coordinate bounds,
  and `splitDenseEvent_density` proves the exact density identity
  immediately preceding Observation `obs:cone-step`.
- `gluedStrongTree` and `glueSplitForest` construct actual strong
  subtrees, on exactly the shifted synchronized levels; the root and
  successor goodness assertions are `glueSplitForest_good_zero` and
  `glueSplitForest_good`. The finite prefix formulation also follows
  from `glue_goodPrefix`.
- `denseTail_card`, `denseTail_mem`, and `denseTail_density` transport
  the high-probability level set exactly, including its finite count.
- `finite_densityHL` proves the entire qualitative finite-height
  conclusion of `thm:density-hl`, with a uniform threshold depending only
  on height, dimension, a common branching cap, and density. The
  representation is an infinite strong vector subtree with the first
  finitely many levels good. It does not claim the paper's explicit bound.

The remaining density HL tasks are the explicit exponent and budget
arithmetic, the quantitative finite theorem, and the coherent infinite
iteration. The correlation/last-level corollaries and independent boring
transfers still need their own end-to-end proofs.


## Density validation: the quantitative finite theorem

- `branching_factorial_bound` and `gridGamma_lower_pow` prove the
  factorial estimate and product lower bound using Mathlib's
  exponential series (the non-strict estimate suffices).
- `densityExponent_step` and `split_densityExponent_le` prove the
  manuscript's exact exponent recursion and split exponent inequality;
  `densityTailExponent_ge_four` gives the lower bound in the induction.
- `finite_density_budget` and `finite_density_budget_large` prove
  the two root-average budgets. In the higher-height case it suffices
  to use R ≥ (8/ε)^(2M), giving γ R α ≥ (32/3)^M > 12.
- `density_height_two` packages the positive extension event into
  an actual strong subtree. `finite_densityHL_quantitative` proves
  the entire induction with the precise heterogeneous branching exponent.
  The high-density tail search uses the checked geometric threshold
  lemma instead of the rank integral.
- `finite_densityHL_unary` gives the exact trivial bound of k levels
  when every coordinate has branching bound one.
- `finite_densityHL_explicit` proves the finite statement with the
  manuscript's ceiling, and
  `finite_densityHL_explicit_infinite_levels` includes infinite level sets
  at finite height.

The infinite-height statement, the full correlation and last-level
corollaries, and independent boring transfers remain pending. The
finite-height statement now has no unverified numerical hypothesis.


## Density validation: infinite height and strong correlation

- `diagonalStrongTree` and `diagonalStrongForest` realize coherent
  finite prefixes as genuine strong trees and synchronized forests.
  The limit is independent of the density argument; it uses only the
  actual selected-frontier agreement and strong-subtree fields.
- `InfiniteDensityState.splitState` verifies the next infinite dense
  level set, all heterogeneous branching bounds and the exact new
  density threshold. `InfiniteDensityState.denseApprox_coherent`
  proves that backwards gluing preserves every previously chosen
  frontier, and `InfiniteDensityState.denseLimit_good` transfers all
  these good frontiers to the diagonal limit.
- `infinite_densityHL` completes the infinite-height conclusion of
  `thm:density-hl`, in addition to the already checked explicit
  uniform finite theorem.
- `gridCorrelation` proves that one supported fixed array can be
  selected such that every retained-block readout has probability at
  least the original simultaneous grid probability.
- `forestCorrelationAt_of_le` identifies those probabilities with the
  actual product of conditional cone weights, and verifies that the
  fixed array stays above the specified children.
- `forest_strong_correlation_finite` and
  `forest_strong_correlation_infinite` establish all of
  `cor:density-correlation` with the stated count and density threshold.

Remaining: the last-level density corollary and the independent boring
and fat-density transfers.

## Density validation: prescribed terminal level

- `independent_pullback_expectation` and `independent_dense_pullback`
  prove the exact mixture identity and select a supported map whose
  pullback has at least the terminal density.
- `treeWeight_cone_mixture` and `forest_dense_pullback` specialize the
  identity to actual uniform-successor walks, including the case j=n.
- `terminalSelection` and `terminalSelection_frontier_subset` realize
  earlier frontiers inside their original strong-tree frontiers and the
  terminal one inside the image of the specified continuation. The
  selected levels have the required order, even when the height is one.
- `finite_densityHL_last_level` proves the prescribed-maximum-level
  corollary at exactly the finite theorem's budget. No density
  assumption on the earlier levels is used.

The remaining density statements are the independent boring and
one-level-extension (fat-density) transfers.

## Density validation: independent boring extensions and one-level transfer

- PrunedKernel.ambient_level identifies the same ambient level of each
  retained node. IndependentEdges.kernel is the actual pruned subtree
  of boring nodes.
- endpoint_boring_iff_segments and goodProductEquiv identify the
  original ordered boring maps and boring products with singleton
  paths in the pruned kernel.
- liftStrong, liftStrong_segment, liftStrong_good complete the
  remaining ambient branches and preserve precisely the good frontier
  nodes; independentStrongProduct_to_ordered verifies actual boring
  root and joint boundary maps.
- finite_ordered_independent_densityHL,
  infinite_ordered_independent_densityHL,
  finite_ordered_independent_densityHL_infinite_levels, and
  finite_ordered_independent_densityHL_last_level prove the density
  corollaries at their exact budgets.
- selectedStrongBoringSystem_independent and
  allLevelConeModel_independent verify inheritance of independence;
  relativeDensityLift preserves all dense readouts under actual
  strong composition.
- schemeDensityLift preserves the fixed prefix and exact tail levels
  while transferring membership of every one-step approximation;
  schemeDensity_infinite proves the infinite scheme case with the
  pulled-back density events.

## Finite schemes and actual protected arbitrary-cone density

- schemeDensityLift_finite verifies containment of every finite range
  subscheme extending the prefix in precisely the first m+k blocks.
  schemeDensity_finite and schemeDensity_finite_infinite_levels give
  the exact finite bound (no density assumption on the continuation).
- rootSetConeForest, rootSetConeEnum_ambient and rootSetConeModel realize
  the actual arbitrary-root-set cone forest, including multiple roots in
  the same component. rootSetConeModel_independent verifies its induced
  independence; the earlier supplied-model bridge is discharged.
- rootSetGraft_boring, rootSetGraft_prefix and rootSetGraft_carrier_iff
  construct an actual ambient boring refinement with the protected
  prefix and exact selected-cone carrier. rootSetGraft_good transfers
  every retained good tuple to the density event.
- protectedDensity_finite, protectedDensity_infinite and
  protectedDensity_finite_infinite_levels give all heights in this
  representation at the original bounds.
- composeVector_boring, composeVector_prefix and
  composeVector_protectedDensity verify composition into the original
  containing strong forest, with exact ambient carrier readout.

All scheme cases and the strong cone-density theorem are proved.
Remaining manuscript correspondence: assemble the full intrinsic
one-step approximation / selected-cone equivalence and the full
root-extension tuple comparison for arbitrary root sets; the stronger
poset induced-system identification remains open.


## Intrinsic strong one-step density and arbitrary-root refinements

- RootSetRefinement proves the actual boring root-extension bijection,
  including preservation and reflection of boring tuples.
- RootSetEndpointTuples and RootSetTupleMap give both directions between
  boring cone tuples and boring endpoint maps on exactly the chosen root
  set, with exact endpoint images.
- StrongOneStepDensity reads the entire next source level of an actual
  boring strong product. IntrinsicStrongDensity proves containment of
  every such extension in the dense family for finite and infinite
  heights, including finite height on infinitely many dense levels.
  No density assumption is made on any infinite continuation.
- EmptyStrongDensity gives the same readout for the empty prefix.
  StrongStepApproximation proves that the unchanged prefix and the
  entire next level determine the finite approximation.

Remaining representation work: realize every good cone tuple as an
intrinsic one-step approximation over the fixed prefix and explicitly
assemble the original-forest finite-carrier crosswalk; the stronger
poset induced-system identification remains separate.


## Actual one-step approximation density and relative finite transport

- StrongStepRealization appends a safely completed boundary map to a
  fixed nonempty boring prefix; the entire next frontier is exactly
  the prescribed endpoint image.
- StrongStepEquiv is a bijection between good boundary-cone tuples
  and actual finite boring approximations extending that prefix at a
  specified relative level. EmptyStrongStepEquiv gives the corresponding
  empty-prefix bijection. The proofs do not store any infinite realizer.
- StrongApproximationDensity and EmptyStrongApproximationDensity
  define density directly for families of these finite approximations
  and give all finite and infinite height variants with exact bounds
  and finite-truncation containment.
- RelativeStrongApproximation gives the actual finite-carrier image
  under composition, preserves and reflects finite-carrier containment,
  and identifies the induced finite space with its original-forest
  image.

The remaining density representation issue is the converse induced
system identification: an ambient boring finite approximation whose
carrier lies in the containing strong forest must arise from a boring
approximation in its induced system. This is also the residual direction
of the manuscript's early induced-system equivalence. The stronger
poset induced-system identification remains separate.


## Exact induced strong approximation spaces and poset safety

The former converse induced-system representation obligation is now
checked. StrongProductFactor factors an ambient strong subtree through
the identity compression, and StrongVectorFactor synchronizes those
factors. StrongTailReflection handles arbitrary active domains and
different starting levels; StrongBoundaryReflection reflects the entire
joint boundary prescription. RelativeStrongEquivalence gives exact
equivalences for ambient boring infinite points and finite
approximations contained in a boring strong forest. Its finite
realization theorem requires only finite-carrier containment, not that
the original infinite realizer is contained.

For the poset application, PosetInducedSafety identifies selected nodes
with source binary vectors, preserves their comparison relation, labels
each actual child by the free bit, and proves compatibility of both
actual edge maps. selectedPrescriptionEquiv_boring_iff is the exact
two-way boringness statement for the correspondence of all partial
prescriptions. The explicit word-map composition and factorization now follow
from the following exact binary realization theorems.


## Exact poset word-map composition and factorization

`BinaryForestModel.endpointMap_boring_iff` characterizes actual partial
binary endpoint maps by preservation of the componentwise comparison.
`BinaryStrongEmbedding.realize_node_word` completes any synchronized
comparison-preserving and free-split-preserving node embedding without
altering its selected node images. Prefix induction proves both
ancestry and free-bit reflection.

`BinaryScheme.compose_sourceLevel_iff` identifies the selected node
sets of the composite, and `BinaryScheme.compose_image` proves the
literal ternary word-map composition identity. The converse
`BinaryScheme.image_range_subset_iff_exists_compose` is exact without
thinning, and `BinaryScheme.factor_image_unique` proves uniqueness of
the factor word map (not of arbitrary off-carrier completions).
`BinaryScheme.compose_finiteEmbedding` and
`FiniteBinaryScheme.embedding_range_subset_iff_exists_compose` give
the corresponding statements at every finite height, including zero.
The manuscript's poset composition review TODO can therefore be retired.


## Removal of the final partial marks

`OrderedForest.default_root_iff` identifies agreement of
the actual ambient root map with equality of the default root product.
The finite-prefix and infinite uniqueness declarations
`defaultStrongProduct_initialPart_unique` and
`defaultStrongProduct_unique` apply the existing full-scheme
agreement API. In the finite result the ordinary realizer beyond
the prefix is arbitrary.

`OneRightCounterexample` instantiates the at-most-one-right safety
system on the actual one-dimensional binary ambient tree using
`Forest.ordered` and transport along the actual child equivalences.
`right_every_node_boring` checks the root-to-node map, and
`right_red_density` computes the mass of the red nodes using
`Density.treeWeight`, not a separate counting-only abstraction.
`right_no_red_second_level` applies to a finite prefix of an ordinary
strong vector subtree with only the finite boringness hypothesis.
`right_density_counterexample` packages the three claims together.
