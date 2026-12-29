# Historical development notes

This archive preserves the earlier incremental README. Later entries may supersede earlier status claims. For release evidence and current API see [README](../README.md) and [release audit](release-audit.md).

# lean-boring-milliken

Reusable Lean 4 library for Milliken's theorem with boring extensions.
The main Halpern–Läuchli, Milliken, Ellentuck, density and poset
application theorems are formalized. The manuscript validation markers
distinguish exact statements from statements formulated through the
ordered-forest interface; this is not a claim that every unmarked
expository sentence is formalized. GitHub Actions runs the strict
verification gate against the pinned dependencies.

## Build and verification

The project pins Lean 4.35.0-rc3, Mathlib, `lean-milliken`, and a newer `lean-ramsey-space-todorcevic` revision than Milliken’s own pin.
The public Lake workflow has passed with the pinned dependency set. To reproduce:

```sh
lake exe cache get
bash scripts/audit_all_axioms_local.sh
```

The local gate checks dependency pins and source hygiene, module reachability,
a full build of the exported library, all manuscript-linked declaration names
and source blobs, and each transitive `#print axioms` result. Only `propext`,
`Classical.choice` and `Quot.sound` are accepted. The latest recovered local replay uses the pinned Lean toolchain and
recovered dependency modules. Public Lake run 52617133411 completed
successfully, independently checking the preceding revision against
the full dependency build.
See `docs/local-verification.md` for the precise boundary.

## Reusable interfaces

* `OrderedSafety`: dependent partial prescriptions on a finite ordered level;
  right-to-left total completion, original-prefix rule, preservation of
  prescriptions and default successors before the original domain.
* `DefaultSuccessors`, `DefaultGaps`, `DefaultInduced`, and `DefaultForest`:
  the default is the safe successor for the empty earlier prescription, not
  necessarily the least child. The full default map is boring; defaults
  agree with original default paths across retained levels and with the
  boundary-map images of ambient defaults in selected strong subtrees.
  The current manuscript calls this choice the default successor; older
  `left`-named declarations refer to the same distinguished successor and
  remain available.
* `SafeInduced` and `SafeForest`: for one selected-level gap, the induced
  safe successor for any prescription is the boundary-map image of the
  ambient safe successor for the pulled-back prescription.
* `Conditioning`, `ConditionedCompletion`, `SuffixConditioning`, and
  `SublevelConditioning`: fixed admissible prescriptions, joint completion
  on free coordinates, and induced ordered-safety systems on arbitrary
  order-preserving selections. The local gate checks a coupled example with
  free nodes on both sides of a fixed node.
* `BranchConditionedEvolution`, `BranchConditionedPaths`, and
  `RootBranchConditioning`: a fixed boring branch induces an ordered-safe
  evolution on the roots to its right. On an ordered forest with the branch
  in the first root, these are exactly the other trees, independently of
  coordinate order. A conditioned boring path family can be completed in
  the ambient system while retaining the fixed branch, all chosen free
  paths, and default paths to its left. A coupled example tests this without
  independence. `ForestWithout` identifies the conditioned evolution with
  an actual forest of the remaining components, and `BranchReflect` proves
  that conditioned and ambient joint boringness agree after adjoining the
  branch. `BranchConditionedDense` applies the lower-dimensional dense
  product theorem to the induced coloring of actual boring tuples.
  `BranchTupleMaps` transfers conditioned homogeneous maps to ambient branch
  slices. `BranchTaskDiagonal` schedules the finite-level requirements and
  fuses the resulting boring paths. `BranchSliceForest` proves the branch
  claim for actual product tuples and full endpoint maps, assuming the
  lower-dimensional dense product theorem. `PrioritySlices` proves the final
  finite priority step from the branch claim and default stability, and
  `DimensionInduction` transfers it to actual ambient endpoint maps.
  `SelectedForestInduction` now applies lower-dimensional density to an actual
  selected strong forest; the stabilizing strong product is supplied by
  the actual fusion in `ActualFusionStability`.
  `DefaultBeforeFree` and `DefaultBranchConditioning` prove the ordered-safe
  compatibility of free paths with all default branches to their left.
  `FreeConeSelection`, `FreeConeForest`, and `PartialConeGeometry` realize the
  common free-cone evolution as the actual forest of cones in the other `d`
  components. `PartialConeVector` identifies its boring tuples and actual
  endpoints. `PartialConePrefix` applies the `d`-dimensional strong theorem
  to the original product coloring with a separate boring prefix for each
  default branch. For prefixes sharing the free base nodes, it identifies
  the resulting ambient free endpoints and derives the required left order
  from the first-component order. `FreeConeProductCompletion` completes an
  actual boring cone product to a boring ambient strong product, keeps fixed
  initial levels, and follows defaults to the left of active selected paths.
  `FreeConeInclusion` proves that its restriction to the free cones is exactly
  the chosen product, including all boundary endpoint maps. `AllLevelCompletion`
  now makes the same construction in the actual forest of all cones above
  any ambient level, with the original selected product and default paths.
  `BoringConeRefinement` grafts this product onto the protected finite prefix
  and proves exact agreement on the chosen cones. Its root extension is a
  boring bijection onto the first selected tail level and preserves and
  reflects ambient tuple boringness. `BoringConeRefinementTuples` also
  identifies boring tuples in the refined product itself. For the actual
  non-omitted cones, `PartialConeVectorRefinement` combines the homogeneous
  vector with the protected graft. `PartialConeFullDefaults` proves that
  default paths in the distinguished component agree with ambient defaults
  throughout the graft. `PartialConeStableVector` shows that earlier stable
  tuples at and below the protected level remain stable in the refined
  product. Showing that the newly processed tuples become stable and fusing
  the refinements remain to be connected to the manuscript induction.
* `Forest` and `ForestEnumeration`: a bridge to actual `Milliken.AmbientTree`
  nodes and edges. Coherent level enumerations are derived from the given
  coordinate and local child orders; both the parent-block order and the child
  order within each block are preserved. `ForestRootOrder` additionally accepts
  any root permutation independently of the product-coordinate order.
* `LevelEnumeration`: a reusable construction of coherent enumerations from
  any sequence of finite ordered child sets with unique parents.
* `LeftStabilization` and `NestedLevelFusion`: finite-vector pigeonhole on
  any infinite set, nested infinite reservoirs and increasing levels. The
  chosen levels stabilize the default-path colour vectors for the roots and
  for every node immediately above each retained level.
* `SelectedStrongTree`, `DefaultStrongTree`, `DefaultStrongBoring`,
  `DefaultNodeBoring`, and `DefaultStrongColours`: chosen continuations form
  an actual strong subtree. In one coordinate, suitable default paths have
  a boring root and boring boundary maps, and preserve the color of ambient
  boring nodes while staying in the selected tree.
* `StrongEvolution` and `DefaultStrongEvolution`: all selected levels carry
  an induced ordered level evolution, whose boring prescriptions agree with
  the actual selected successors. On default strong trees, its default steps
  are the original default paths; finite colorings stabilize along them.
  The full strong-subtree refinement interface remains open.
* `StableColours`: for any finite coloring of a preorder, every point has
  an extension above which the set of reachable colors remains constant.
  `BoringNodeColours` instantiates this on actual boring nodes of a
  one-coordinate ambient forest and shows that its root is boring.
* `FinitePriority`, `OneDimensionalBase`, and `ForestBase`: a single boring
  path can be completed while nodes to its left follow defaults; processing
  finitely many nodes in order preserves earlier good images. For a
  one-coordinate actual forest, the somewhere-dense conclusion follows if
  the colouring is stable under every boring node's default successor.
  `StrongEvolutionParents` and `StrongEvolutionRoots` construct the unique
  parent decoder and identify the roots of the selected evolution.
  `DefaultStrongBase` combines these results with the stabilized default
  paths and obtains a homogeneous witness in the selected evolution. Its
  `NodeBoringPaths` and `DefaultStrongChild` prove that a selected boring
  root tuple represents an ambient boring node, so the witness uses the
  original coloring directly. `NodeBoringReflect` and
  `DefaultStrongReflect` prove the converse in this one-coordinate default
  subtree: selected and ambient boringness agree. `StrongLiftPaths`
  lifts any finite boring path family from a strong subtree with boring
  boundary maps to ambient paths on its selected source domain.
  `StrongFullLift` completes these paths after composing with the preceding
  boundary map for any synchronized product with boring boundaries;
  `DefaultStrongFullLift` specializes this to a default tree.
  `DefaultStrongTransfer` proves the resulting
  map is homogeneous for an arbitrary finite colouring in one coordinate,
  and derives the universal one-dimensional somewhere-dense statement for
  actual products and full endpoint maps, as well as its dense corollary.
  `StrongTupleComparison` identifies induced and ambient boring tuples for
  arbitrary synchronized boring strong products. `StrongHomogeneousTransfer`
  transfers a homogeneous witness to a full ambient endpoint map in this
  generality, using the original product colouring. Its assumptions are
  packaged as boringness of the root map and all boundary maps. The
  manuscript-fidelity review and a complete standard build remain open.
* `SelectedForestPaths` constructs synchronized strong products from a
  boring root product and ambient path families. `DefaultStrongProduct`
  specializes this to default paths in any finite dimension.
  `DenseWitnessSchedule` chooses successive homogeneous maps with a common
  color, and `DenseImpliesStrong` uses them to derive a monochromatic boring
  strong product from the dense homogeneous conclusion. The statement is
  expressed using actual forest products and original colorings; the
  manuscript-fidelity review and a standard Lake build remain open.
* `Paths`: finite sequences of ordered levels, completion of induced maps,
  preservation of prescribed paths, and the default-path property. The variables
  have different child types at each node, with no global branching bound.
* `LongMaps` and `ForestLongMaps`: construct the basic maps traced by a
  family of long paths, prove restriction and completion laws, and add a
  path using only the original earlier prescriptions. The forest bridge
  identifies these transitions with actual ambient-tree edges.
* `EndpointPaths` and `ForestEndpoints`: reconstruct paths from actual
  endpoint-defined partial extension maps at any starting level; prove that
  boringness is independent of the chosen paths; and provide restriction,
  safe one-node extension, and full boring completion of such maps.
* `PathComposition` and `ForestComposition`: compose partial long maps at
  a common level, with the exact partial-function domain and endpoints.
  Boring maps remain boring, and the zero-gap identity is full and boring.
  The resulting endpoint function does not depend on the safe-choice system
  used in its construction.
* `GapTransport`, `BoundaryGap`, `ForestBoundaryGap`, and `StrongBoundary`:
  enumerate actual selected nodes in ambient order, construct the map from
  their immediate-child boundary to the next selected level of synchronized
  Milliken strong subtrees, and complete its paths. If that map is boring,
  the completion yields an induced ordered-safety system without moving any
  boundary path. Packaging the result into the manuscript's complete infinite
  strong-subtree system remains work.
* `StrongSuccessors` and `SafetyTransport`: the immediate children of each
  selected source node correspond bijectively and in order to its actual
  selected descendants at the next level. Ordered safety transports to these
  descendants. Assuming the boundary endpoint map is boring, the induced
  predicate is equivalent to boringness of a corresponding long path map,
  whose endpoints are exactly the prescribed selected descendants. This checks
  one gap, not the infinite refinement or projection constructions. The source order of
  `strongChildOrderIso` is the supplied local child order, not the ambient
  tree's ancestor order.
* `LongGapSafety` and `ForestThinning`: retaining all nodes on selected
  levels gives an ordered-level system whose children are exactly the ambient
  descendants on the next retained level. Its boringness is the original
  long-map boringness, and its safe completion depends only on earlier
  prescribed paths. Its unique-parent interface permits repeated thinning.
  `CompressedForest` packages the retained levels as actual ambient trees.
  `GenericThinPaths` also supports arbitrary ordered evolutions with unique
  dependent edge names. `CompressedProductNodes` checks that the boring
  product correspondence preserves every actual ambient node.
* `HLDiagonal`: a strictly increasing schedule dominates finite families of
  failure bounds, and a finite-color/cofinal-witness lemma supplies one color
  at every level under downward closure.
* `HomogeneousRestriction` and `ForestHomogeneousRestriction`: a full boring
  homogeneous endpoint map can be restricted to an earlier source level by
  first following default paths. The endpoint formula, boringness, base and
  color are preserved. Cofinally many such maps admit one common color at all
  earlier source levels. `ProductHomogeneousRestriction` states these results
  for actual boring products and componentwise extension.
* `ProductFailureSchedule`: if the dense homogeneous conclusion fails, the
  finite sets of boring products yield a strictly increasing schedule starting
  at zero on which no later-level homogeneous map exists above an earlier
  scheduled base.
* `ThinTailLift`, `CompressedTailLift`, and `CompressedOriginalHomogeneous`:
  lift boring paths from an arbitrary retained level, transport full
  homogeneous witnesses to the original forest with the same base and color,
  and combine product-witness transport with the failure schedule. The last
  step gives `productSomewhereDense_implies_dense`, for the stated universal
  ordered-forest versions of `SD` and `DS`. The precise correspondence with
  the manuscript and a full standard-build replay still require review.
* `RelabelEvolution` and `RootPrefix`: relabel every edge of an ordered-level
  evolution through node-dependent equivalences without changing its node
  indices. Whole boring path families, boring root tuples, their images, and
  homogeneous-map witnesses are preserved and reflected; parent decoding
  across consecutive gaps factors through the intermediate level. Default
  paths form a jointly boring map, and their image of a boring tuple remains
  boring and extends the original tuple. `CompressedForestHomogeneous`
  identifies the actual compressed forest with this relabeling.
* `RootTuples` and `ForestTuples`: jointly boring root-to-level paths,
  coordinatewise extension, and homogeneity for colorings defined on boring
  tuples. For a boring partial path map containing a tuple in its domain,
  the image is boring exactly when the original tuple is boring. A
  synchronized product of actual ambient-tree levels is identified with
  the component-preserving root-indexed tuples, and its boringness with
  the actual root-to-endpoint map. An actual boring partial endpoint map
  preserves and reflects root-tuple boringness on its domain, and the path
  images are its actual endpoints. `ProductAssembly` joins the product and
  endpoint-map representations across the zero shift: the product-tuple
  image is represented by its actual root-indexed paths.
  `ProductColourTransport` identifies actual boring level products with
  boring root tuples, transports colorings bijectively, and identifies
  coordinatewise product extension with root-tuple extension. Full witness
  transport through compression is in `CompressedOriginalHomogeneous`.
* `RequirementFusion`: a generic protected fusion meets finitely many
  hereditary, locally refinable requirements at each stage, assuming fusion
  completeness. Upstream `Finitization.fusionComplete_of_isMetricallyClosed`
  supplies that assumption from finitization and closedness without using A.4.
  The concrete ordered-forest stabilization is now proved separately in
  `ActualFusionStability` using the lower-dimensional vector strong theorem.
* `BoringHalpernLauchli`: the uniform finite-colour dimension induction
  closes the SD, DS and SS statements in all positive finite dimensions
  in the actual ordered-forest interface, with no stabilization assumption.
* `Examples`: the at-most-one-right system is ordered-safe but not independent.
* `MonotoneSafety`: the manuscript's monotone-label construction is ordered-safe
  for any finite level with a transitive relation refining its order and any
  linearly ordered label type with a bottom element. When a node lies strictly
  between two comparable nodes and there are two labels, it has no universally
  safe successor. Children need not be uniquely determined by their labels.
* `Density` and `InfiniteExtraction`: reusable weighted telescoping, averaging,
  and the finite-to-infinite density extraction lemma.
* `FullExtensionMap`, `FullScheme`, and `FullSchemeProjection`: actual full
  boring maps and schemes, height-one product equivalence, and absolute
  surjectivity onto boring strong products by safe completion.
* `FiniteScheme`, `SchemeRangeOrder`, `SchemeApproximations`,
  `FiniteSchemeOrder`, and `SchemeFinitization`: finite prefixes, their
  reconstruction and realization, the range-ancestor order, and A.1/A.2
  in the upstream abstraction.
* `SchemeSplice`, `SchemeDepth`, `SchemeAmalgamation` and
  `SchemeBlockPaths`: exact depth, relative extension of finite schemes,
  both A.3 clauses (including neighbourhood equality), metric closedness
  and fusion completeness for the range order, and blockwise traversal
  of ambient maps along unique ancestor routes.
* `SchemeBasicChoices`, `SchemeCompositionOrder`,
  `FiniteSchemeComposition` and `SchemeFullComposition`: the
  finite and infinite range order is equivalent to omitted-level
  composition, including arbitrary basic choices on the ranges
  and simultaneous boring choices. Full boring maps compose,
  and partial endpoint maps admit safe basic choices at any
  skipped level preserving all prescribed endpoints.
* `AbsoluteFullMap`, `SchemeRelativeCompletion`, `SchemeProjectionRanges`
  and `SchemeRelativeProjection`: relative completion inside any
  nonempty interval of a given scheme and relative surjectivity of
  the infinite projection in positive dimension. Every contained
  boring strong product lifts to a full boring subscheme of that
  containing scheme.
* `SchemeProjectionOrder`, `FiniteSchemeProjection` and
  `FiniteRelativeProjection`: projection membership is characterized
  by the ancestor ranges of all earlier blocks; finite projection is
  independent of the chosen extension, is compatible with prefixes,
  and is monotone. Both directions of relative projection are proved
  in positive dimension, including finite boring strong products
  represented as realized finite prefixes. The intrinsic finite-product representation is now checked separately.
* `TailMapTransport`, `TailBlockTransport`, `SchemeTailRebase` and
  `SchemeOneStep`: transport full boring maps and the range order to
  the induced all-level cone forest, rebase actual tails and graft
  refinements, identify one-step approximations, and lift intrinsic
  height-one root products relatively.
* `RelativeBoringHL` and `SchemePigeonhole`: relative boring
  Halpern–Läuchli inside any given infinite boring strong product,
  the concrete A.4 theorem, and the upstream
  `AbstractRamseySpace` instance (A.1–A.4) for full schemes in
  positive dimension. Metric closedness is proved separately in
  `SchemeAmalgamation`.
* `SchemeNeighborhoodLift` and `StrongApproximationProjection`:
  exact projection of every nonempty basic scheme neighbourhood
  with its prescribed full prefix, plus lifting every nonempty
  target neighbourhood. The target A.1 interface reuses the
  Milliken library's synchronized vector-tree and finite-vector
  types, restricted to boring products.
* `IntrinsicFiniteBoring`: a finite boring prefix of an ordinary
  strong vector has a boring infinite continuation, without
  assuming its given ordinary continuation is boring.
* `IntrinsicFiniteStrong`: intrinsic finite strong frontiers admit an ordinary
  infinite realization; boring finite boundaries yield absolute and relative
  boring realizations.
* `FiniteSchemeTail`: exact relative finite-height graft/tail equivalence.
* `DirectSchemeMilliken`: the direct finite-colour induction using repeated
  A.4 and abstract depth fusion.
* `SchemeMilliken`: finite-colour Milliken for full schemes (including
  the literal local-colouring formulation) and for all contained
  realized finite boring strong-vector approximations, using the
  abstract combinatorial Baire theorem without topology imports.
* `ConcreteEllentuck`: the two concrete topological Ramsey-space
  theorems and their full Ellentuck characterizations; the checked
  scheme and strong-product interfaces instantiate the existing generic
  abstract theorem and projection transfer.
* `ProjectionCore`: backwards-compatible re-export of the general projection
  transfer in `RamseySpace.NeighborhoodProjection`.

Boring Halpern–Läuchli, finite-colour Milliken and the two concrete
Ellentuck applications are checked in the ordered-forest interface.
Current work prioritizes the final manuscript correspondence audit. The density argument is deferred while the
manuscript is being developed. Local verification uses a reduced-import
replay; a full standard Lake build remains outstanding.
The approximation-system projection theorem is checked upstream and imported
directly. The induced cone systems, concrete scheme axioms, exact strong-product
neighbourhood lift and both finite-colour conclusions are formalized.
The intrinsic finite realization, finite-height tail equivalence and direct
Milliken induction are also checked. The final topological instantiations
compile against the pinned upstream theorem in the reduced-import replay.

For `O : OrderedForest T`, `B : O.BoringSystem`, and an endpoint map
`F : O.EndpointMap s h`, the proposition `F.Boring B` checks the basic maps
on the unique ambient paths. Given `hf : F.Boring B`,
`F.completionMap_boring B hf` proves that `F.completionMap B` is boring;
`F.completionMap_full B` and `F.completionMap_agrees B` give fullness and
preservation of the original endpoints. `F.complete_missing_step B` records
the dependence on the original earlier paths.

See [the manuscript crosswalk](docs/manuscript-validation.md) and
[the roadmap](docs/roadmap.md) for precise verification boundaries.

### Density progress

The density proof has reusable finite weighted components
(`DensityAveraging`, `DensityPathPairs`, `DensityGridDrift`,
`DensityThreshold`) and concrete finite tree random-walk laws
(`DensityWalk`, `DensityForestWalk`, `DensityWalkPairs`,
`DensityWalkDrift`, `DensityWalkAverage`). These cover pair counting,
integer-power Jensen, weighted telescoping, finite root averages, and
quantitative threshold extraction.

The independent rectangular-grid layer proves the exact row comparison,
uniform mixtures, surjective-prescription cardinality and readout
identities, and the actual cone Jensen and terminal indicator.
`DensityBoundedGridDrift` combines the prescription mass and Jensen
bounds for integer branching bounds using Mathlib's instance-independent
`Nat.card`. `DensityForestGridLaw` identifies the actual child fibres,
conditional laws and product-child average; `DensityForestGridDrift`
then proves both concrete drift inequalities.

**The grid amplification lemma and dense-extensions lemma are fully
checked on actual ambient forests.** `DensityForestAmplification`
telescopes the actual drift and proves the finite root average with no
grid-loss hypothesis. `DensityDependentExtraction` and
`DensityForestSelection` give the infinite root selection, as well as
the finite many-high-success estimate at the manuscript's budget.
`DensityGridWitness` turns positive extension probability into an
actual supported good grid; the height-two grid consequence is checked
under its explicit numerical budget.

The actual split forest now has one coordinate for every immediate
successor, and inherits the original coordinate branching bounds.
`DensityConeTransport` proves exact child-fibre and conditional-weight
transport. `DensityIndependentTransport` provides supported pushforward
and dependent reindexing lemmas, and `DensitySplitConeMeasure` proves
the identity between density in the split forest and simultaneous
extension probability in the original forest. `DensityConeGluing`
and `DensitySplitConeGluing` construct genuine synchronized strong
subtrees by prepending the chosen root tuple, preserving goodness.
`DensityFiniteHeight.finite_densityHL` (declaration
`BoringMilliken.Density.finite_densityHL`) proves the qualitative uniform
finite density Halpern–Läuchli theorem at every finite height, using a
common branching cap and a good finite prefix of an infinite strong
forest; the bound is independent of the chosen level positions.

The quantitative finite theorem is now proved as well.
`DensityBoundArithmetic` uses Mathlib's exponential-series bound for the
factorial estimate, proves the exact exponent recursion and the
worst-case split exponent, and verifies both numerical budgets.
`DensityQuantitative` proves the full finite statement as
`finite_densityHL_explicit`, including the unary bound N_k = k and
the ceiling of (8/ε)^E_k for nontrivial branching. The finite-prefix
conclusion also applies on infinite sets of levels.

The infinite-height statement is now also proved:
`StrongFrontierLimit` constructs a reusable strong-tree and synchronized
forest limit from coherent finite frontiers. `DensityInfiniteState`
packages the changing dimension, bounds, density and infinite level
set at each split. `DensityInfinite` proves coherence of the backwards
gluing, goodness of every diagonal frontier, and `infinite_densityHL`.
Together with the explicit finite theorem this completes the density
Halpern–Läuchli theorem on bounded-branching pruned ambient forests.

`DensityBlockCorrelation` proves supported conditioning of independent
grid rows in an arbitrary coordinate block and the common lower bound
for every retained readout. `DensityForestCorrelation` verifies the
finite and infinite strong-correlation corollaries at the manuscript's
exact threshold and finite level count, using actual conditional
child-cone laws.

The last-level density corollary is proved at the same explicit bound.
`DensityPullback` proves the supported independent-map expectation and
selection lemma; `StrongTerminalFrontier` realizes a moved terminal
frontier while retaining the earlier strong prefix; `DensityLastLevel`
proves the exact last-level statement on actual forests.

The independent boring density corollary (finite, infinite, finite height on
infinite levels, and prescribed terminal level) is proved. PrunedAmbient
provides actual rooted pruned subtypes, IndependentEdges identifies
singleton-allowed paths, IndependentStrongLift completes the omitted
ambient branches without adding any good frontier nodes, and
OrderedIndependentDensity proves the exact equivalence with ordered
boring maps and actual boring products. Only the good trees need the
uniform branching bound.

InducedIndependence proves independence of actual selected strong and
cone forests. RelativeDensityLift proves transfer through strong
composition, and SchemeDensityLift proves the prefix-preserving
projection lift and infinite one-level density theorem for extension
schemes. SchemeDensityFinite proves the finite-height statement at the
same quantitative bound, with exact finite-prefix containment.
RootSetConeForest realizes cones for arbitrary sets of roots, even
several in a single component. RootSetDensityGraft gives exact selected
carrier membership after completion and protected grafting;
RootSetDensity proves finite and infinite density refinements on these
cones. ProtectedDensityComposition transfers the protected prefix and
dense readout to the original strong forest. RootSetRefinement gives
the actual root-extension bijection and preservation/reflection of boring
tuples. RootSetEndpointTuples and RootSetTupleMap identify jointly
boring partial endpoint maps and cone tuples, including their exact images.
StrongOneStepDensity and IntrinsicStrongDensity cover the entire actual
next source level of every intrinsic extension at the original bounds;
EmptyStrongDensity handles the empty prefix, and StrongStepApproximation
proves uniqueness from the prefix and new level. StrongStepRealization and StrongStepEquiv prove the exact bijection between
good cone tuples and actual finite strong extensions of the nonempty
boring prefix, with no infinite realization stored. EmptyStrongStepEquiv
gives the exact empty-prefix bijection. StrongApproximationDensity and
EmptyStrongApproximationDensity prove the actual finite-approximation
family theorems, not only tuple readouts, at all original bounds.
RelativeStrongApproximation embeds the induced finite approximation
space into the actual original-forest finite approximations, preserving
and reflecting finite-carrier containment. StrongProductFactor and
StrongVectorFactor recover the relative strong tree without thinning.
StrongTailReflection and StrongBoundaryReflection reflect the joint
boring prescriptions, and RelativeStrongEquivalence identifies both the
finite and infinite induced approximation spaces with exactly the
ambient boring approximations or points contained in the chosen forest.
The finite threshold selection inequality is checked by the geometric
alternative rather than the rank-integral proof.

## Poset applications

`PosetWords` and `PosetUniversal` prove the universal partial order on
ternary words and its explicit order embedding of any bijectively
enumerated partial order. `PosetSafety` gives the reusable ordered-safe
monotone binary prescription system, and `PosetBinary` transports it
to an actual forest when supplied the binary level/edge model.
`RegularWordTree` equips finite-alphabet words with Mathlib's rooted-tree
structure and the Milliken ambient-tree API. `PosetBinaryModel` realizes
the regular binary forest and its ordered-safe system without a supplied
binary model. `PosetBinaryScheme` and `PosetSchemeEmbedding` construct
the order embedding associated with every full extension scheme
(including unequal-length words); `PosetWordEmbedding` factors out the
global comparison criterion.
`PosetSchemeProjection` identifies the recursive binary word map exactly
with the selected strong subtree (also for finite initial parts), proves
independence from off-carrier completions, and equates word-range
containment with strong-product containment. `PosetFiniteEmbedding`
gives the order embeddings for arbitrary boring strong products and
intrinsic finite boring products. `SchemeCompression` is a reusable
compression operation on full extension schemes, respecting the original
ranges and retaining prescribed routes. `PosetEnvelopeSchedule`,
`PosetEnvelopeTrace` and `PosetEnvelopeCover` realize the bounded column
marks by compressing the actual containing scheme, including the
common height `1+k+4^k`. `PosetWords.bigRamsey_universal` proves finite
big Ramsey degrees of every countably infinite universal partial order,
with no geometric envelope hypothesis. PosetInducedSafety gives an exact per-level equivalence of the source
and induced binary partial prescriptions, reflects boringness, and
commutes with actual child maps. The comparison criterion in
`PosetEndpointCriterion` reduces joint boringness to endpoint comparisons.
`PosetBinaryRealization` realizes comparison-preserving binary tree
embeddings by actual full boring schemes. `PosetBinaryComposition`
proves the exact selected-carrier and ternary word-map composition
identities; `PosetBinaryFactor` proves the converse range factorization
at every finite height and at infinite height. The factor word map is
unique even when the off-carrier full completions are not.
`GapPathSampling` and `CompressedMapTransport` prove the exact equivalence
of full boring maps on arbitrary retained levels and their original
endpoints, including transport back to a compressed basic choice.
`PosetCodingPadding` implements the maps reaching the chosen coding node
and padding after its split, and verifies the exact compressed basic
choice obtained by composing them with a completed boring split.
`PosetCodingLift`, `PosetCodingPrefix`, `PosetCodingSelection`, and
`PosetCodingCoherence` prove the recursive unique coding lift and its
finite-prefix independence. `SchemeIntervalAssembly` is reusable interval
composition with arbitrary first retained index;
`PosetCodingIntervals` and `PosetCodingFactor` prove exact full-map
regrouping and relative lift factorization. `PosetCodingRamsey` proves
`DenseCoding.finiteCodingTreeRamsey` for actual finite coding-preserving
word embeddings colored as maps, and `DenseCoding.codingNodes_universal`
for every countably infinite partial order. No assumed coding-lift,
coverage or factorization hypothesis remains.


## Default uniqueness and the density counterexample

`DefaultStrongUniqueness` uses full-scheme agreement on selected
boundaries to prove uniqueness of the default strong product and
of every finite prefix, with the exact ambient root-path criterion.
`OneRightCounterexample.right_density_counterexample` proves the
introductory example on an actual one-coordinate binary forest:
all nodes are boring, the red event has exactly one half of the
uniform-successor walk mass at every positive level, and the second
frontier of a height-two boring strong subtree cannot be entirely red.
The positive-gap argument uses the final induced basic map, while the
zero-gap argument uses the actual left child.
