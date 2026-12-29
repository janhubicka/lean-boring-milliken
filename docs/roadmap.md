# Roadmap and reuse boundaries

## Geometry and dependencies

Pinned Mathlib `5bd58ac291422a21f412ae354c91e7d172255a2c` contains
`Mathlib.Order.SuccPred.Tree.RootedTree` (the type itself is `RootedTree`),
`SubRootedTree`, `PredOrder`, `IsPredArchimedean`, `Set` and finite sums.
`Mathlib.SetTheory.Descriptive.Tree` provides descriptive-set-theoretic
prefix-tree machinery, not the pruned locally finitely branching strong
subtree geometry needed here. `Mathlib.Data.Tree` is not a replacement for
that geometry. A source scan at the pinned revision found neither Milliken
nor Halpern–Läuchli theorem declarations, and no dedicated model-theoretic
tree module. This is a source-search result, not a proof of absence under
all possible encodings.

Use `Milliken.AmbientTree` (wrapping `RootedTree`), `AmbientTree.levelSet`,
`AmbientTree.levelSet_finite`, `GeneralTree.StrongSubtree`, `GeneralTree.FiniteApprox`,
`IntrinsicFiniteApprox`, and the ancestor and boundary APIs. For products,
`Milliken.GeneralTree.StrongVectorSubtree` already packages synchronized
strong coordinate subtrees and positive dimension, while `FiniteVectorApprox`
uses realized finite vectors. Reuse these types instead of defining a second
product geometry. Its vector finite-colouring property is a stated target,
not a proved vector Milliken theorem. Do not fork these definitions.
Ordinary unconstrained endpoints include
`Milliken.GeneralTree.generalProductHL_unconditional`,
`generalMilliken_unconditional`, and `milliken1979_general_unconditional`.
The latter colours realized finite approximations (its intrinsic finite
completion equivalence is still an explicitly documented upstream boundary).
These theorems do not establish the ordered-safe versions merely by
restricting to admissible maps.

`RamseySpace.ApproximationSystem`, `Finitization`, `AbstractRamseySpace`,
`abstractEllentuck_textbook`, and `finiteApproximationColouring` are the
right shared APIs. The new `RamseySpace.ApproximationProjection` API checks
open and continuous images and the Ramsey transfer under the exact
neighborhood image and lift hypotheses. `ProjectionCore.lean` re-exports
the upstream generic theorem under the original local names. The crucial
geometric image and lifting hypotheses for boring schemes remain to be proved.
The project uses the newer RamseySpace revision at the root; the complete
Milliken library has not yet been rebuilt against this revision.
`Milliken.AmbientTree` currently imports the entire Mathlib umbrella, so
local checks of modules using it take substantially longer than focused
imports. A future upstream import cleanup should check downstream modules
for dependencies that are currently supplied implicitly.

## Proof obligations, in order

1. `ForestEnumeration.lean` constructs the coherent level enumerations from
   the original local child orders. `ForestRootOrder.lean` allows a root
   permutation independent of the coordinate order. The parent/child equivalence uses the
   actual `AmbientTree` predecessor; `LevelEnumeration.lean` sorts the finite
   dependent sum of children lexicographically, preserving both parent order
   and the given order within each child block. There is no global bound on
   degrees. The order used for enumeration does not choose the distinguished
   safe child; that choice belongs to the separately supplied boring system.
   `SublevelConditioning.lean` derives ordered safety on an
   arbitrary order-preserving selection of level nodes after fixing an
   admissible prescription on the other nodes, with each safe choice seeing
   only its fixed and free prefixes. The remaining work is to identify these
   one-level systems with the induced systems on actual cone families and
   prove the laws for thinned levels and boring strong product subtrees.
   An arbitrary replacement of the given child order is invalid because
   ordered safety depends on that order.
2. `ForestEndpoints` constructs paths for arbitrary endpoint-defined ambient
   extension maps between any two levels, proves that their induced basic maps
   and boringness are independent of the chosen path family, and verifies
   restriction, safe addition and full boring completion. The new path sees
   only original earlier paths, and before the original domain it follows the
   default path. `GapTransport` proves the induced ordered-safety law when the
   entire strong-subtree boundary gap is already given as a boring path family:
   its completion preserves all boundary paths, and the remaining levels are
   restrictions of that fixed full continuation. `ForestComposition` now
   proves that identity maps are boring and ordinary partial composition
   preserves boringness, including exact domains and endpoints. At each level
   before the joint the glued step restricts the first map; after the joint it
   restricts the second. `StrongBoundary` now enumerates the selected nodes of
   synchronized actual Milliken strong subtrees in ambient order and constructs
   the endpoint map from all their immediate children to their next selected
   level. `StrongSuccessors` now proves that these are exactly the selected
   descendants, constructs an order isomorphism with the ambient children,
   and transports ordered safety to the actual selected successors. Assuming
   the boundary map is boring, the induced predicate is equivalent to the
   boringness of a corresponding long path map with the prescribed actual
   endpoints. `SafeForest` proves that the induced safe successor for any
   pulled-back prescription is the boundary image of the ambient safe
   successor; `DefaultForest` gives the default case and shows that
   retained-level defaults follow the ambient default paths. Package the
   one-gap result as the manuscript's infinite induced system, including its
   initial root map, and convert cone families before proving refinement and
   dense transfer.
   `LongGapSafety` and `ForestThinning` now construct ordered safety when all
   ambient nodes at a sequence of retained levels are kept. Safe paths use
   only earlier prescriptions, all descendants on the next level are
   available, and the compressed predicate is exactly the original long-map
   predicate for each retained gap. `CompressedForest` packages those levels
   as actual ambient trees and identifies their children, order and boring
   basic maps with the existing thinned level evolution.
   `RootTuples` defines jointly boring tuples, their prefix relation, and
   homogeneity over a boring base. It proves that a boring partial path map
   preserves and reflects tuple boringness on its domain. `ForestTuples`
   identifies actual level products with the root-indexed representation and
   identifies its boringness with the corresponding actual endpoint map. It
   also applies the partial-path theorem to actual forest endpoint maps.
   `ProductAssembly` joins those statements across the zero-shifted and
   unshifted indices, representing images by their actual root-indexed paths.
   `RelabelEvolution` proves preservation and reflection of boring long maps,
   tuples, tuple images and homogeneous witnesses under arbitrary dependent
   child equivalences with fixed node indices. `RelabelHasHomogeneous` also
   transports existence of a homogeneous witness, preserving the base,
   source level and colour; when the target edges are injective, the decoder
   on the relabelled evolution may be chosen independently.
   `HomogeneousRestriction` proves
   full default-path restriction and the common-color consequence, and
   `ForestHomogeneousRestriction` checks the same for actual full endpoint maps.
   `ProductColourTransport` identifies actual boring products and their
   colorings with boring root tuples, matches componentwise product extension
   to root-tuple extension, and proves the homogeneity correspondence.
   `ProductHomogeneousRestriction` checks the endpoint formula, restriction,
   and cofinal fixed-color consequence on those actual products.
   `ProductFailureSchedule` derives the positive failure bounds from failure
   of the dense conclusion and constructs a strictly increasing schedule on
   which no homogeneous endpoint map exists above an earlier scheduled base.
   The next selected level is exactly the maximum of all earlier failure
   bounds, as in the manuscript. Its distinguished paths are called default
   paths in both the current manuscript and the Lean interfaces.
   `CompressedForest` applies the upstream `CompressedSourceAmbient` and
   `CompressedSourceRank` constructions to `identityStrongSubtree (T i)` in
   each coordinate. `CompressedForestTuples` identifies the root tuples and
   their extension relation with `thinEvolution`, and
   `CompressedForestHomogeneous` transports homogeneous witnesses both ways.
   These statements have been replayed locally against pinned source modules
   using reduced-import Mathlib facades; the standard full build is still due.
   `ThinPaths` now samples and lifts finite boring path families in both
   directions. `CompressedForestBoring` identifies the original and
   compressed boring root tuples at retained levels, matches compressed
   tuple extension with original ancestry, and transports boring-product
   colourings. `CompressedProductNodes` proves that this product equivalence
   agrees with the actual ambient-node equivalence coordinate by coordinate.
   `ThinTailLift` and `CompressedTailLift` lift boring path
   families from any retained level. `CompressedOriginalHomogeneous`
   transfers full homogeneous witnesses and proves the failure-schedule
   contradiction, first conditional on a homogeneous witness in each
   compressed forest, then deriving that hypothesis from the universal
   ordered-forest `SD_d` statement. The resulting `SD_d → DS_d` theorem
   still needs manuscript-fidelity review and a full standard-build replay.
   `GeneralTree.BoundaryCones` provides the
   synchronized strong cone families. These are promising bridges, but their
   dependent modules and the required order/boringness transport have not been
   locally replayed here; earlier comments in `CompressedSourceFrame` predate
   the later bundling modules.
3. Formalize `SD₁`, `SD_d → DS_d → SS_d`, stabilization and branch
   diagonalization, and the dimension induction. `SD₁` and both implications
   through `SS_d` are now proved in the ordered-forest product interface;
   the dimension induction remains open. Reuse prior fusion and
   heterogeneous HL geometry where the statements match, not its Ramsey
   conclusion as a black box. `HLDiagonal` supplies the finite-bound schedule
   and cofinal finite-color selection. `RequirementFusion` supplies protected
   fusion from fusion completeness and a separate local-refinement hypothesis;
   upstream closedness plus finitization gives fusion completeness without A.4.
   Proving that the actual tree requirements satisfy the local hypothesis is open.
   This is the main new combinatorial obligation.
   For `SD₁`, `StableColours` proves the finite-color minimality argument
   over an arbitrary preorder: above any point there is one whose reachable
   color set remains constant over all extensions. `BoringNodeColours`
   instantiates it on actual boring nodes of a one-coordinate ambient forest,
   using the actual root-to-endpoint predicate and its boring root.
   `FinitePriority` checks the ordered finite processing, and
   `OneDimensionalBase` combines it with finite-color minimality: one-step
   default-colour stability implies the one-dimensional somewhere-dense
   conclusion. `ForestBase` gives this for actual boring products and full
   endpoint maps. `NestedLevelFusion` constructs an increasing level sequence
   and nested infinite reservoirs stabilizing the required default-path
   colour vectors, including the roots and all immediate successors at each
   stage. `SelectedStrongTree` packages chosen continuations into a genuine
   strong subtree. `DefaultStrongTree` and `DefaultStrongBoring` construct
   the one-coordinate default strong subtree and prove its root-path and
   boundary maps boring. `DefaultNodeBoring` shows default paths preserve
   ambient boring nodes. `DefaultStrongColours` proves the selected root is
   boring, the default continuation stays in the subtree, and finite
   colorings of ambient boring nodes stabilize along these continuations.
   `StrongEvolution` packages all selected levels into an induced ordered
   evolution, and `DefaultStrongEvolution` identifies its default steps
   with original default paths and proves they can be made color-stable.
   `StrongEvolutionParents` constructs its unique parent decoder and
   `StrongEvolutionRoots` proves it has one root per coordinate.
   `DefaultStrongBase` applies the finite construction to obtain a
   homogeneous witness inside a selected default evolution.
   `NodeBoringPaths` and `DefaultStrongChild` show that selected boring root
   tuples are ambient boring nodes, so this witness uses the original
   coloring. `DefaultStrongReflect` proves the converse: on selected levels,
   one-coordinate default-tree boring root tuples are exactly the ambient
   boring nodes. `StrongLiftPaths` lifts any finite boring selected path
   family to the ambient forest on the selected source domain, preserving
   every active endpoint. `StrongFullLift` composes with the preceding
   boundary map and completes the result on the ambient source level for
   arbitrary synchronized products with boring boundaries.
   `DefaultStrongTransfer` proves ambient homogeneity in one
   coordinate and derives the unconditional somewhere-dense statement for
   arbitrary one-coordinate forests and actual product colourings. The
   previously established SD-to-DS reduction then yields DS in dimension
   one. `StrongTupleComparison` identifies selected and ambient boring
   tuples in arbitrary finite dimension. `StrongBoundaryTuple` proves the
   boundary successor tuple is jointly boring, and
   `StrongHomogeneousTransfer` transfers the witness for a boring strong
   product and original product colouring. The root condition is identified
   with the actual root extension map. `SelectedForestPaths` constructs a
   strong product from full path families, and `DefaultStrongProduct` shows
   the default construction is boring in any finite dimension.
   `DenseImpliesStrong` constructs a monochromatic boring strong product from
   dense homogeneous witnesses, including the actual product colouring.
   `BranchConditionedEvolution` and `BranchConditionedPaths` give the
   induced evolution and preserve a boring branch, selected free paths, and
   left defaults through ambient completion. `RootBranchConditioning`
   constructs it from a parent decoder; for an actual ordered forest and a
   branch at the first root, the free nodes are exactly the other components.
   A default boring branch exists, while the induction may need a different
   branch chosen by the coloring argument. `ForestWithout` constructs the
   actual reduced forest and identifies its ordered evolution with the
   branch-conditioned system. `BranchRootTuple` and `BranchReflect` adjoin
   and reflect the branch, proving equivalence of joint boringness.
   `BranchConditionedDense` applies the lower-dimensional dense theorem to
   the original coloring pulled back along that branch. `BranchTupleMaps`
   transfers its homogeneous witnesses to actual ambient branch slices.
   `BranchTaskDiagonal`, `BranchSliceClaim`, and `BranchSliceForest` construct
   the avoiding branch and derive the manuscript's branch claim in the
   actual ordered-forest product interface, conditional on DS in the lower
   dimension. `BranchSliceAbstract` factors the diagonalization through dense
   statements on fixed-branch conditioned evolutions. `PrioritySlices` proves
   the finite step from the branch claim and default colour stability, and
   `DimensionInduction` transfers it from a selected boring strong product to
   the original forest. `SelectedForestLevels`, `SelectedForestSafety`, and
   `SelectedForestInduction` represent selected strong subtrees as an actual
   ordered forest, preserve their ordered safety and default paths under child
   relabelling, and apply lower-dimensional density there. Thus the remaining
   induction input is the construction of the stabilizing strong product from
   the lower-dimensional strong theorem. Review manuscript correspondence and
   complete that refinement and fusion.
   `DefaultBeforeFree` completes jointly boring free paths while preserving
   defaults for every compatible base, and `DefaultBranchConditioning` proves
   the same compatibility for finite path families. `FreeConeSelection`
   constructs one shared ordered cone evolution for any finite root set;
   `ConeForestGeometry` supplies actual product cones, and
   `FreeConeForest` and `PartialConeGeometry` identify the common free
   evolution with the actual cone forest outside one component, including
   boring tuples and their original ambient endpoints. `PartialConePrefix`
   applies the lower-dimensional strong theorem to the original product
   coloring using a separate boring prefix per default branch. For prefixes
   sharing the free base nodes, it proves that the free endpoints are the
   actual selected cone nodes and that a lexicographically first component
   supplies the required left order. `FreeConeProductCompletion` now extracts
   the actual chosen product's root and boundary paths, completes them to a
   boring ambient strong product, and preserves initial approximations when
   the level sequence fixes them. Sources to the left follow the original
   defaults. `FreeConeInclusion` proves the boundary condition inductively,
   then proves the converse: on the free cones the completed product is
   exactly the chosen product, and the boundary endpoint maps agree.
   `AllLevelCompletion` constructs that exact completion on the actual
   forest of all cones above any ambient level. It retains the original
   ordered-safety system, the chosen product and defaults to the left.
   `AllLevelGraftExact` grafts the completed product onto the protected
   finite prefix and identifies the entire tail; `BoringConeRefinement`
   proves exact agreement with the originally chosen cones and constructs
   the boring bijective root extension. `BoringConeRefinementTuples` proves
   tuple boringness agrees in the refined product; `PartialConeVectorRefinement`
   combines the homogeneous vector and the graft. `PartialConeFullDefaults`
   identifies all first-component default paths in the refinement, including
   the protected prefix and crossing. `PartialConeStableVector` transfers
   prior stability into the refined product at and below the protected level,
   while retaining the homogeneous vector in the same graft.
   `FreeConeRestriction` restricts jointly boring ambient paths to any free
   cone selection; `PartialConeCoverage` proves reverse coverage in actual
   selected cone products. `PartialConeNewStability` proves that the newly
   processed tuples become stable in that same protected graft.
   `PartialConeTupleEquiv` and `SelectedForestStableAt` establish exact
   finite tuple transport and individual stability in the actual next-state
   forest. `FiniteStabilization` proves termination of each finite chain
   and `StabilizationSchedule` constructs successively stable prefixes.
   Compose the actual strong-product refinements and construct their fusion
   limit; general arbitrary-root-set realization remains separate.
4. Define full schemes and subscheme composition, check the projection
   and lifting theorem including finite/infinite realizability, and the
   exact depth/tail equations. Prove A.1–A.4 plus closedness with the
   existing RamseySpace API. Then apply abstract Ellentuck and the
   projection transfer; the finite Ramsey consequences follow from the
   existing generic finite-approximation colouring lemma.
5. Density is deferred while the manuscript's density argument develops.
   Later, formalize the weighted random-walk distributions and
   mixed grids, Jensen/AM–GM and coverage fractions. Connect their
   per-level potential difference to the checked telescoping lemma,
   count pairs along branches, and connect the finite average directly
   to `infinite_extensions_of_finite_average`. Verify the recursive
   quantitative bound, independent-system lifting, and density A.4.

Treat every new marker as partial until theorem fidelity, actual kernel
checking and the transitive axiom whitelist have been established. The
first manuscript part must receive only author TODOs and validation marks.

### Geometric composition checkpoint

`StrongProductComposition` lifts a strong tree of the identity-compressed
selected strong tree into the original ambient tree, with exact carrier,
source levels and ancestry. It proves the original-cone/selected-child
correspondence directly from strongness. `FiniteStabilizationGeometry`
realizes an entire finite chain as synchronized actual strong trees and
identifies the final-state nodes, rank, ancestry, and protected initial
carrier. `RefinementTupleGeometry` checks the projected tuple nodes and
boringness of the roots of a two-step composite. Next prove joint boringness
of the composed boundary maps (using the full-lift theorem), compare their
induced safety and default paths with iterative relabelling, and construct
the actual nested fusion. None of these remaining claims follows from
carrier inclusion alone.

The finite-level algebra for composition is now complete in
`SublevelComposition` and `SublevelTransport`: exact composed lift of
prescriptions, equality of ordered-safety structures under two selections,
commutation with dependent child relabelling and equality of a pair of
selection/relabelling operations with the composite. These statements
include the specified safe choice on every prescription, not just
boringness or the default. Proving that the actual geometric composite
child equivalences agree with these algebraic composites and that each
composed boundary is jointly boring remains open.

**Update:** joint boringness of the composed boundary maps is now
proved in `StrongCompositionBoundaryGeometry.composeStrong_boundary_boring`
(the declaration is in namespace `BoringMilliken.OrderedForest`).
`StabilizationState.Refinement.compose` packages the actual boring
composite, using the previously checked root theorem and the new
boundary theorem. The remaining composition obligations are the
geometric child/safety equivalences and default paths, and compatibility
of the induced tuple/colour maps. Use these to compose actual finite
chains of refinements and then freeze their levels in the infinite
fusion; the abstract finite stabilization schedule alone does not
establish this last step.

**Update:** actual composite and iterated selected systems now agree
on their ordered indices, prescribed safe choices, child targets, and
each default path. `RefinementColourComposition` proves that the
canonical root correspondence preserves original tuple and colour
projection whenever the corresponding tuples are both boring.
Next establish the unconditional boring-tuple equivalence, then
identify the frozen levels and all their boring tuples in the single
actual infinite nested fusion. Do not infer this from merely
having an abstract sequence of finite stabilization states.

**Update:** the full canonical boring-tuple equivalence and exact
individual stability equivalence are proved in
`RefinementTupleComposition` and `RefinementStabilityComposition`.
`ActualStabilization` collapses finite stabilization into one actual
refinement; `ActualStabilizationSchedule` constructs a nested sequence
of actual strong products in the same original forest.
`ActualFusionGeometry` and `FrozenStrongFusion` construct the single
geometric fusion, prove its exact frozen source levels and inclusion
in every stage. `ActualFusionBoring` establishes joint boringness of
the fusion root tuple. Next verify joint boringness of the boundary
maps using the corresponding two frozen levels; transfer the inherited
safety, all boring tuples and stability to the limit. The earlier
obligation of constructing the geometric fusion itself is closed.

**Update: boring Halpern–Läuchli is proved.** The joint boundary maps
of the geometric fusion are boring by locality on two adjacent frozen
levels. The common-prefix identification of boring tuples and actual
default paths transfers stability to the fusion. The dimension induction
now quantifies uniformly over all finite colour types, permitting the
vector colourings used in stabilization. `BoringHalpernLauchli` proves
`productSomewhereDense_positive`, `productDense_positive` and
`productStrong_positive` in the concrete ordered-forest product
interface without a separate stabilization assumption.

Next audit the correspondence of the manuscript's hypotheses with
this interface, and formalize the full extension schemes, their
subscheme order, the concrete A.1–A.4 and closedness proofs (using
the proved HL input for A.4), and the cone and neighbourhood
projection identifications. Reuse the checked abstract Ellentuck and
projection results upstream for the concrete Milliken conclusion.
The full standard Lake replay remains outstanding. Density is deferred.

**Update:** finite and infinite full extension scheme types, the
absolute projection and its exact surjectivity (via safe completion)
are checked. The height-one full map/product-tuple bijection is
available independently of infinite schemes. The new range-ancestor
comparison asks that every endpoint of each subscheme block descend
from an endpoint of each crossed containing block, and that target
levels be selected from the containing scheme. This is a partial
order. It avoids keeping arbitrary choices of intermediate maps in
the order witnesses. The actual finite prefixes satisfy the A.1
interface and the sequential closedness criterion; for the range
comparison the complete A.2 interface is constructed.

Next prove the equivalence of the range-ancestor condition to the
manuscript's omitted-level composition (using uniqueness of paths
and safe completion of the partial intermediate basic maps).
Establish relative projection-surjectivity and finite extension
inside a containing scheme, the exact depth/shift/splice identities,
and A.3/A.4. The abstract Ellentuck theorem can then be applied to
the concrete space, and the neighbourhood projection transferred to
boring strong products. The density section remains deferred.

**Update (depth and amalgamation):** the absolute cut of a finite prefix is
zero for the empty prefix and its last target plus one otherwise.
Depth is exactly the index of this cut in the ambient scheme.
Appending the unchanged tail realizes finite subschemes inside that
scheme. Both A.3 clauses now compile for the range-ancestor order,
including actual neighbourhood equality in A.3(2); the upstream
metric-closedness and fusion-completeness interfaces are proved.
The range condition for a crossed block is equivalent to its map
equation along each endpoint's ancestor route. What remains of the
composition equivalence is the simultaneous basic maps at skipped
boundaries and the global composition statement. Next use the
relative projection onto a tail forest and boring HL to prove A.4.

**Update (composition order):** both the finite and infinite
omitted-map composition equivalences are proved, with arbitrary basic
maps on the preceding ranges in one direction and simultaneous safe
boring choices in the other. The A.1--A.3 and closedness results now
apply to the manuscript order. There is also a shared basic-choice
lemma for partially prescribed endpoints and actual full-map
composition with the exact image equation. Next alternate ambient
blocks with these choices to produce relative full map completion,
then lift strong products relatively, including in rebased tails.
Use the checked boring HL theorem to close A.4. Density remains deferred.

**Update (relative surjectivity):** actual relative full-map
completion is proved over every ambient interval, and compatible
partial endpoint maps can be completed while respecting all crossed
ambient ranges. Projected nodes lie in their corresponding block
ranges. Consequently every contained infinite boring strong product
lifts to a full boring subscheme of its given containing scheme
in positive dimension. The absolute projection proof is factored
through the same general agreement criterion without changing its
public interface. Next prove monotonicity of the projection, the
finite-height variant and the reindexing into the tail forest;
use relative lifting and the boring HL theorem to obtain A.4,
then apply abstract Ellentuck and the projection transfer.


**Update (projection order and finite relative lifting):** the two
relative projection directions are established for infinite schemes
and for realized finite boring strong-product prefixes. The
ancestor-range characterization makes the map monotone and
makes finite projection independent of the chosen continuation.
Check the intrinsic finite strong-product representation bridge,
rebase the actual tail forest and induced boring system, and
identify one-level extensions with root products. Then use
boring HL for A.4 and the upstream Ellentuck/projection theorems.

**Update (concrete A.4):** the induced cone forest preserves full boring
maps in both directions and their range comparisons. The actual tail
of any full boring scheme can be rebased, compared with other tails,
and grafted to a fixed finite prefix. The exact one-step equivalence
and intrinsic relative root-product lift are checked. Relative boring
Halpern–Läuchli now holds within a specified boring strong product.
`schemePigeonhole` proves A.4 at every finite depth, including the
empty prefix, and `schemeAbstractRamseySpace` constructs the upstream
A.1–A.4 interface in positive dimension. Together with the already
checked metric closedness, this establishes the concrete hypotheses
of abstract Ellentuck. Remaining non-density tasks: compile the
abstract Ellentuck application against the full upstream theorem,
derive concrete scheme Milliken and verify the manuscript's direct
fusion proof, establish the intrinsic finite strong-product bridge
beyond height one, and complete the strong-product neighbourhood
lift and final transfer. Density remains deferred.

**Update (neighbourhood projection and finite-colour conclusions):**
the exact nonempty-prefix lift is proved by replacing the prefix of a
relative lift. Equal projected prefixes and the same subsequent full
maps imply equal projections, by the ancestor-range criterion. The
boring vector approximation system reuses the upstream Milliken
vector types; its projection commutes with approximations, sends
every nonempty scheme basic neighbourhood onto the corresponding
strong-product one, and lifts every nonempty target neighbourhood.
A finite prefix of an ordinary strong vector with boring root and
finite boundaries admits a boring infinite continuation. The two
finite-colour Milliken conclusions are checked via the abstract
combinatorial Baire theorem (rather than a replay of the manuscript's
direct fusion proof). The intrinsic ordinary finite strong-product
representation, the general finite-height tail equivalence, the
independent direct fusion proof, and the final topological imports
and applications remain. Density is unchanged.


**Update (intrinsic finite products and direct Milliken):**
IntrinsicFiniteStrong realizes the finite frontiers exactly in an ordinary
infinite vector, then completes boring boundaries, including relative to
a containing scheme. FiniteSchemeTail proves the general finite graft
equivalence. DirectSchemeMilliken proves finite-colour Milliken directly
by induction on height using A.4, finite depth requirements and protected
fusion; it is independent of the topology application. The remaining
non-density assembly obligation is the abstract Ellentuck application
and its strong-product transfer, plus the final manuscript correspondence
audit. Density remains deferred.


**Update (concrete Ellentuck applications):** the local pinned-source
topology closure has now been compiled. ConcreteEllentuck instantiates
the abstract theorem for full schemes and transfers the literal
basic-neighbourhood conclusion to boring strong products. Both full
Ellentuck characterizations are proved. The remaining non-density
work is the final manuscript correspondence audit, checking the precise
interface assumptions and the standard complete Lake build, rather than
a missing main combinatorial or topological theorem. Density remains
deferred.

**Update (density started):** the weighted path pair count, finite
power Jensen, mixed-grid drift from explicit prescription hypotheses,
its telescoping sum, finite dense-extension average, quantitative
threshold extraction, and correlation counting are locally checked.
Next build the actual finite tree random-walk measures and couple the
terminal path/grid distributions to these lemmas. Then formalize the
surjection estimate, the cone induction (finite and infinite),
and the independent boring and one-level density transfers.

**Update (concrete density distributions):** the positive normalized
random walks on the actual finite tree levels, independent product
weights, order-theoretic ancestor and conditional cone weights are now
checked. The pair-moment estimate and potential conservation are derived,
and the finite root average needs only grid loss. Uniform conditional
surjective-prescription readouts and factorial-fraction monotonicity are
also checked. The next priority is the finite independent-list/grid event,
the mixed-grid AM–GM and lower surjection count, before the cone induction
and boring transfers.

**Update (mixed-grid comparison):** the product surjective fraction bound
uses Mathlib's bijection cardinality; the pointwise finite AM–GM estimate,
product probability identities including independent resampling, actual
row conditioning and the all-row mixed-grid inequality are checked.
Remaining grid steps: conditional cone law decomposition, Jensen lower
bound, surjective projection event and assembly. Then finish cone
induction and independent boring transfers.


**Update (Jensen, restriction and cone laws):** the independent readout
and injective restriction laws, full grid Jensen lower bound for unequal
row lengths, and the surjective restriction to one sample per successor
are checked. The normalized finite conditional walk law decomposes over
its immediate children; the actual synchronized cone probability is
the independent product law. The forest grid potential has the desired
Jensen lower bound and terminal indicator. Remaining: instantiate the
prescription average and drift inequalities, telescope on actual cones,
then finish the cone induction and boring density transfers.


**Update (generic mixed-grid drift):** the two-layer mixture identity,
uniform joint laws, both prescription readout averages, and the
generic drift inequality for actual independent finite mixtures
are kernel-checked. The uniform mixture has normalized nonnegative
weights and its grid Jensen lower bound is checked. The remaining
specialization to the integer branching bounds has hit an elaboration
timeout, so no complete forest drift or amplification theorem is
claimed yet. Continue by making the matching Fintype instances and
the prescription fraction and Jensen hypotheses explicit, then
identify the forest child averages and telescope before the density
cone induction and boring transfers.

## Poset applications

The universal all-amalgamation order and embedding, the monotone binary
ordered-safety construction, local comparison preservation, finite
column marks, abstract finite-envelope colour transfer, and dense
coding block cover are now checked. The actual regular two-tree model
satisfying `BinaryForestModel` is constructed, and each concrete full
scheme induces an order embedding including unequal-length words.
The actual projection and finite-prefix maps are now identified,
including independence of full completions and exact range containment.
The infinite and intrinsic finite poset order embeddings are proved.
The marked envelopes are realized by the checked general scheme
compression operation at height `1+k+4^k`. The finite big Ramsey
degree theorem for countably infinite universal partial orders follows
without any geometric cover hypothesis. Next prove the stronger
induced-system correspondence. The coding-tree Ramsey theorem
and its concluding universality claim are now proved: exact full-map
transport, common suffix and padding maps, unique recursive lift,
finite-prefix coherence, and the exact relative factorization are all
checked. The concrete density drift and cone induction remain open.


**Update (concrete density amplification and root selection).** Both
local mixed-grid inequalities and the full telescoping lemma now compile
on ambient forest levels, as do the finite and infinite dense-extensions
conclusions. Positive probability gives a supported extension grid and
the finite count of large extension probabilities is checked at the
manuscript's budget. Next: split-cone measure transport and gluing,
branching budget arithmetic, finite/infinite induction, correlation and
last-level corollaries, and independent boring transfers. The density
Ramsey theorem itself remains open in the formalization.


**Update (split cone gluing and qualitative finite density HL).**
The split forest inherits its branching bounds and its density is
exactly the extension probability. Both the one-tree and synchronized
gluing constructions are verified, with goodness transfer at the root
and all successor levels. A uniform finite threshold now exists at each
finite height for bounded nonconstant branching; its proof uses
`forest_many_dense_extensions`, cardinality-preserving level shift,
and induction on the good-prefix height. Next isolate the explicit
exponent recursion and branching-budget arithmetic to upgrade this
existence result to the stated numerical bound; independently construct
the coherent infinite sequence of selected frontiers. Then close the
corollaries and independent boring transfers.


**Update (explicit quantitative finite density HL).**
The arithmetic and full finite induction are complete, including the
sharp unary case and the manuscript's heterogeneous branching
exponent and ceiling. The arbitrary finite-height conclusion on an
infinite level set is also checked. Continue with the coherent infinite
iteration, then correlation, last-level density and independent boring
transfers.


**Update (infinite density HL and strong correlation).**
The coherent infinite iteration is complete through the reusable
frontier-limit construction, dependent split states and backwards
gluing. Both finite and infinite strong correlation are fully proved
by conditioning on the fixed coordinate block, with one supported
choice and simultaneous retained readout densities. Next finish
the last-level density corollary, then the independent boring and
fat-density transfers.

**Update (density on the last level).**
The independent pullback law and exact terminal-frontier continuation
give the full last-level corollary at the same quantitative bound.
Remaining: independent boring density and the fat-density transfers.

**Update (independent boring density and one-level transfer).**
The independent theorem is complete on the original ordered forest,
including the exact quantitative bound and last-level variant. The
pruned kernel retains levels and good tuples exactly, and completion
does not create new good selected nodes. Independence is inherited by
the actual selected and all-level cone safety systems. Relative strong
composition and prefix-preserving scheme lifting are checked; the
infinite-height scheme case is complete. Remaining: assemble the finite
scheme and protected strong-subtree cases of the one-level theorem.


**Update (finite schemes and protected arbitrary-cone density).**
The finite scheme theorem now holds at the stated bound, including the
finite restriction of the extension neighborhood. Actual arbitrary-root
cones, inherited independence, exact selected-carrier completion, and
protected ambient grafting are proved. The finite and infinite protected
density results are checked in that representation; composition
preserves the original boring product, prefix and dense carrier readout.
Remaining: the exact intrinsic one-step approximation crosswalk in the
strong case, the arbitrary-root root-extension tuple comparison, and
the stronger poset induced-system identification.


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


## Default uniqueness and the final example

Both remaining explicitly partial manuscript marks have now been
resolved. The local theorem `defaultStrongProduct_unique` identifies
the entire strong product from its default root and boundaries;
`defaultStrongProduct_initialPart_unique` needs only the maps before
the finite cut. `right_density_counterexample` is the concrete
one-dimensional coupled-system density obstruction, including the
measure computation and finite-height conclusion. Further work is
manuscript fidelity, API and proof simplification, not a missing
main theorem or an outstanding explicitly partial marker.
