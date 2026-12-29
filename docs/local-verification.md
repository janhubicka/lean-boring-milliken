# Local verification checkpoint

Lean 4.35.0-rc3 (470d5ce1400764999581fd26d5d72b00d990b0f4), pinned Mathlib
cache. No GitHub-hosted runner was used. `bash scripts/audit_all_axioms_local.sh`
completed successfully for the exported library at this checkpoint.

The gate checks dependency pins and source hygiene, local module reachability,
the exported library build, 306 exact manuscript-linked source/declaration
references and 383 designated transitive axiom reports. The reports contained
only the permitted standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`). It also ran 13 Python parser tests, the exhaustive two-node
order-sensitivity computation, coupled finite conditioning examples including
an interleaved non-contiguous sublevel and its ordered finite-set enumeration,
a coupled system relabelled through child equivalences, a prefix-dependent long-map and
partial-composition example, a binary endpoint reconstruction, a two-level
coupled long-gap rejection example, a coupled nonboring root tuple whose
partial extension remains nonboring, a three-node monotone-label example with
no universally safe middle successor, a nonminimal default successor, an
independent root permutation, a protected fusion of Boolean sequences, a
coupled system with all edge labels flipped, a finite-color stabilization
example, a two-root binary restriction with a nonconstant parity coloring,
and the approximation-projection identity example in the Ramsey-space library.

The upstream `RamseySpace.abstractEllentuck_textbook` theorem and its
source-facing closedness and published-axiom interfaces are also rebuilt and
directly checked for transitive axioms by `scripts/CheckAbstractEllentuck.lean`.
This verifies the abstract theorem, not the manuscript's boring-scheme
instance of its hypotheses. The report is `docs/local-abstract-axioms.txt`.

The forest adapter imports the original `Milliken.AmbientTree` and preserves
actual ambient child edges. Its coherent level enumerations are now constructed
from the prescribed root and local child orders, preserving both the order of
parent blocks and the order inside each block. A root permutation can be chosen
independently of product-coordinate order. Endpoint-defined extension maps
at any two ambient levels now have choice-independent basic path maps, and
restriction, safe adjoining, full boring completion, identity and ordinary
partial composition are checked. Synchronized Milliken strong subtrees now
provide the boundary endpoints at their next selected level. These endpoints
are the unique selected successors, and their bijection with ambient immediate
children preserves the given order. When the boundary endpoint map is boring,
the transported safety predicate is equivalent to boringness of a corresponding
long path map with the prescribed actual endpoints. Packaging all levels as
the complete manuscript system and proving its refinement laws are still pending.
Retaining every node at selected ambient levels now gives ordered safety with
exact long-map boringness, including prefix-dependent safe paths. The retained
level system has unique parents and can be thinned again. Generic finite-stage
protected fusion and finite-bound diagonalization are checked, but their
tree-specific stabilization and the full `SD → DS` transfer are not.
Root tuples are represented by jointly boring paths from all original roots;
their coordinatewise prefixes and images under boring partial long maps have
the manuscript's expected boringness behavior. The actual forest level
product is in bijection with component-preserving root tuples, and this
predicate agrees with the actual root-to-endpoint map. An actual boring
partial endpoint map preserves and reflects tuple boringness when the tuple
lies in its domain. The product and endpoint-map representations are joined
across the zero shift, with the image represented by its actual root-indexed
paths. Child relabelings at fixed node indices preserve and reflect boring
paths, tuples and homogeneous witnesses; relating that relabeling to the
actual compressed ambient forest remains pending. Parent decoding factors
across consecutive gaps, and default paths jointly extend boring tuples to
boring tuples. Default-path restriction of full homogeneous endpoint maps,
including the exact composite endpoint formula and finite-color cofinal
consequence, is checked both for root-indexed tuples and for actual boring
products, whose componentwise extension and colorings agree under the
correspondence. Product images agree with actual map endpoints in every tree
coordinate. Failure of the dense homogeneous conclusion yields a strictly
increasing schedule on which no homogeneous endpoint map exists above an
earlier scheduled base; transport from compressed trees is still pending.
The finite-color minimality argument is checked for
actual boring nodes of a one-coordinate ambient forest, whose root is boring.
Default successors, the boring full default map, the monotone-label example,
the one-gap safe-successor formula for selected strong subtrees, and the
default formulas for selected strong and retained levels are checked. The full
infinite induced system is still pending.
The newer
`lean-ramsey-space-todorcevic` revision is pinned at the top level and is
newer than the revision in the Milliken repository. Only the imported tree
geometry, Ramsey-space projection and their dependencies were rebuilt for
this checkpoint. A complete local rebuild of `lean-milliken` against this
dependency revision has not been performed. None of the HL or Milliken
theorems with boring extensions is claimed as kernel checked.

Mathlib warns that some imports are designed for the module system. The
current source is accepted by the pinned toolchain.

## Parent-decoder uniqueness

After the full checkpoint above, `ParentDecoderUniqueness.lean` was checked
locally with the same Lean toolchain and the repository's actual `OrderedSafety`,
`Paths`, `LongMaps`, and `EndpointPaths` sources, compiled from scratch. It
proves that a parent-and-child decoder is unique when children at a fixed parent
have distinct targets; the second formulation uses injectivity on the dependent
sum of all child edges, as supplied by the forest interfaces. Both declarations
were separately checked for transitive axioms by
`bash scripts/check_parent_decoder_local.sh`; see
`docs/local-parent-decoder-axioms.txt`.

This additional check does not validate the compressed-tree construction or
the SD-to-DS transfer. The complete audit recorded above predates this new
module and must be rerun for the resulting full project snapshot. The local
Mathlib dependency cache was lost before that rerun could be completed.

## Homogeneous witnesses under relabelling

The import closure of `RelabelEvolution` and `HomogeneousRestriction` was
reconstructed from the pinned source revisions and rebuilt locally with the
pinned Lean compiler. `RelabelHasHomogeneous.lean` proves that existence of a
full homogeneous witness is equivalent in both directions under dependent
child relabellings, preserving the base, source level and colour. If the
original edge targets are injective, the parent decoder on the relabelled
evolution may be independently constructed. The test in
`scripts/CheckHomogeneousRestriction.lean` applies this result to a coupled
two-root binary system with a nonconstant parity colouring and flipped child
labels. The transitive axiom report is `docs/local-relabel-homogeneous-axioms.txt`.

This checks the generic witness transport against the real, pinned library
definitions. It does not construct the compressed forest, prove the complete
SD-to-DS implication, or replace a full local Lake audit of the project.

## Compressed forests and homogeneous witnesses

The actual compressed ambient tree was instantiated in every forest
coordinate using the pinned Milliken compression of the identity strong
subtree. Lean checked the level and product equivalences, ancestry, the
correspondence between compressed children and original next-retained-level
descendants, inherited ordered safety, one-gap endpoint boringness, tuple
extension, and transport of homogeneous witnesses to the existing
`thinEvolution`. All 29 designated declarations passed the transitive axiom
whitelist; see `docs/local-compressed-forest-axioms.txt`.

This replay used the actual pinned project and Mathlib source modules but a
local reduced-import facade for the `Mathlib` and `Mathlib.Tactic` umbrellas.
The facades contain only imports of real pinned Mathlib modules and introduce
no definitions or axioms. A standard full Lake build against the complete
Mathlib umbrella remains to be run. The new equivalence is between the actual
compressed forest and `thinEvolution`; the subsequent checkpoint below compares
their tuples and colourings with the original uncompressed evolution.

## Original and compressed boring tuples

`PathFamilyTail` cuts a partial path family at any level, safely completes its
continuation and retains every selected original path. `ThinPaths` proves that
sampling original boring paths preserves boringness and, conversely, that every
finite boring thinned path family lifts to boring original paths with the same
selected endpoints. Thus original and thinned root tuples have the same boring
predicate at every retained level. `CompressedForestBoring` combines this with
the actual compressed forest: it identifies boring root tuples in both
directions, relates compressed tuple extension to original ancestry, and
provides corresponding boring-product and colour interfaces with the same
root-indexed endpoints. The 23 designated declarations passed the transitive
axiom whitelist; see `docs/local-original-compressed-axioms.txt`. The coupled
binary example also checks a cut at an intermediate level, including the
boringness of the completed continuation and its endpoint.

These checks use the same reduced-import reconstruction described above.

## Full witness lifting and the failure-schedule contradiction

`GenericThinPaths` lifts partial boring families for any parent-decoded
ordered evolution with injective dependent edge targets. The existing
forest-specific lifting theorem now reuses this general result. `ThinTail`
identifies thinning after an arbitrary retained level with the corresponding
shifted gap evolution. `ThinTailLift` and `CompressedTailLift` then lift
partial boring path families from that level into the original forest,
preserving all selected endpoints. The checked coupled binary example lifts
a two-gap path with only one root active.

`CompressedOriginalHomogeneous` lifts full homogeneous witnesses for root
tuples and for actual boring products, retaining the original base and color.
It also combines that lifting with `productFailureSchedule_of_notDense`:
the dense conclusion follows if every retained-level compression has a full
homogeneous product witness from a strictly later source level. The module
defines universal somewhere-dense and dense statements over the actual
ordered-forest interface and proves `productSomewhereDense_implies_dense`:
the universal somewhere-dense hypothesis supplies those compressed witnesses.
This is the Lean interface's formulation of the manuscript's `SD_d → DS_d`;
its precise manuscript correspondence still needs independent review.

`CompressedProductNodes` additionally proves that the boring-product
equivalence agrees coordinate by coordinate with the actual compressed-level
node equivalence. This closes the distinction between preserving root indices
and preserving the corresponding ambient nodes.

All 17 new exported declarations were locally kernel checked against the
reconstructed pinned sources and passed the transitive axiom whitelist; see
`docs/local-compressed-witness-axioms.txt`. The 23 earlier original/compressed
declarations were rechecked after the generic lifting refactor. The 332-entry
manuscript crosswalk was checked using those fresh reports together with the
earlier checkpoint's reports; this is not a new whole-project axiom audit.
The reduced-import facade limitation above still applies, and the standard
full Lake build of this snapshot remains open.

## The finite one-dimensional base-case construction

`FinitePriority` completes a single boring path to a full boring map while
keeping every earlier node on its default path, and iterates this in order.
It needs no independence between nodes. `OneDimensionalBase` forms a
preorder of boring root tuples, uses finite-color minimality to choose the
stable base and color, and proves that stability under one default successor
implies the required homogeneous map. `ForestBase` transports the result to
actual boring products and full endpoint maps in a one-coordinate forest.

The one-step default-color stability is an explicit hypothesis, not a proof
that the manuscript's stabilized strong subtree exists. The infinite fusion
and transfer from that strong subtree to the original forest are still open.
The coupled at-most-one-right binary example checks a nonconstant coloring,
verifies non-independence, and applies the conditional theorem locally.
All 13 new exported declarations were replayed against the pinned source
reconstruction and separately checked for transitive axioms in
`docs/local-one-dimensional-axioms.txt`. The 339-entry manuscript crosswalk
was checked using these new reports alongside the prior checkpoint reports,
not a fresh whole-project audit. The standard complete Lake build is still
pending, as explained above.

## Nested default-path level selection

`NestedLevelFusion` strengthens the earlier single pigeonhole step: it
refines any infinite level reservoir to an infinite fiber, recursively
chooses strictly increasing levels, and keeps each finite-valued vector
constant on all later choices. Applied to the actual default paths of a
level evolution, it simultaneously stabilizes the root vector and the
vectors from all nodes immediately above each selected level. The module
also proves that default paths compose and that equality of two such vectors
preserves each endpoint's colour along the intervening default path.

At this checkpoint the level selection had not yet been packaged into a
strong subtree. The next section records the subsequent construction.
All 12 new declarations were replayed with the same reduced-import
pinned-source reconstruction and checked for transitive axioms in
`docs/local-nested-level-axioms.txt`. The 344-entry manuscript crosswalk
combines these new reports with prior checkpoint reports; this is not a
fresh whole-project audit. The standard complete Lake build of the current
snapshot remains pending.


## A color-stable default strong tree

`SelectedStrongTree` constructs an actual ambient strong subtree from a
chosen root and continuations in each immediate-child cone. For one
coordinate, `DefaultStrongTree` chooses the original default paths. Its
selected root is reached by a full boring path family, and
`DefaultStrongBoring` proves that every boundary extension map is boring.
`DefaultNodeBoring` proves that original default paths preserve ambient
boringness. `DefaultStrongColours` shows that, for any finite coloring of
ambient boring nodes, suitable levels yield such a subtree with boring root
whose default continuation remains in the next selected level, remains
boring, and has the same color. The direct verification also checks an
example with the initial level above the ambient root and nontrivial gaps.

At this checkpoint the subtree's infinite induced evolution and its relation
to the original forest had not yet been constructed. The next section gives
an induced level evolution and identifies its default steps; later sections
record subsequent decoder progress. All 38 new
exported declarations were locally kernel checked using the pinned-source
reconstruction and separately passed the transitive axiom whitelist in
`docs/local-default-strong-axioms.txt`. The manuscript crosswalk combines
these results with earlier checkpoint reports, rather than a new whole-project
audit. The standard complete Lake build of this snapshot remains pending.


## Induced evolution on the selected strong tree

`StrongEvolution` constructs an ordered level evolution simultaneously on
all levels of any synchronized family of strong subtrees. Its labels are
ambient immediate children, its target is the selected descendant in the
child cone, and the level order is inherited from the ambient forest. A
boring prescription agrees with both the ambient first-edge prescription
and its image on the actual selected successors. `DefaultStrongEvolution`
proves that in the default strong tree the boundary map follows the
original default path and the induced default target is the corresponding
actual ambient endpoint. It constructs selected levels for which every
finite coloring of ambient nodes is preserved by these induced default steps.

At this checkpoint the parent decoder had not yet been constructed. The
following section records that subsequent construction. All 16
new exported declarations were locally kernel checked using the pinned-source
reconstruction and separately passed the transitive axiom whitelist in
`docs/local-strong-evolution-axioms.txt`. The manuscript crosswalk combines
these results with earlier checkpoint reports, rather than a new whole-project
audit. The standard complete Lake build of this snapshot remains pending.


## Selected-level decoder and homogeneous witness

`StrongEvolutionParents` proves that every selected node after the first
level is reached from a selected predecessor, constructs a parent-and-child
decoder, and proves it is unique. `StrongEvolutionRoots` identifies the
first selected level as exactly one root per coordinate. These constructions
work for arbitrary synchronized strong subtrees, including first levels above
the ambient roots and gaps of arbitrary finite length.

For one coordinate, `DefaultStrongBase` combines the decoder and root count
with the previously checked default-path stabilization and finite-priority
construction. For any finite coloring originally defined on ambient boring
nodes, it extends the coloring to all ambient nodes and obtains a homogeneous
witness in the selected evolution. The extension provably agrees on boring
nodes. At this checkpoint the comparison with ambient boring nodes was
still open. The next section records one direction of that comparison and
the use of the original coloring.

All 14 new exported declarations were locally kernel checked using the
pinned-source reconstruction and separately passed the transitive axiom
whitelist in `docs/local-strong-base-axioms.txt`. The manuscript crosswalk
combines these results with earlier checkpoint reports, rather than a new
whole-project audit. The standard complete Lake build of this snapshot
remains pending.


## Selected boring nodes and the original coloring

`NodeBoringPaths` proves that following any boring path from an ambient
boring node yields an ambient boring node, and specializes this to a boring
immediate edge. `DefaultStrongChild` identifies every selected child as an
ambient immediate child followed by default successors. It uses this to prove
that a selected boring edge preserves ambient boringness, then inducts along
selected paths to show that every boring root tuple of the one-coordinate
selected evolution denotes an ambient boring node. Consequently its
homogeneous-witness theorem applies the original coloring directly, without
claiming the selected witness has already transferred to the original forest.

At this checkpoint the converse comparison had not yet been proved; the
next section records it. Transfer of homogeneous witnesses remains open.
All 11 new exported declarations were locally kernel checked using
the pinned-source reconstruction and separately passed the transitive axiom
whitelist in `docs/local-strong-boring-axioms.txt`. The manuscript crosswalk
combines these results with earlier checkpoint reports, rather than a new
whole-project audit. The standard complete Lake build of this snapshot
remains pending.


## Boringness in the selected default tree

`NodeBoringReflect` proves that every ancestor of an ambient boring node is
boring and characterizes a boring child by its parent and its singleton
incoming edge. `DefaultStrongReflect` proves that if a selected child is
ambient boring, its induced singleton edge is boring. A selected path to an
ambient boring node therefore has boring edges throughout. Using the unique
selected root and parent decoder, it follows that, on every selected level of
a one-coordinate default strong tree, a root tuple is boring in the induced
evolution if and only if its represented ambient node is boring.

This completes the one-dimensional default-subtree boringness comparison,
not the homogeneous-witness transfer. The latter remains necessary for the
manuscript's base case. The result also does not yet establish the general
product or arbitrary boring strong-subtree comparison.

All 10 new exported declarations were locally kernel checked using the
pinned-source reconstruction and separately passed the transitive axiom
whitelist in `docs/local-strong-reflect-axioms.txt`. The manuscript crosswalk
combines these results with earlier checkpoint reports, rather than a new
whole-project audit. The standard complete Lake build of this snapshot
remains pending.


## Finite path-family lift from a strong subtree

`StrongLiftOne` lifts a boring basic prescription on a selected level to a
boring ambient path family on exactly its selected domain, preserving all
prescribed endpoints, assuming that level's strong-subtree boundary map is
boring. `StrongLiftPaths` composes those one-gap lifts over any finite number
of selected levels, for arbitrary synchronized forest strong subtrees whose
boundary maps are boring. The active source domain is exactly the image of
the selected active domain; all active endpoints are preserved. The
`DefaultStrongLiftOne` and `DefaultStrongLiftPaths` specializations discharge
the boundary hypothesis for a one-coordinate default strong tree. A local
example checks two nontrivial gaps starting above the ambient root.

At this checkpoint the full ambient completion and homogeneous-witness
transfer had not yet been proved; the next section records the
one-coordinate construction. All seven new exported declarations were
locally kernel checked using the pinned-source
reconstruction and separately passed the transitive axiom whitelist in
`docs/local-strong-lift-axioms.txt`. The manuscript crosswalk combines these
results with earlier checkpoint reports, rather than a new whole-project
audit. The standard complete Lake build of this snapshot remains pending.


## The one-dimensional witness transfer

`StrongFullLift` safely completes a lifted selected path family and,
after composing with the previous strong-subtree boundary, gives a full
boring ambient map with exactly the selected endpoints for synchronized
strong products with boring boundary maps. `DefaultStrongFullLift` applies
it to the one-coordinate default subtree. In one coordinate,
`DefaultStrongTransfer` shows that every boring immediate successor of the
base enters the boundary, corresponds to a boring selected successor, and
has the same final color under the completed ambient map. It transfers a
selected homogeneous witness to the original forest without an additional
default-stability assumption. The result is then expressed for arbitrary
level-indexed product colorings and arbitrary one-coordinate forests.

`productSomewhereDense_one` is the unconditional SD statement in the
ordered-forest product interface, with source level one above its base;
`productDense_one` applies the existing SD-to-DS implication. At that
checkpoint, the general homogeneity transfer had not yet been proved; the
next section records it. The concrete boring-scheme Ellentuck instance
remains open. Correspondence with the exact
manuscript assumptions and a complete standard Lake build also remain to be
reviewed.

All 21 new exported declarations were kernel checked locally using the
pinned-source reconstruction and separately passed the transitive axiom
whitelist in `docs/local-transfer-axioms.txt`. The manuscript crosswalk
combines these results with previous checkpoint reports. The local rebuild
uses reduced-import Mathlib facades; it is not a full Lake build or a fresh
whole-project axiom audit.

Both generic full-lift declarations were separately kernel checked and
passed the transitive whitelist in `docs/local-generic-full-lift-axioms.txt`.
`scripts/CheckTransfer.lean` exercises the boundary composition in one and
two coordinates at nonconsecutive levels.


## Product-tuple comparison and homogeneous transfer

`StrongRootCoordinate` matches selected roots with the original forest
coordinates. `StrongReflectPaths` reflects a joint boring prescription
from an ambient path family; `StrongPathGeometry` shows that matching
endpoints force the relevant nodes and children of the two families to
agree. Thus `StrongTupleComparison` proves selected and ambient boring
tuples equivalent on every selected level, assuming a boring root tuple and
boring boundary maps. The ambient-to-selected direction needs neither
boring-root nor boring-boundary assumptions.

`StrongRootProduct` identifies the root-tuple assumption with boringness of
the actual map from ambient roots to the selected roots. `StrongBoundaryTuple`
shows that the boundary image of a boring ambient successor tuple is jointly
boring in the selected system. `StrongHomogeneousTransfer` packages the root
and boundary assumptions as `BoringStrongProduct` and proves the homogeneous
transfer for arbitrary finite products, original product colorings, and full
ambient endpoint maps. It does not assume coordinate independence or a
finite colour type. The separate manuscript-fidelity review, the full
strong-subtree refinement interface, the remaining HL induction, and the
concrete Ellentuck instance are still open.

All 35 new exported declarations were locally kernel checked using the
pinned-source reconstruction and separately passed the transitive whitelist
in `docs/local-product-transfer-axioms.txt`. The two-coordinate integration
example uses nonconsecutive selected levels and an arbitrary boring system.
The combined manuscript crosswalk uses historical and new local reports;
this is not a fresh whole-project audit or a complete standard Lake build.


## From dense witnesses to a strong product

`ForestPathChoice` reads each ambient path endpoint in its original tree
coordinate. `SelectedForestPaths` turns a boring root product and full
ambient boundary-path families into actual synchronized strong subtrees;
jointly boring paths give a boring strong product. `DefaultStrongProduct`
uses original default paths to obtain this construction in any finite
dimension, including selected levels above the ambient roots.

`DenseWitnessSchedule` selects the successive homogeneous maps and proves
the required arithmetic, boringness, and preservation of the common color.
`SelectedForestPreimage` pulls every later boring selected tuple back to a
jointly boring boundary tuple above the selected root. The root itself is
above the dense base. `DenseStrongMonochrome` and `SelectedTupleCoverage`
then show that every actual boring product tuple in the generated subtrees
has the common color. `DenseImpliesStrong` proves DS implies SS for the
actual product interface, composes it with the existing SD-to-DS theorem,
and obtains the one-dimensional strong-product conclusion.

All 55 new exported declarations were locally kernel checked against the
pinned-source reconstruction and directly checked against the transitive
axiom whitelist in `docs/local-dense-implies-strong-axioms.txt`. The local
two-coordinate default-path example includes a selected root above the
ambient root and nonconsecutive levels; another example checks the
one-coordinate strong-product corollary. A fresh complete root build and
whole-project axiom audit were attempted but the local reduced dependency
closure lacks project modules including `Density` and `SafeForest`. A full
standard Lake build and manuscript-fidelity review remain outstanding.


## Branch-conditioned evolutions

`BranchConditionedEvolution` constructs an ordered-safe free evolution with
a parent decoder from a boring branch and child-closed free sublevels.
`BranchConditionedPaths` proves that any boring free path family gives a full
ambient boring completion preserving the branch, all selected free paths,
and defaults to the branch's left. `RootBranchConditioning` constructs the
required sublevels from all roots to the right of a fixed root. For an
actual ordered forest, when the chosen root is first, these are exactly the
other components even under a permutation of the root order. It also supplies
a default boring branch. The coupled integration example fixes a right-going
branch edge and checks that a second right choice is forbidden; it exercises
a shifted three-level completion. The example is an abstract level system,
not an example of a genuine branching forest.

The declarations were locally kernel checked using the pinned-source
reconstruction and checked against the transitive axiom whitelist in
`docs/local-branch-conditioning-axioms.txt`. The manuscript crosswalk uses
historical plus new local reports. The full standard Lake build, a fresh
whole-project axiom audit, the precise identification needed to invoke the
lower-dimensional forest theorem, and the coloring and diagonalization
steps remain open.


## The conditioned forest and the induced coloring

`ForestWithout` removes the branch's coordinate, constructs the induced
ordered forest on the remaining original trees, transports the ordered
safety predicate, and identifies its entire level evolution with the
conditioned evolution after dependent child relabelling. `BranchRootTuple`
adjoins the branch to a boring free root tuple. `BranchReflect` constructs
free paths from ambient paths and proves that, when the branch and free
roots cover the initial level and children have distinct targets, the
free tuple is boring if and only if the corresponding ambient tuple with
the branch is boring. `BranchConditionedDense` discharges those geometric
conditions in an actual forest and applies the lower-dimensional product
dense theorem to the original coloring pulled back along the branch.

The local integration checks include an arbitrary two-tree ordered forest
with an arbitrary boring system, using the established one-dimensional
dense theorem, and a genuinely branching abstract two-root example with a
coupled at-most-one-right safety rule. In the latter the branch goes right
and another right choice is rejected. All new exported declarations were
locally kernel checked using the pinned-source reconstruction and directly
checked against the transitive whitelist in
`docs/local-conditioned-forest-axioms.txt`. In addition, a fresh partial
audit of 835 `CheckCore` declarations passed the same whitelist; its report
is `docs/local-core-nondensity-axioms.txt`, and its exact query source is
generated from `CheckCore.lean` by `scripts/make_nondensity_axiom_audit.py`.
That partial audit omits the density, abstract projection and generic fusion
declarations. The complete manuscript crosswalk combines these 835 fresh
reports with 15 historical reports for those omitted declarations. This is
not a fresh whole-project audit or a full standard Lake build. Stabilization
and the remaining dimension induction, as well as the concrete Ellentuck
instance, are open.

## The branch-slice claim

`BranchTupleMaps` proves that adjoining the branch preserves and reflects
tuple extension, that every ambient boring tuple on the branch slice has a
conditioned preimage, and that conditioned homogeneous witnesses lift to
full ambient boring maps which use defaults to the branch's left.
`BranchPointFusion` proves that a strictly increasing sequence of boring
points has an infinite boring limit branch; `GradedTaskQueue` and
`BranchTaskDiagonal` fairly process finite-level tasks and take a default
step when no task is ready. `BranchSliceGame` extracts the task witnesses
from failure of the branch claim, and `BranchSliceClaim` carries out the
contradiction using the lower-dimensional dense product hypothesis.
`BranchSliceForest` identifies path extension with actual forest ancestry
and root-tuple extension with coordinatewise product extension, and obtains
`branchProductClaim_of_productDense` for actual boring products and full
boring endpoint maps. The formal diagonalization enumerates boring full
tuples and colours, rather than only tuples in the free components; this is
enough because the base obtained from the limiting branch is itself such a
tuple. The endpoint map retains defaults to the left of the chosen point.

All 69 new exported declarations were locally kernel checked using the
pinned-source reconstruction and directly checked against the transitive
axiom whitelist in `docs/local-branch-slice-axioms.txt`. A two-coordinate
integration example applies the earlier one-dimensional dense theorem to
the branch claim with an arbitrary boring system and three colours; a
separate fusion example uses nonconsecutive levels. The 835-declaration
partial core audit and the 424-entry manuscript crosswalk passed locally;
the latter includes 15 historical reports as described above. A full
standard Lake build, manuscript-fidelity review, the stabilization claim,
the finishing dimension induction and the concrete Ellentuck instance remain
open.

## Finite conclusion of the dimension induction

`PriorityStates` extends the previous priority lemma to requirements about
the entire accumulated map, not just individual endpoint nodes.
`PrioritySlices` specializes it to all boring tuples in a branch slice. It
proves that the manuscript's stability condition for arbitrary boring
extensions is equivalent to stability for images under full boring maps,
that the branch claim supplies each subsequent slice, and that default
extensions preserve every earlier good slice. Consequently the branch claim
and default stability yield a homogeneous full map one level above the base.

`BranchSliceAbstract` factors the branch diagonalization through dense
statements on fixed-branch conditioned evolutions. The original forest
branch theorem now uses this shared result. `DimensionInduction` applies it
to actual forest products and combines the conditional selected-evolution
argument with the existing transfer to an ambient endpoint map. On a selected
strong product, default stability and dense statements for every conditioned
free evolution remain explicit assumptions: obtaining the stabilizing strong
product and deriving those conditioned statements from lower-dimensional
product density are not yet formalized.

The local integration check uses an arbitrary two-tree ordered forest and
boring system with the colour recording whether the first coordinate has
always followed its default path. It proves this colour stable, including in
branching settings, and applies the unconditional one-dimensional dense
theorem to get the corresponding two-tree homogeneous endpoint witness. The
existing coupled-safety branch example and branch-claim integration check
were also replayed. All 23 new exported declarations were locally checked
against the transitive whitelist in `docs/local-dimension-induction-axioms.txt`.
The fresh partial non-density core audit contains 858 declarations, with the
same 15 density/projection/generic fusion declarations omitted; the manuscript
crosswalk uses historical reports for those 15. The reduced-import local
kernel replay does not replace a complete standard Lake build or a fresh
whole-project axiom audit.

## Selected strong forest and the remaining induction premise

`SelectedForestLevels` reuses Milliken's compressed source construction
with the identity selection to represent each selected strong subtree as a
new ambient tree. Its levels are exactly the actual selected nodes and its
ancestor order is the original one. `SelectedForestOrder` preserves the
lexicographic level ordering. `SelectedForestSafety` identifies each actual
child with the corresponding selected-evolution edge and transports the
ordered boring system, obtaining equality of the two evolutions up to child
relabelling. `RelabelDefaultStability` shows that this relabelling preserves
default paths and the default-colour stability predicate.

`SelectedForestInduction` applies the lower-dimensional dense product theorem
to the actual selected forest, transports the homogeneous witness back to the
selected evolution, and transfers it to the original ambient forest. Thus
`productSomewhereDense_succ_of_dense_and_stabilization` proves the complete
conditional induction step with a single outstanding premise:
`ProductDefaultStabilizationStatement`. That premise asserts existence of
the stabilizing boring strong product; it has not yet been proved from the
lower-dimensional strong theorem. The concrete boring-scheme Ramsey-space
instance also remains open.

The local integration check instantiates the result with three colours on an
arbitrary two-tree ordered forest and arbitrary boring system, using the
established one-dimensional dense theorem. A genuinely branching coupled
safety example flips the Boolean edge labels, checks that the default becomes
`true` while the default path stays the same, and verifies that two coupled
choices remain forbidden. All 34 new exported declarations passed direct
transitive axiom checks in `docs/local-selected-forest-axioms.txt`. The fresh
partial non-density core audit now checks 892 declarations; 15 density,
projection and generic fusion declarations still use historical reports in
the manuscript crosswalk. The standard full Lake build and a fresh complete
project-wide axiom audit remain pending.

## Stabilization: default branches and common cones

`DefaultBeforeFree` completes an arbitrary jointly boring free path family
while preserving every selected path and every default path to its left. It
applies this to a family of actual boring base tuples and defines their
ambient colour vector after the common free extension. No independent-choice
assumption is used. `DefaultBranchConditioning` proves the equivalent
one-level and finite-path compatibility for a default conditioned branch,
and constructs the corresponding actual ambient boring tuples.

`FreeConeSelection` constructs a common ordered free evolution from an
arbitrary finite set of roots: every default branch to the left conditions the
same free system. `ConeForestGeometry` constructs actual ambient cone trees
above a product and identifies their synchronized products with original
coordinatewise descendants. `ForestConeSelection` proves that selected
root-set nodes are exactly the corresponding actual ambient cones.
`DefaultBranchVector` and `RootSetDefaultVector` package the finite colour
vector and apply the lower-dimensional strong theorem, assuming the relevant
free boring tuples have been identified with the actual cone-forest tuples.
That identification is now established for cones in the components other
than a distinguished tree by `FreeConeForest`, `PartialConeGeometry`, and
`PartialConeVector`: ancestry, ordered safety, boring tuples, and actual
ambient product endpoints agree. The resulting vector theorem applies the
`d`-dimensional strong theorem on the actual `d`-forest without an extra tuple
equivalence. The initial result colors full root tuples of the shifted
ambient evolution; the original product-coloring bridge is treated below.
The protected local refinement and fusion producing a stable strong product
remain to be established.

Local checks include a coupled at-most-one-right system, where a free right
move is compatible with an earlier default but not with an earlier right
move; a genuinely branching three-root coupled system with two default
branches sharing a cone; and finite-vector applications of the established
one-dimensional strong theorem. All 55 new exported declarations passed
transitive axiom checks in `docs/local-stabilization-components-axioms.txt`.
The new two-tree integration check applies the proved one-dimensional strong
theorem to two colours and two default branches without a tuple-equivalence
premise. All 33 new declarations passed the direct checks recorded in
`docs/local-partial-cone-axioms.txt`, and that partial non-density audit
covered 980 declarations. The same 15 density, projection, and generic fusion
declarations use historical reports in the manuscript crosswalk. A standard
complete Lake build, a fresh complete project-wide axiom audit, the remaining
stabilization construction, and the concrete Ellentuck-space instance remain
pending.

## Original product colors and boring prefixes

`TailPrefix` prepends an original boring tuple to a full shifted boring tuple
and proves that the result extends the original prefix. `PrefixConeVector`
uses a separate original prefix for each default branch, retaining that
branch's default path and the selected free endpoints. It also proves that
two prefixes with the same free source have the same free endpoint, even
when their distinguished branches differ.

`PartialConePrefix` converts actual boring product prefixes and their
original product coloring into that vector. For a finite family of prefixes
with the same free nodes and a lexicographically first distinguished tree,
`partialCone_aligned_product_vector_homogeneous` applies the lower-dimensional
strong theorem on the actual free cones. It proves simultaneous color
homogeneity and identifies the resulting free endpoints with the actual
ambient cone-product nodes. This is the color-vector step, not a proof of the
protected refinement, persistence of earlier requirements, or fusion.

The local integration check uses the established one-dimensional strong
theorem with two product prefixes and two colors. A separate genuinely
branching at-most-one-right example has two different boring prefixes sharing
their free node and proves that the two vector entries can differ. The 23 new
declarations passed the direct report in `docs/local-prefix-vector-axioms.txt`.
The current fresh partial non-density audit covers 1003 declarations; 15
density, projection and generic fusion declarations use historical reports
in the manuscript crosswalk. A standard complete Lake build and a fresh
complete project-wide audit remain pending.

## Free-cone completion and protected initial levels

`FreeConeCompletion` safely completes every active path in a free-cone
selection to a jointly boring ambient path family, retaining each selected
path at every intermediate level and following defaults at all sources to
its left. `FreeConeBoundary` extracts the paths from the actual chosen strong
product, and `FreeConeProductCompletion` assembles their completions and the
completed root tuple into a boring ambient strong product. If its increasing
level sequence fixes the first `N` levels, `ProtectedInitialLevels` proves
that the whole `N`th finite approximation is fixed. It also provides an
increasing sequence with an arbitrary protected prefix and later gaps.

At this checkpoint, the selected boundary endpoint was known to belong to
the completed product only when its source lay on the corresponding completed
boundary. The next checkpoint below discharges that hypothesis and identifies
the selected product exactly.

Local kernel checks include a genuinely branching at-most-one-right example:
the free right choice survives the completion while two earlier roots follow
their default paths. An integration check combines an actual cone product,
boringness and prefix protection. All 50 new declarations passed the direct
axiom report in `docs/local-free-cone-completion-axioms.txt`; the fresh partial
non-density audit covers 1053 declarations. Fifteen density, projection and
generic fusion declarations in the manuscript crosswalk retain historical
reports. As above, these checks used the reduced-import local reconstruction;
the full standard Lake build and complete fresh audit remain pending.

## Exact restriction to the free cones

`FreeConeInclusion` proves by induction that every selected free-product
level occurs in the completed ambient product, discharging the former
boundary-membership assumption. It also proves the converse: the completed
product has no additional nodes in the selected free cones. The resulting
`freeConeCompletedProduct_carrier_iff` holds at every ambient height, and
`freeConeCompletedProduct_boundary_endpoint_exact` identifies the boundary
maps on the entire free boundary. The argument uses actual forest ancestry
and uniqueness of strong successors; it does not assume independent choices.

An integration check invokes the proved one-dimensional strong theorem,
completes its monochromatic cone product, and checks exact carrier agreement.
All 22 new declarations passed their direct axiom report. The fresh partial
non-density audit covers 1075 declarations; 15 density, projection and generic
fusion declarations in the crosswalk retain historical reports. These checks
again use the reduced-import local reconstruction, not a complete Lake build.
At that checkpoint, the arbitrary-level protected graft, preservation of
earlier stability requirements, fusion, and the concrete Ellentuck instance
remained open.

## Completion above an arbitrary ambient level

`AllLevelCones` constructs the actual forest with one full cone for each node
at an arbitrary ambient level. Its later levels are in bijection with the
corresponding original levels, and the bijection preserves and reflects
ancestry. `AllLevelConeModel` realizes the original tail on that forest: it
preserves the full ordered-safety structure, including the safe-choice
operation and all default paths. `RelabelFreeCones` gives reusable transport
of free selections and their actual forest models under dependent child
equivalences. `AllLevelFreeCone` uses this to move the chosen free forest to
the all-cone forest with its original nodes, order and safety system.

`AllLevelCompletion` constructs a boring strong product on all these cones,
proves that it agrees exactly with the original selected product, and proves
the root and boundary default-path properties to the left. An integration
check uses the actual non-omitted cones and the established one-dimensional
strong theorem at an arbitrary ambient level. At that checkpoint, grafting
onto the original finite prefix and persistence of stability and fusion had
not yet been proved.

The 60 new declarations passed direct axiom checks. The fresh partial
non-density audit covers 1135 declarations; the 15 density, projection and
generic fusion declarations in the manuscript crosswalk retain historical
reports. The local reconstruction still uses reduced Mathlib imports; a
complete standard Lake build and complete fresh audit remain pending.

## Protected arbitrary-level refinement

`AllLevelGraftExact` constructs a boring synchronized strong product in the
original forest, fixes every level below the protected level, and identifies
its entire tail with the input all-cone product. `BoringConeRefinement`
applies this to the completed free-cone product and proves exact carrier
agreement on every originally selected cone. Its root extension is total,
boring and injective, with image exactly the first selected tail level. Its
action on original tuples preserves and reflects ambient boringness.

The integration test applies the existing one-dimensional strong theorem to
actual cones, then checks the homogeneous selected product, protected graft,
exact carrier agreement and root-map properties in a single construction.
It is uniform in the protected level, including zero. The 67 new declarations
passed a direct axiom audit; the fresh partial non-density audit covers 1202
declarations. The crosswalk checks 551 exact source declarations, with 15
density, projection and generic fusion reports retained from the earlier
checkpoint. The source graph, root-only source hygiene, 13 checker tests and
the order-sensitivity regression pass. The dependency-integrity check cannot
run on the reconstructed dependencies because their Git metadata is absent;
the complete standard Lake build and a complete fresh audit remain pending.

At that checkpoint, the comparison between ambient and refined-product tuple
boringness, preservation of earlier stability requirements, fusion and the
concrete Ellentuck instance had not yet been connected.

## Refined tuples and stability at the root image

`SelectedPathTuples` supplies a reusable comparison for a boring full path
map into an arbitrary selected strong-product level. Instantiating it with
the protected root map, `BoringConeRefinementTuples` proves that a tuple's
image is boring in the refined strong product exactly when the original
tuple is boring; the actual ambient endpoints agree as well.

`StableTupleExtension` proves that stability of one ambient boring tuple
survives a jointly boring extension along the distinguished default path.
`PartialConeVectorRefinement` combines a lower-dimensional homogeneous vector,
the actual protected graft, refined tuple comparison, the default root map,
and preservation of any earlier ambient stability at its root image.
`PartialConeBoundary` additionally proves that each later selected boundary
in the distinguished first component follows the original default path.
The integration test instantiates the construction using the proved
one-dimensional theorem and two aligned product prefixes, and checks the
later default boundaries too. At that checkpoint, linking those boundaries
to all induced default paths and stability inside the refined product, general
arbitrary-root-set realization, fusion, and the concrete Ellentuck instance
remained open.

All 25 new exported declarations passed their direct axiom audit; the fresh
partial non-density audit covers 1227 declarations. The crosswalk checks 570
exact source declarations, with 15 density, projection and generic fusion
reports carried over from earlier checks. The module graph, root-only source
hygiene, 13 checker tests, and order-sensitivity regression pass. As in the
preceding checkpoint, this is a reduced-import local reconstruction: a full
standard Lake build and dependency-pin verification remain pending.

## Earlier stability inside the protected refinement

`StrongDefaultPaths` gives a reusable interface proving that selected default
paths agree with ambient defaults when the selected boundary maps follow
defaults. `PartialConeFullDefaults` establishes that interface for the
distinguished first component before, across, and after the protected level.
`StrongStabilityTransfer` transfers an ambient stable tuple into a selected
strong product when its distinguished default paths agree.

`PartialConeStability` applies this at the protected level to the root image
of an earlier stable tuple. `PartialConePrefixStability` identifies every
earlier tuple with the corresponding protected tuple and transfers stability
there. `PartialConeStableVector` combines both conclusions with the previously
proved homogeneous vector in one actual boring strong-product refinement,
conditional on the lower-dimensional strong theorem. An integration check
instantiates this with two aligned prefixes and the proved one-dimensional
theorem. The next steps are showing that the newly processed tuples become
stable, iterating the finite stage, and proving the relevant fusion and concrete
Ellentuck instance; arbitrary root-set realization is still separate.

All 18 new exported declarations passed their direct axiom audit; the fresh
partial non-density audit covers 1245 declarations. The crosswalk checks 587
exact source declarations, with 15 density, projection and generic fusion
reports carried over from earlier checks. The module graph, root-only source
hygiene, 13 checker tests, and order-sensitivity regression pass. The local
checks use reduced imports; a full standard Lake build and dependency-pin
verification remain pending.

## New stability from the homogeneous vector

`FreeConeRestriction` proves that restricting jointly boring ambient
paths to any successor-closed free cone selection is jointly boring;
`restrict_boring_extension` preserves all covered endpoints above a
specified original prefix. The proof uses hereditary safety, not
independence. `PartialConeCoverage` identifies every eligible retained
ambient tuple with an actual boring product tuple of the selected free
cone trees. `PartialConeNewStability` supplies the ambient hypotheses
for every boring extension in the graft's own evolution. Its distinguished
default path is the original default path, and the protected root image
is the extension's prefix.

`partialConeRefinement_stable_of_vector` compares the vector coordinate
at the extension and at level zero of the cone product.
`partialCone_aligned_vector_stabilizes` combines this new stability with
prior stability, an unchanged protected prefix, and the actual boring
strong product, conditional on the lower-dimensional strong theorem.
`CheckNewStableVectorRefinement` instantiates this with two aligned
prefixes and the proved one-dimensional strong theorem. The remaining
stabilization tasks are finite-stage iteration, fusion, and the concrete
Ellentuck instance; arbitrary-root-set realization is still separate.

All 12 new exported declarations passed their direct axiom audit; the fresh
partial non-density audit covers 1257 declarations. The crosswalk checks 599
exact source declarations, with 15 density, projection and generic fusion
reports carried over from earlier checks. The module graph (186 production
modules), root-only source hygiene, 13 checker tests, and order-sensitivity
regression pass. These local checks use reduced imports; a full standard
Lake build and dependency-pin verification remain pending.

## Finite stabilization and the stage schedule

`SelectedPathEquiv` proves a covering boring path map induces an exact
bijection of boring tuples; `PartialConeTupleEquiv` specializes it to the
protected frontier and all earlier levels. The transport follows actual
ambient ancestry. `SelectedForestStableAt` identifies individual
stability (not merely the global predicate) across the actual selected
forest's edge relabelling and proves the selected root order is inherited.

`FiniteStabilizationState` records actual ordered forests and colourings,
strong-product refinements, the selected-forest colour pullback, and
protected steps with tuple bijections, ambient ancestry, and persistence
of stability. `FiniteStabilizationStep` constructs a protected step from
the whole aligned family containing a specified tuple, using the previous
vector theorem. The chosen tuple becomes stable in the actual next-state
forest.

`FiniteStabilization` uses the inverse tuple bijection to embed the new
unstable tuples in the old ones, missing any newly stabilized tuple.
The number decreases strictly. `exists_finite_stabilization_through`
constructs an actual finite chain ending with every tuple through the
frontier stable, provided earlier levels were stable. The chain composes
the protected tuple bijections, original ambient level maps, and actual
boring-tuple colour pullbacks. `StabilizationSchedule` chooses such a
chain at each successive frontier, with stability of all processed
levels and fixed earlier level numbers. Composing the strong products
as ambient strong subtrees and obtaining the single fusion limit remain
open. The general arbitrary-root-set construction is still separate.

All 57 new named declarations passed their direct axiom audit; the fresh
partial non-density audit covers 1314 declarations. The crosswalk checks
656 exact source declarations, with 15 density, projection and generic
fusion reports carried over from earlier checks. The dimension-two
integration check uses the proved one-dimensional strong theorem for
every finite vector colour type. The module graph (193 production
modules), root-only source hygiene, 13 checker tests, and order-sensitivity
regression pass. The local checks use reduced imports; a full standard
Lake build and dependency-pin verification remain pending.

## Geometric strong-product composition

The three new modules above are checked locally against the reduced-import
reconstruction. The finite chain now yields actual ambient strong trees,
with exact source-level images, inherited ancestry, injective projections,
and full protection of the earlier initial carriers. Relabelling preserves
the tuple indices exactly; the tuple pullback is geometric and the root
of a two-step composite is boring. Joint boundary boringness and induced
safety/default-path agreement are still open, as is the fusion limit.

All 27 new named declarations passed a direct axiom audit. The fresh
non-density audit covers 1341 declarations; the crosswalk checks 683
exact source declarations, with 15 historical density/projection/generic
fusion reports reused. Module graph (196 production modules), root-only
source hygiene, 13 checker tests and order-sensitivity regression pass.
Full standard Lake build and dependency-pin verification remain pending.

## Exact ordered-safety composition

The local workspace was reset after the previous checkpoint. The full
project source tree was restored and hash-checked against the pushed
commit, and the pinned Lean toolchain and required dependency subset for
these proofs were rebuilt. `SublevelComposition` proves that selecting
ordered sublevels twice is literally the composite selection; it compares
both the boring predicate and specified safe choices. `SublevelTransport`
proves commutation with child relabelling and combines these operations
into a single composite restriction/transport equality. This is purely
finite-level algebra; the geometric boundary lift and actual child-label
compatibility are still open.

All 10 new named declarations were directly checked locally and pass the
axiom whitelist, see `local-sublevel-composition-axioms.txt`. All 693
linked source blobs and the corresponding direct-audit queries have been
checked statically; the earlier 683 declarations retain their previous
audit status, not a new whole-project replay. The 198-module graph,
root-only source hygiene, 13 checker tests and order-sensitivity
regression pass. The extended dependency reconstruction and full standard
Lake build are not yet complete.

### Joint boringness of composed refinements

The reduced-import replay now completes the entire 1176-module dependency
closure of `RefinementTupleGeometry` using Lean 4.35.0-rc3. In addition
to the previously recorded Mathlib import facades, the local recovery
copies of `RamseySpace.Finitization` import the pinned
`Mathlib.Data.Set.Finite.Lattice` and `Mathlib.Data.Nat.Find`, and
`Milliken.GeneralTree.LowerFinite` imports the pinned
`Mathlib.Basic.Finite.Sigma`. Only imports were added to these two
recovery copies; their proof bodies were unchanged. This is not a
standard Lake build.

The three new production modules `StrongBoundaryComposition`,
`StrongCompositionBoundaryGeometry`, and `RefinementComposition`
were compiled locally. They prove the full-path boundary criterion,
the exact composed gap, preservation of selected endpoints and
boringness under child relabelling, and joint boringness of the
actual geometric composite. The resulting `Refinement.compose` is an
actual `X.Refinement` with geometric trees and the composed level map.
All 12 new declarations pass direct transitive axiom audits (only
`propext`, `Classical.choice`, and `Quot.sound`); see
`local-refinement-composition-axioms.txt`. All 705 manuscript-linked
source blobs and unique audit queries match. The 201-module graph,
root-only hygiene, 13 checker tests, and order-sensitivity regression pass.

Remaining: equality of the geometrically induced safety and default
paths with the iterated restriction/transport, exact compatibility of
the composed tuple and colour maps, and the actual infinite nested
fusion. No density proof or final boring HL/Ellentuck claim is marked
complete.

### Canonical coordinates, selected safety, targets, and default paths

The six new production modules `SublevelRange`,
`RefinementIndexComposition`, `RefinementSafetyComposition`,
`RefinementTargetComposition`, `RefinementDefaultComposition`, and
`RefinementColourComposition` were compiled with the same recovered local
Lean 4.35.0-rc3 dependency closure. Equal selected ranges have exactly the
same ordered enumeration after canonical Fin casts. The actual composite
induces the same safety systems (including the specified safe choices)
as iteration, the same child targets, and the same default paths from
every starting level. Original root coordinates agree, and the original
tuple and colour projections agree for boring tuples whose indices
correspond under the canonical casts.

All 30 new declarations pass direct transitive axiom audits (only the
standard whitelist); see `local-composition-compatibility-axioms.txt`.
All 735 manuscript-linked blobs and unique audit queries match. The
207-module graph, root-only source hygiene, 13 checker tests, and
order-sensitivity regression pass. This remains a reduced-import replay,
not a standard Lake build or a fresh audit of every earlier declaration.

Remaining: construct the bijection on all boring tuples under these
coordinate identifications, establish the protected finite-level
identifications in one actual infinite nested fusion, and complete the
concrete boring Halpern–Läuchli and Ellentuck applications. Density is
outside the present scope.

### The actual geometric fusion and stability of composite refinements

The seven new production modules `RefinementTupleComposition`,
`RefinementStabilityComposition`, `ActualStabilization`,
`ActualStabilizationSchedule`, `ActualFusionGeometry`,
`FrozenStrongFusion`, and `ActualFusionBoring` compile in the same
local recovered Lean 4.35.0-rc3 dependency environment. The full
boring-tuple equivalence, expressed by canonical ordered index casts,
preserves and reflects boringness, extension, the first-root default
condition, colour and individual stability. A finite chain can therefore
be collapsed to one actual refinement. The schedule now consists of
nested actual refinements of the single original forest, stable on every
processed frontier, with their original levels and entire selected
carriers frozen below the frontier. The diagonal is a genuine strong
subtree in each original coordinate, contained in every schedule stage,
with exactly those frozen source levels. Its root tuple is jointly
boring. This establishes the geometric fusion, conditional on the
lower-dimensional vector strong theorem used for the finite stages.

All 51 new named declarations pass direct transitive axiom audits
(only the standard whitelist); see `local-actual-fusion-axioms.txt`.
All 786 linked blobs and unique direct audit queries match. The
214-module production graph, root-only source hygiene, 13 checker tests,
and order-sensitivity regression pass. As before, this is a reduced-import
local replay, not a standard Lake build or a fresh complete replay.

Remaining: the fusion's joint boundary maps must be verified boring
using the two frozen adjacent levels; then the induced system and its
boring tuples, default paths, and stability must be compared with the
appropriate stages. The final concrete boring HL and Ellentuck theorem
applications are not yet checked. No density formalization was added.

### Closed boring Halpern–Läuchli dimension induction

The local recovered Lean 4.35.0-rc3 build of
`SelectedForestInduction` succeeded (1121 checked dependencies, five
additional modules). The six new modules `FrozenBoundary`,
`FrozenPrefix`, `FrozenPrefixStability`, `FrozenDefaultPaths`,
`ActualFusionStability` and `BoringHalpernLauchli` all compiled locally.
Frozen adjacent levels determine the actual joint boundary maps. On
a common prefix the canonical tuple equivalence preserves and reflects
boringness, colour, extension and the selected first-root default
condition, so stability transfers from the processed endpoint level to
the actual fusion. The uniform induction over every finite colour type
then discharges the lower-dimensional vector strong theorem and proves
SD, DS and SS in every positive finite dimension.

All 42 new direct transitive axiom audits pass the standard whitelist
(`propext`, `Classical.choice`, `Quot.sound`); see
`local-boring-hl-axioms.txt`. All 828 linked declarations have matching
exact blobs and unique audit commands. The 220-module production graph,
root-only source hygiene, 13 checker tests and order-sensitivity regression
pass. This is a reduced-import local replay, not a standard Lake build
or a fresh complete replay. No density formalization was added.

### Full extension schemes and range-order finitization

The eight new modules `FullExtensionMap`, `FullScheme`,
`FullSchemeProjection`, `FiniteScheme`, `SchemeRangeOrder`,
`SchemeApproximations`, `FiniteSchemeOrder` and `SchemeFinitization`
compiled locally. The `SchemeFinitization` import closure contains
1044 checked modules in the recovered dependency environment.
Full boring maps retain every endpoint, are finite at fixed
source/target levels, and at source zero correspond bijectively
to boring product tuples. An infinite scheme projects to a boring
strong product with exactly the original levels and restrictions to
the selected boundaries. Conversely every boring strong product is
the exact projection of a full scheme obtained by safe completion.

The range-ancestor order on full schemes is a partial order; its
finite variant is reflexive and transitive. Finite prefixes are
realized, separated, coherent, and compatible prefixes reconstruct a
full scheme. The resulting upstream `ApproximationSystem` and
`Finitization` are constructed, including the finite lower cones,
finite-prefix characterization of the infinite order and initial
segment clause. The sequential closedness criterion is checked.
The range-ancestor condition must still be identified with the
manuscript's omitted-level composition relation. Neither relative
projection-surjectivity inside a prescribed scheme nor A.3/A.4 of
this concrete system is proved yet.

All 94 new named declarations pass direct transitive axiom audits
(only the standard whitelist); see `local-full-scheme-axioms.txt`.
All 922 linked blobs and unique audit commands match. The
228-module production graph, root-only source hygiene, 13 checker
tests and order-sensitivity regression pass. As before this is a
reduced-import local replay, not a standard Lake build. Density is
unchanged.

### Scheme depth, splicing, amalgamation and ancestor routes

The recovered, exact pinned RamseySpace `Axioms`, `Closed`, and
`Fusion` source blobs were checked against their upstream Git object
IDs. The new four production modules compile in the same local
reduced-import replay (not a standard Lake build).
The absolute source cut characterizes depth, and splicing realizes
any finite subscheme inside its containing infinite scheme.
Both concrete A.3 clauses, including equality of neighbourhoods
in the second, metric closedness, and fusion completeness hold
for the range-ancestor order. Range comparison is equivalent to
traversing a crossed block along the unique endpoint ancestor
routes. Simultaneous basic maps, the global composition relation,
relative strong-product projection and A.4 remain to be proved.

All 32 new named declarations have direct transitive axiom audits
in `local-scheme-amalgamation-axioms.txt`; only standard axioms occur.
All 954 exact linked blobs and unique audit commands match. The
232-module production graph, root-only source hygiene, 13 checker
tests and order-sensitivity regression pass. Density is unchanged.

### Omitted-map composition order and safe basic choices

The new production modules prove the equivalence of the finite and
infinite range order with the raw omitted-map composition witnesses
and with common boring intermediate choices. Equal-level ancestry
is literal equality; the raw maps are indexed by the injective
preceding full maps. All previously checked A.1--A.3, depth,
relative finite-prefix realization, and closedness statements
therefore apply to the composition comparison. The partial endpoint
preserving basic-choice lemma, actual full boring map composition,
and one-step basic-map conversion are reusable for relative lifting.
Relative strong-product projection, tail reindexing and A.4 remain.

All 38 new declarations pass direct transitive axiom audits
(`local-scheme-composition-axioms.txt`); the exact 992 linked blobs
and unique audit commands match. The local reduced-import closure
for the new modules together with amalgamation contains 1055 compiled
modules. All 236 production modules are reachable, root-only source
hygiene, 13 checker tests and the order-sensitivity regression pass.
A full standard Lake build is still outstanding. Density is unchanged.

### Relative completion and projection lifting

The 4 new modules and the refactored `FullSchemeProjection` compile
locally. An absolute-level full-map wrapper avoids repeated gap
transports, and relative completion is established for every
nonempty ambient interval. Any compatible partial boring endpoint
map is extended by a full boring map with exactly those prescribed
endpoints and range-ancestor comparison to every crossed block.
All nodes of the projected product are in the corresponding block
range, and relative surjectivity of the infinite projection in
positive dimension is checked. Existing public absolute projection
statements are retained, using a generic agreement criterion.

All 51 direct axiom audits (39 new declarations and 12 previously
linked declarations from the refactored module) pass the standard
axiom whitelist, see `local-relative-projection-axioms.txt`.
All 1031 exact linked blobs and unique audit commands match.
The 240-module production graph, root-only source hygiene, 13
checker tests and order-sensitivity regression pass. As before,
this is local reduced-import replay, not a standard Lake build.
Projection monotonicity, finite-height relative surjectivity,
tail rebasing and A.4 are outstanding. Density is unchanged.


### Projection monotonicity and finite relative lifting

Three new production modules compile locally:
`SchemeProjectionOrder`, `FiniteSchemeProjection`, and
`FiniteRelativeProjection`. The two relative projection directions,
finite-prefix independence and compatibility, and relative finite
lifting without assuming containment of an infinite continuation
are checked. The finite target is represented as a realized prefix
of a boring strong product. The separate intrinsic finite-product
representation bridge, tail rebasing and A.4 remain.

All 17 new declarations pass direct axiom checks in
`local-projection-monotonicity-axioms.txt`; all 1048 exact linked
source blobs and unique audit commands match. The 243-module
production graph, root-only source hygiene, 13 checker tests and
order-sensitivity regression pass. Verification is local
reduced-import replay, not a standard Lake build. Density is unchanged.

### Concrete A.4

Six new modules compile locally: TailMapTransport, TailBlockTransport,
SchemeTailRebase, SchemeOneStep, RelativeBoringHL, SchemePigeonhole.
The 54 new public declarations pass the exact transitive axiom audit,
recorded in local-scheme-pigeonhole-axioms.txt (only propext,
Classical.choice, Quot.sound allowed). All 1102 linked declaration
blobs and unique CheckCore commands match. The 249-module reachable
production graph, root-only source hygiene, 13 checker tests and the
order-sensitivity regression pass. In particular schemePigeonhole
and schemeAbstractRamseySpace compile. These use reduced-import
local replay, not an ordinary full Lake build; the final abstract
Ellentuck application and nonempty strong neighbourhood lift are
not yet compiled. Density is unchanged.

### Exact basic-neighbourhood projection and finite-colour conclusions

SchemeNeighborhoodLift, StrongApproximationProjection,
IntrinsicFiniteBoring and SchemeMilliken compile in the same local
replay, including the exact pinned upstream combinatorial Baire and
Standard modules and their dependencies. All 29 new public
declarations pass the transitive axiom audit in
local-neighborhood-lift-axioms.txt. All 1131 exact linked blobs and
unique CheckCore commands match. The 253-module graph, root-only
source hygiene, 13 checker tests and order-sensitivity regression
pass. The finite-colour theorem and the concrete geometric
projection conditions are checked; a full standard Lake build and
the final topology applications remain. Density is unchanged.


### Intrinsic finite products and direct Milliken

IntrinsicFiniteStrong, FiniteSchemeTail and DirectSchemeMilliken
compile locally. All 24 new public declarations pass the exact axiom
audit in local-direct-milliken-axioms.txt. All 1155 linked blobs and
unique CheckCore commands match. The 256-module reachable production
graph, root-only source hygiene, 13 checker tests and order-sensitivity
regression pass. This remains a reduced-import replay, not a standard
Lake build. The topology import closure is still being recovered.
Density is unchanged.


### Concrete Ellentuck applications

The recovered import closure of RamseySpace.AbstractEllentuck and
RamseySpace.ApproximationProjection (1740 modules) finishes locally
with zero failed or blocked modules, using pinned sources and the
existing reduced-import Mathlib facades. Two local import-only repairs
were needed in this replay: Mathlib.Tactic.DeriveFintype explicitly
imports Lean.Elab.Deriving.Basic, and RamseySpace.Ellentuck explicitly
imports Mathlib.Topology.Basic. No proof edits or extra axioms were
introduced by these repairs; they are not changes to the upstream
repositories. ConcreteEllentuck compiles against the actual upstream
abstract theorem and approximation projection theorem. All five new
public declarations pass the exact transitive axiom audit in
local-concrete-ellentuck-axioms.txt. All 1160 linked blobs and unique
CheckCore commands match. The 257-module reachable production graph,
root-only source hygiene, 13 checker tests and order-sensitivity
regression pass. A standard full Lake build remains outstanding.
Density is unchanged.

The aggregate `BoringMilliken.lean` replay also finished: all 2044
modules in its recovered dependency closure compiled, with zero failed
or blocked modules. The complete `scripts/CheckCore.lean` report
(1833 axiom queries) passes `check_axiom_report.py` against that
aggregate build. This includes the prior declarations as well as the
new concrete Ellentuck applications; the distinction from a normal
Lake build is the local reduced-import setup described above.

Complete CheckCore report SHA256: `63cc2b6eb62f76db36bcf83aa5d3fa8a3537e46182b457214174327858208ff2`.

## Density progress (2026-12-29)

The four new density modules compile against the same recovered
pinned-source dependency closure. The aggregate replay checked 2048
modules (zero failed or blocked); the complete CheckCore audit now
contains 1849 axiom queries and passes, including all 16 new density
declarations. The direct density audit is archived as
`docs/local-density-progress-axioms.txt`: only the standard axioms
propext, Classical.choice and Quot.sound occur. The exact-source
manuscript linkage checker passes for 1176 declarations, as do the
module-graph and order-sensitivity checks and 13 checker tests.
Complete CheckCore report SHA256:
`10e195243a2c4c402f97eb55a32aebebaf2f314f2d16942143ce9dd92b067f25`.
No GitHub runner was used. This is still a local recovered
reduced-import replay, not an ordinary full Lake build.

## Actual density walks and prescription symmetry (2026-12-29)

The next six modules compile in the recovered pinned-source local
environment. The aggregate replay checked 2054 modules (zero failed
or blocked). The complete CheckCore audit now contains 1903 axiom
queries, including all 54 new declarations; the direct report is
`docs/local-density-walk-axioms.txt`. The axiom report checker, exact
source linkage for 1230 declarations, source hygiene for 267 Lean
files, module graph, order-sensitivity and the 13 checker tests all
pass. Complete report SHA256:
`283903084e2141322852375737e62a9267285d3bff4e1a4d9f9af27ed641a48b`.
This is the recovered reduced-import replay, not an ordinary full Lake
build. The remaining grid assumptions are explicit, not admitted proofs.

## Mixed-grid comparison and prescription counting (2026-12-29)

Five new project modules and the pinned Mathlib
`Mathlib.Data.Fintype.Perm` source compile in the recovered local
environment. The aggregate replay checked 2060 modules (zero failed
or blocked). The complete CheckCore audit now contains 1947 axiom
queries, including all 44 new declarations; the direct report is
`docs/local-density-grid-axioms.txt`. The axiom report checker, exact
source linkage for 1274 declarations, source hygiene for 272 Lean
files, module graph, order-sensitivity and the 13 checker tests all
pass. Complete report SHA256:
`0e4e8fd9578759fbb8ff66d84bfb119b5ce43fd925a4080b609fb980a8b2e112`.
This remains the recovered reduced-import replay, not an ordinary full
Lake build. The mixed-grid comparison is proved, but the assembly
with actual cone laws and the remaining density induction are open.

## Jensen, surjective projection and actual cone laws (2026-12-29)

Five new project modules compile in the recovered pinned-source local
environment. The aggregate replay checked 2065 modules (zero failed
or blocked). The complete CheckCore audit contains 1977 axiom queries,
including all 30 new declarations; the direct report is
`docs/local-density-cone-grid-axioms.txt`. The axiom report checker,
exact source linkage for 1304 declarations, source hygiene for 277 Lean
files, module graph, order-sensitivity and the 13 checker tests all pass.
Complete report SHA256:
`231d2386b89529fffdee73d48d2add1e2fbaef58dd8d52d275493784ebd6e8f2`.
This remains the recovered reduced-import replay, not an ordinary full
Lake build. The concrete Jensen bound, terminal potential, mixture and
surjective restriction are checked. Actual drift assembly and the
density cone induction and boring transfers are not yet proved.

## Generic mixed-grid assembly (2026-12-29)

Three new project modules compile in the recovered pinned-source local
environment. The aggregate replay checked 2068 modules (zero failed
or blocked). The complete CheckCore audit contains 1996 axiom queries,
including all 19 new declarations; the direct report is
`docs/local-density-mixed-grid-axioms.txt`. The axiom report checker,
exact source linkage for 1323 declarations, source hygiene for 280 Lean
files, module graph, order-sensitivity and the 13 checker tests all pass.
Complete report SHA256:
`a4b23b0ea02e304866857e4a6e31f95138ef0d26dd5e36d6b83eb5c3b9b3923f`.
This remains the recovered reduced-import replay, not an ordinary full
Lake build. The generic drift and uniform-mixture probability estimates
are checked. Elaboration of the final specialization to the actual
forest levels remains incomplete; no unfinished proof is included.

## Poset application, first checked layer (2026-12-29)

Nine new exported project modules compile in the recovered pinned-source
local environment. The aggregate replay checked 2077 modules (zero
failed or blocked). The complete CheckCore audit contains 2100 axiom
queries, including all 104 new named declarations, constructors not
counted separately; the direct report is
`docs/local-poset-application-axioms.txt`. The axiom report checker,
exact source linkage for 1427 declarations, project source hygiene for
289 Lean files, module graph, order-sensitivity and the 13 checker tests
all pass. Complete report SHA256:
`c6825a1ddc9ee1f1d4c15e82aa4c9dd13465493ad47c6b2fcaa704830e4fe454`.

This is the recovered reduced-import replay, not an ordinary full Lake
build. The actual universal-poset encoding is proved. The concrete
binary-level safety and word identities, local preservation, finite
envelope certificate, dense block covering and conditional big Ramsey
transfer are checked. The realization of the binary forest model, the
global strong-subtree embedding and envelope geometry, and the coding
scheme lift/factorization and final theorems remain open.

## Poset application, concrete binary geometry (2026-12-29)

Six additional exported project modules compile in the recovered
pinned-source local environment. Aggregate replay checked 2083 modules
(zero failed or blocked); CheckCore contains 2195 axiom queries and the
95 new declarations are also audited directly in
`docs/local-poset-geometry-axioms.txt`. Axiom report checks, exact source
linkage for 1522 declarations, project source hygiene for 295 Lean files,
module graph, order-sensitivity and the 13 checker tests all pass.
Complete report SHA256:
`8ca4d91753d5994b37dc8bd6213ee8ceb37c1058040ce377fa8592206299bca2`.

This remains a recovered reduced-import replay, not an ordinary full
Lake build. The concrete ordered binary forest exists and every actual
full scheme induces a poset order embedding without a supplied-model
hypothesis. Unequal-length words are included. Explicit correspondence
with the selected strong-product projection, its finite versions and
induced systems, the envelope cover, coding-scheme assembly and the
final application theorems remain open.

## Poset application, exact projections and finite transfer (2026-12-29)

Two additional exported project modules compile in the recovered
pinned-source local environment. Aggregate replay checked 2085 modules
(zero failed or blocked); CheckCore contains 2237 axiom queries and the
42 new declarations are also audited directly in
`docs/local-poset-projection-axioms.txt`. Axiom report checks, exact source
linkage for 1564 declarations, project source hygiene for 297 Lean files,
module graph, order-sensitivity and the 13 checker tests all pass.
Complete report SHA256:
`f3aa579ef6cc763864fbf5bf47cfe353dfdcee3c0e2b3f4b741e7e6813dfbaf0`.

This remains a recovered reduced-import replay, not an ordinary full
Lake build. The actual projection and finite-prefix representations are
now identified, including independence from ambient completions and
exact containment of ternary-word ranges. Arbitrary boring strong
products and intrinsic finite boring products induce order embeddings.
The final big Ramsey transfer uses the existing scheme Milliken theorem
and relative finite realization; its only remaining application-specific
hypothesis is the intrinsic bounded geometric envelope cover. Induced
system correspondence and the coding-tree theorem remain open.

## Poset application, geometric envelopes and finite big Ramsey degrees (2026-12-29)

Four additional exported project modules compile in the recovered
pinned-source local environment. Aggregate replay checked 2089 modules
(zero failed or blocked); CheckCore contains 2293 axiom queries and the
56 new declarations are also audited directly in
`docs/local-poset-envelope-axioms.txt`. Axiom report checks, exact source
linkage for 1620 declarations, project source hygiene for 301 Lean files,
module graph, order-sensitivity and the 13 checker tests all pass.
Complete report SHA256:
`4272399b143501eb31e379cc82c42afea11e06fc0e90b5110945435e42b3cdd8`.

This remains a recovered reduced-import replay, not an ordinary full
Lake build. The reusable scheme compression operation verifies both
relative order and retention of chosen routes. The bounded-envelope
construction follows the repeated columns at omitted levels and proves
coverage by the projected finite approximation of height exactly
`1+k+4^k`. The finite big Ramsey degree theorem for every countably
infinite universal partial order now follows without any envelope
hypothesis. The stronger induced-system correspondence and the separate
coding-tree Ramsey theorem remain to be formalized.


## Poset coding trees: exact retained-level map transport (2026-12-29)

The recovered pinned Lean environment compiled 2092 reachable modules
with zero failures or blocks. CheckCore has 2329 queries, including 36
new direct queries in `scripts/CheckPosetCodingAxioms.lean`. The latter
report is `docs/local-poset-coding-axioms.txt` (SHA-256
`d9184b229ff6832fc1441972d3593a2bda30ef06cebb310f4e32ec7c66706743`).
The exact-source manifest has 1656 directly audited entries; all 304
project proof modules are reachable and pass source-integrity checks.
The axiom-report checks and order-sensitivity regression pass, as do
the 13 report-checker tests. Only ordinary Lean axioms are recorded.

This is still a recovered reduced-import replay, not an ordinary full
Lake build. Generic gap-path sampling complements the existing lifting
construction. Arbitrary full maps on retained levels are equivalent
to full maps on the corresponding original intervals, with exact
endpoint indices; the coding block maps and their compressed basic
composition are proved. The recursive lifted scheme, its global
factorization, the coding-tree Ramsey theorem, and the stronger
induced-system correspondence remain pending.


## Poset coding-tree Ramsey theorem (2026-12-29)

The recovered pinned Lean environment compiled 2100 modules with zero
failures or blocks. CheckCore has 2428 queries, including 99 new direct
queries in `scripts/CheckPosetCodingRamseyAxioms.lean`. The latter
report is `docs/local-poset-coding-ramsey-axioms.txt` (SHA-256
`3d7143d0f15739c691de31920730774a1920ae179eaf1e698737b235016dd5b0`).
The exact-source manifest has 1755 directly audited entries and 312
project Lean modules. Only ordinary Lean axioms are recorded.
The source-integrity, module-graph, order-sensitivity and report-checker
regressions are checked locally.

This is still a recovered reduced-import replay, not an ordinary full
Lake build. The coding-tree Ramsey theorem is unconditional in the
concrete ordered binary forest, for colors of maps induced by finite
boring strong products, not their scheme presentations. The proof
includes the recursive unique lift, finite-prefix coherence, interval
regrouping, relative projection from range containment, exact
factorization, and universality of dense coding nodes. Full
identification of the transported boring extension systems and the
concrete density induction are separately pending.

## Concrete density grid amplification (2026-12-29)

The recovered pinned Lean replay compiled 2107 reachable modules with
zero failures or blocks. CheckCore has 2453 queries, including 25 new
direct queries in `scripts/CheckDensityAmplificationAxioms.lean`.
The corresponding report is `docs/local-density-amplification-axioms.txt`
(SHA-256 `823c76e5f75a5bafd25096b80cbe42015d16efcb203ae5391d9cf3ab49827218`).
The exact-source manifest has 1780 directly audited entries and 319
reachable project Lean files. The source hygiene, module graph,
order-sensitivity and 13 report-checker regression tests passed.
Only ordinary Lean axioms were recorded.

The actual forest grid drift, terminal telescoping, finite root average
and infinite dense-extensions lemma are now proved, as are supported
good-grid witnesses and the finite strong-correlation counting bound.
The proof of the complete density Halpern–Läuchli theorem still needs
the cone measure/gluing induction, branching arithmetic and density
transfers. This is a reduced-import replay, not an ordinary Lake build.

## Split-cone gluing and uniform finite density HL (2026-12-29)

The recovered pinned Lean replay compiled 2115 reachable modules with
zero failures or blocks. CheckCore has 2522 queries, including 69 new
direct queries in `scripts/CheckDensityConeGluingAxioms.lean`.
The corresponding report is `docs/local-density-cone-gluing-axioms.txt`
(SHA-256 `dbf4e41833e67195fc460346a85081ca3ad709658a73795321ab3908ac92b2a0`).
The exact-source manifest has 1849 directly audited entries and 327
reachable project Lean files. The source hygiene, module graph,
order-sensitivity and 13 report-checker regression tests passed.
Only ordinary Lean axioms were recorded.

Exact split-cone measure transport, inherited branching, synchronized
strong-subtree gluing and the qualitative uniform finite density
Halpern–Läuchli theorem at every finite height are proved. The
quantitative bound and the coherent infinite construction are
separately pending. This is a reduced-import replay, not an ordinary
Lake build.

## Quantitative uniform finite density HL (2026-12-29)

The recovered pinned Lean replay compiled 2144 reachable modules with
zero failures or blocks. CheckCore has 2547 queries, including 25 new
direct queries in `scripts/CheckDensityQuantitativeAxioms.lean`.
The corresponding report is `docs/local-density-quantitative-axioms.txt`
(SHA-256 `ffff78fce82d3b5bc1fc2389def1397adf63233e652aa4935d191dd645ea9833`).
The exact-source manifest has 1874 directly audited entries and 329
reachable project Lean files. The source hygiene, module graph,
order-sensitivity and 13 report-checker regression tests passed.
Only ordinary Lean axioms were recorded.

The full uniform finite theorem with the manuscript's numerical bound,
including the unary case, is proved. The coherent infinite construction
and density transfers are still pending. This is a reduced-import
replay, not an ordinary Lake build.

## Infinite density HL and strong correlation (2026-12-29)

The recovered pinned Lean replay compiled 2149 reachable modules with
zero failures or blocks. CheckCore has 2601 queries, including 54 new
direct queries in `scripts/CheckDensityInfiniteCorrelationAxioms.lean`.
The corresponding report is
`docs/local-density-infinite-correlation-axioms.txt`
(SHA-256 `1f45849f10cce33ad44dc7dc61909e95822b1d304f67791b511404e4122b6420`).
The exact-source manifest has 1928 directly audited entries and 334
reachable project Lean files. The source hygiene, module graph,
order-sensitivity and 13 report-checker regression tests passed.
Only ordinary Lean axioms were recorded.

The infinite density HL theorem and finite/infinite strong-correlation
corollaries are proved. The remaining density tasks are the last-level
corollary and independent boring and fat-density transfers. This is
a reduced-import replay, not an ordinary Lake build.

## Density on the prescribed last level (2026-12-29)

The recovered pinned Lean replay checked 2152 reachable modules with
zero failures or blocks. CheckCore has 2616 queries, including 15 new
direct queries in `scripts/CheckDensityLastLevelAxioms.lean`.
The corresponding report is `docs/local-density-last-level-axioms.txt`
(SHA-256 `2ef19cebe124134da8d59acc05e7d03fbf06e188a49d583ad385d4cdf5a08991`).
The exact-source manifest has 1943 directly audited entries;
337 production Lean files are reachable. The module graph, root-only
source hygiene, order-sensitivity and 13 checker regression tests passed.
Only ordinary Lean axioms were recorded. Full dependency-checkout
integrity cannot run without the regular pinned Git checkouts; this is
a recovered reduced-import replay, not an ordinary full Lake build.

The last-level corollary is proved at the exact finite density-HL
threshold. Independent boring and fat-density transfers remain.

## Independent boring density and one-level transfer (2026-12-29)

The recovered pinned Lean replay checked 2162 reachable modules with
zero failures or blocks. CheckCore has 2688 queries, including 72 new
direct queries in scripts/CheckIndependentDensityAxioms.lean. The
corresponding report is docs/local-independent-density-axioms.txt
(SHA-256 2ca02c5922f497af78d115a7a43b43fa6c6638e6566995bd71d3da68dc9e481d).
The exact-source manifest has 2015 directly audited entries;
347 production Lean files are reachable. Only ordinary Lean axioms
were recorded in the new report.

This is a recovered reduced-import replay, not an ordinary full Lake
build. The independent density corollary (all heights, last level)
and the infinite one-level scheme statement are proved; the finite
one-level scheme and protected strong-subtree cases remain.


## Finite schemes and protected arbitrary-cone density (2026-12-29)

The recovered pinned Lean replay checked 2167 reachable modules with
zero failures or blocks. CheckCore has 2727 queries, including 39 new
direct queries in scripts/CheckProtectedDensityAxioms.lean. The new
report is docs/local-protected-density-axioms.txt
(SHA-256 23943e8edfb8c921243b17d1631ba7f334aa2994031fb18d81a3b3b713889394).
The exact-source manifest has 2054 directly audited entries;
352 production Lean files are reachable. Only ordinary Lean axioms
occur in the new report.

This is a recovered reduced-import replay, not an ordinary full Lake
build. Both finite scheme cases and the protected arbitrary-cone
density refinements at all heights are checked, as is composition
into the original selected strong product. The separate correspondence
with every intrinsic strong one-step approximation and the complete
arbitrary-root extension tuple comparison remains to be assembled.

## Intrinsic strong one-step density and public CI (2026-12-29)

The recovered pinned Lean replay checked 2174 reachable modules with
zero failures or blocks. CheckCore has 2767 direct queries, including
40 new queries in scripts/CheckIntrinsicDensityAxioms.lean. The new
report is docs/local-intrinsic-density-axioms.txt
(SHA-256 63cf8fe505985438f628aeffd7e94af68217e3cbfa6a45d13d56a3fbd4bbd445).
The manifest has 2094 directly audited exact-source entries. The
new declarations depend only on ordinary Lean axioms.

The root-extension comparison, both endpoint-map/tuple directions,
the actual next-level containment at all heights and for the empty
prefix, and uniqueness of the finite approximation are checked. The
remaining representation work is realization over the fixed intrinsic
prefix and the original-forest finite-approximation crosswalk.

The first public full Lake run (52603458476) failed at unspaced
comparisons in SchemeAmalgamation and SchemeTailRebase: full Mathlib
interpreted the token `<m` as matroid notation. The comparisons in
these files and FiniteSchemeTail are now spaced. The recovered replay
is not a substitute for the full public CI run; the new commit must
pass the ordinary Lake gate before claiming release-grade verification.

## Exact strong one-step approximation density (2026-12-29)

The recovered pinned Lean replay checked 2180 reachable modules with
zero failures or blocks. CheckCore has 2817 direct queries, including
50 new queries in scripts/CheckStrongApproximationDensityAxioms.lean.
The report is docs/local-strong-approximation-density-axioms.txt
(SHA-256 5cad924cee51fa46c597cc784cabd745ff440b4afa497c2190cb9fa5bfe9fd0b).
The manifest has 2144 directly audited exact-source entries; all 365
production Lean files are reachable. Only ordinary Lean axioms occur
in these new declarations.

Both empty and nonempty prefix tuple-to-approximation equivalences,
finite and infinite density for actual approximation families, and
exact relative finite-carrier composition and containment are checked.
The remaining converse representation direction is reflection of
ambient finite boringness to the selected strong forest's induced
system (the general induced-system identification in the manuscript).
The stronger poset induced-system identification also remains separate.

The second public full Lake run (52606901802) was still in its strict
verification step at the local audit. Main pushes no longer cancel an
in-flight main audit, preserving its result and dependency cache.

## Exact induced strong space and binary safety (2026-12-29)

The recovered pinned Lean replay checked 2186 reachable modules with
zero failures or blocks. CheckCore has 2851 direct queries, including
17 new queries in scripts/CheckRelativeStrongEquivalenceAxioms.lean and
17 in scripts/CheckPosetInducedSafetyAxioms.lean. The corresponding
reports are docs/local-relative-strong-equivalence-axioms.txt
(SHA-256 62a1325540b44b052609ef2a9a779cab0cb33ed7f82a2457a8283d7fe60665d0)
and docs/local-poset-induced-safety-axioms.txt
(SHA-256 41a4e5bef2a2653f536545e264af9ee6d588ad6e3911e29dcd6dc50a54e26358).
The manifest has 2178 directly audited exact-source entries. The
new declarations depend only on ordinary Lean axioms.

The general relative boring approximation equivalence is checked
in both directions, for all finite heights and infinite points. The
poset's actual induced safety is identified on all partial
prescriptions with commuting child maps. The explicit composed
ternary word-map identity was checked in the following update.

The second and third public full Lake runs (52606901802 and
52609894011) both completed successfully, including the strict gate.
The current change was checked using recovered pinned local replay;
the new public Lake run is independent confirmation, not assumed green.


## Binary realization, word-map composition, and converse (2026-12-29)

The recovered pinned Lean replay checked 2190 reachable modules with
zero failures or blocks. CheckCore has 2885 direct queries, including
34 new queries in scripts/CheckPosetCompositionAxioms.lean.
The corresponding report is docs/local-poset-composition-axioms.txt
(SHA-256 b78fc9947f3c82d383faf711b6d745c8ffebd9cc413edf69dc426261cadaafdc).
The manifest has 2212 directly audited exact-source entries. All 375
production Lean modules are reachable, the project source hygiene and
order-sensitivity checks pass, and all 13 audit tests pass. No
nonstandard axioms occur in the audited declarations.

The exact geometric composition and factorization of ternary word
maps are verified at all finite heights and infinite height. The
previous public full Lake run (52613714231) also completed successfully.
The current change was checked using recovered pinned local replay;
its public Lake run is independent confirmation, not assumed green.


## Default strong-product uniqueness and full density example (2026-12-29)

The recovered pinned Lean replay checked 2192 reachable modules with
zero failures or blocks. CheckCore has 2911 direct queries, including
26 new queries in scripts/CheckFinalPartialMarksAxioms.lean. The new
report is docs/local-final-partial-marks-axioms.txt
(SHA-256 b24253af48ac38de801a18d1e04d447573616259914be10213f90f683651eaed).
All 2238 manuscript-linked declarations are directly audited against
their exact source blobs, all 377 production Lean modules are reachable,
source hygiene and order-sensitivity checks pass, and all 13 audit
tests pass. No nonstandard axioms occur in the audited declarations.

Default strong products are unique at finite and infinite height.
The concrete one-right binary example has exact red density one half
and no entirely red second frontier of a height-two boring strong
subtree. Both formerly partial manuscript marks can be replaced.

The previous public full Lake run (52617133411) completed successfully.
The current change was checked using recovered pinned local replay;
its public Lake run is independent confirmation, not assumed green.
