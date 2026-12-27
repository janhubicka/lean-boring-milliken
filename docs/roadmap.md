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
`IntrinsicFiniteApprox`, and the ancestor and boundary APIs. Do not fork
these definitions. Ordinary unconstrained endpoints include
`Milliken.GeneralTree.generalProductHL_unconditional`,
`generalMilliken_unconditional`, and `milliken1979_general_unconditional`.
The latter colours realized finite approximations (its intrinsic finite
completion equivalence is still an explicitly documented upstream boundary).
These theorems do not establish the ordered-safe versions merely by
restricting to admissible maps.

`RamseySpace.ApproximationSystem`, `Finitization`, `AbstractRamseySpace`,
`abstractEllentuck_textbook`, and `finiteApproximationColouring` are the
right shared APIs. Mathlib gives `BaireMeasurableSet.preimage` and
`IsMeagre.preimage_of_isOpenMap`; both are already used directly by the
checked projection core. Once `drafts/Projection.lean` is checked against
the pinned full API, the generic projection interface can be moved to
`lean-ramsey-space-todorcevic` without changes to existing declarations.
Then re-pin this library and any other downstream consumers. The dependency
build was interrupted after several modules because its umbrella Mathlib
imports take minutes per module; no claim of a new exact-head verification
of the upstream theorems is made here.

## Proof obligations, in order

1. Finish `drafts/Forest.lean`, transport the enumerated `LevelEvolution`
   to finite products of actual `AmbientTree`s using `levelSet_finite` and
   coherent lexicographic enumerations. Prove the induced-system laws on
   cone families, thinned levels, and boring strong product subtrees.
2. Define long extension maps, boring tuples and strong product subtrees
   using actual child cones, not just embeddings. Connect their induced
   partial basic maps to `Paths`. Prove refinement and dense transfer.
3. Formalize `SD₁`, `SD_d → DS_d → SS_d`, stabilization and branch
   diagonalization, and the dimension induction. Reuse prior fusion and
   heterogeneous HL geometry where the statements match, not its Ramsey
   conclusion as a black box. This is the main new combinatorial obligation.
4. Define full schemes and subscheme composition, check the projection
   and lifting theorem including finite/infinite realizability, and the
   exact depth/tail equations. Prove A.1–A.4 plus closedness with the
   existing RamseySpace API. Then apply abstract Ellentuck and the
   projection transfer; the finite Ramsey consequences follow from the
   existing generic finite-approximation colouring lemma.
5. For density, formalize the weighted random-walk distributions and
   mixed grids, Jensen/AM–GM and coverage fractions. Connect their
   per-level potential difference to the checked telescoping lemma,
   count pairs along branches, and connect the finite average directly
   to `infinite_extensions_of_finite_average`. Verify the recursive
   quantitative bound, independent-system lifting, and density A.4.

Treat every new marker as partial until theorem fidelity, actual kernel
checking and the transitive axiom whitelist have been established. The
first manuscript part must receive only author TODOs and validation marks.
