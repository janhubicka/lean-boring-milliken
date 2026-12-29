<!-- managed by docs/wiki/Boring-Milliken-Mathematical-model.md -->

# Mathematical model

The forest `T : Forest d` has finitely many coordinates, which are locally
finite pruned rooted trees. Level products are dependent products of the
actual nodes at a common level.

## Orders and boring extensions

`OrderedForest T` supplies finite level enumerations coherent with the
tree ancestor order. The order of the roots need not coincide with the
coordinate labels. `Forest.orderedWithRootOrder` builds an ordered forest
from the chosen root permutation and each parent's child order;
`orderedWithRootOrder_root` and `orderedWithRootOrder_child_order` verify
these orders.

At a fixed level, `OrderedSafety` represents a partial extension map as
an optional child in each node's dependent child type. It requires a
nonempty hereditary set of admissible prescriptions and a safe choice
at each missing node depending only on the earlier choices. This is
why completion may proceed from right to left without independence.
A longer boring map has boring restrictions at all intervening levels.

`O.BoringSystem` provides these rules at every level.
`O.BoringProductTuple B n` describes actual admissible root products.
The safe-completion and composition lemmas are separate from the
Ramsey proof; no additional colouring hypothesis is built into
`BoringSystem`.

## Schemes and strong products

A finite scheme `O.FiniteScheme B n` is a sequence of full boring
maps on the prescribed absolute levels; an infinite scheme is
`O.FullScheme B`. Height zero is explicitly supported internally
to make the approximation space total.

A scheme projects to a boring strong product. Actual infinite strong
products are `O.BoringStrongPoint B`; finite strong approximations
`O.BoringStrongApprox B n` have finite carriers with a boring infinite
realization. `IntrinsicFiniteStrongProduct.boring_approx` supplies the
bridge from intrinsic finite geometry to this approximation type.

The scheme order is implemented by containment of range restrictions.
The theorems `FullScheme.rangeSubscheme_iff_rawComposition` and the
finite counterpart show that this agrees with the omitted-level
composition definition in the manuscript, not merely a sufficient
refinement criterion.

The induced strong forest has its own boring system. The
`composeBoringApproxEquivContained` and
`composeBoringPointEquivContained` equivalences identify its finite
and infinite approximation spaces with the corresponding ambient
boring objects contained in the selected forest. These maps retain
the actual node carriers.

## Topological Ramsey spaces

`O.schemeApproximationSystem B` is the concrete full-scheme space,
with finite restriction equal to the initial sequence of maps.
`O.strongApproximationSystem B hd` is the strong-product space,
with restriction to the first finitely many levels.

The scheme A.1–A.4 and closedness are constructed rather than assumed.
The actual scheme-to-strong projection satisfies the exact finite
approximation, neighbourhood image and neighbourhood covering
conditions of the reusable abstract library. Thus the abstract
Ellentuck theorem gives both concrete spaces, including the
characterizations of Ramsey/Baire and Ramsey-null/meagre sets.

See [theorem statements](Boring-Milliken-Theorem-statements) for endpoints.
