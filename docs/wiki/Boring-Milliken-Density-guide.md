<!-- managed by docs/wiki/Boring-Milliken-Density-guide.md -->

# Density guide

At every step, a walk chooses uniformly among the immediate successors
of its current node. `Density.walkWeight` is the resulting level law and
`Density.walkDensity` sums it over a finite event. This is not generally
the uniform measure on the nodes of a level: unequal branching makes
those measures different.

The quantitative finite theorem uses `Density.densityHLBound b k ε`
with heterogeneous coordinate bounds `b`, positive height `k` and
`0 < ε ≤ 1`. The bound includes the separate all-unary case. All retained
levels lie in the prescribed dense level set, and the finite strong
product appears as the first `k` levels of an actual infinite strong
forest; no density is asserted beyond that finite prefix.

## Independent boring systems

Ordinary finite-colour Ramsey theory permits dependent safe choices.
Density requires the additional singleton-characterization
`∀ j, (B j).Independent`. In this case the admissible root products
are precisely products of good nodes; `goodProductEquiv` is the actual
bijection. The density walk runs on the good trees, whose branching
may be bounded even when the ambient trees have unbounded branching.

## One-step scheme density

The public `OrderedForest.SchemeDensityContext` packages:

- a finite initial approximation and containing full scheme;
- the common cut and the compatible finite subscheme at depth `m`;
- independence and positive dimension.

For a context `C`, its `forest` is the selected good tail.
`C.readoutEquiv` identifies the disjoint union of good level products
with the actual one-step approximations below the given ambient scheme.
`C.readout_level` identifies the precise last level, not just a
surjective readout. Consequently `C.eventDensity V j` is the
push-forward walk density of an arbitrary set `V` of actual one-step
approximations at tail level `j`. There is no separate proof obligation
that a caller's tuple family reads out inside `V`.

Provide positive bounds `b` satisfying `C.BranchingBound b`, a dense
level set, and the requisite density assumption. Use `C.finite` with
the explicit bound, `C.finite_infinite_levels` for finite height on an
infinite dense set, or `C.infinite` for infinite height. They preserve
the first `m` maps and identify the selected levels in the original
tail. The lower-level tuple theorems remain available.

## One-step strong density

Use `strongStepDensity` for a nonempty prefix and `strongRootDensity`
for the empty prefix. The corresponding `strongStepEquiv` and
`strongRootEquiv` are bijections with actual approximation families.
The public aliases `StrongStepBranchingBound` and
`StrongRootBranchingBound` avoid spelling out the associated cone
forest. The strong density results on arbitrary containing strong
forests use the exact finite- and infinite-carrier composition
equivalences from the induced model.

The binary density counterexample demonstrates why independence,
unlike ordered safety alone, is needed.
