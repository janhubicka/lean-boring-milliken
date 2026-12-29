<!-- managed by docs/wiki/Boring-Milliken-Theorem-statements.md -->

# Theorem statements

All names below are in the namespace `BoringMilliken`. They refer to
the actual pruned-forest or word-tree models, not to assumed Ramsey
principles. The finite-colour results require positive finite dimension,
but **do not require independence of boring choices**.

| Manuscript result | Public endpoint and conclusion |
| --- | --- |
| Halpern–Läuchli for boring extensions | `OrderedForest.halpernLauchli`: a synchronized boring infinite strong product monochromatic on its actual boring level product, for any finite colour type. |
| Milliken for boring strong products | `OrderedForest.strongMilliken_global`: every finite boring approximation of the given height contained in the resulting infinite strong product has the same colour. `strongMilliken_finite` supplies a relative version. |
| Milliken for extension schemes | `OrderedForest.schemeMilliken_relative`: a finite colouring defined on the finite subschemes of a given infinite scheme is constant on all finite subschemes of a refinement. `schemeMilliken_direct` is the direct height-induction route. |
| Ellentuck for schemes | `OrderedForest.schemeEllentuck`; `schemeEllentuck_characterization` gives both equivalences. |
| Ellentuck for strong products | `OrderedForest.strongEllentuck`; `strongEllentuck_characterization` gives both equivalences. |
| Finite quantitative density HL | `Density.finite_densityHL_explicit`: for coordinate-wise branching bounds, positive height and density at most one, it suffices to have at least `densityHLBound b k ε` dense levels; each of the first `k` selected levels belongs to that set and is contained in the corresponding event. |
| Infinite density HL | `Density.infinite_densityHL`: an infinite synchronized strong product with all selected levels in an infinite dense set. |
| Strong correlation | `Density.forest_strong_correlation_finite`, `forest_strong_correlation_infinite`: exact density threshold and level count for the two-block correlation conclusion. |
| Density last-level version | `Density.finite_densityHL_last_level`. |
| Independent boring density | `OrderedForest.finite_ordered_independent_densityHL`, `infinite_ordered_independent_densityHL` and the last-level counterpart: the branching bounds apply to the good forest. |
| One-step scheme density | `OrderedForest.SchemeDensityContext.finite`, `finite_infinite_levels`, `infinite`: direct approximation events, exact selected levels and preserved prefix. |
| One-step strong density | `OrderedForest.strongApproximationDensity_finite`, `strongApproximationDensity_infinite` and the corresponding `strongRootApproximationDensity_*` at empty prefix. Relative carriers are transported by the checked induced-forest equivalences. |
| Failure without independence | `Examples.right_density_counterexample`: the actual binary forest with at most one right choice, red mass one half, and no all-red second frontier. |
| Big Ramsey degrees of the universal partial order | `PosetWords.bigRamsey_universal`: every countably infinite universal partial order has finite big Ramsey degrees, with an explicit finite bound from the bounded envelope. |
| Finite coding-tree Ramsey | `PosetWords.DenseCoding.finiteCodingTreeRamsey`: finite colouring of the actual finite coding-preserving word embeddings into a dense coding tree, followed by a coding-preserving infinite self-embedding whose image is monochromatic. |

## Application scope

The poset result uses the full ternary word tree represented by two
binary trees. It is not a claim about all aged embeddings in arbitrary
trees of realized types. `PosetWords.Envelope.boundedEnvelope` proves
the height bound `1 + k + 4^k` for a genuine relative finite scheme
containing the prescribed words. The coding-tree theorem uses
`DenseCoding` to choose blocks containing coding nodes, and the proof
includes exact finite/infinite word embedding factorization. The
universality conclusion for the dense coding nodes is
`DenseCoding.codingNodes_universal`.

Source and direct axiom reports for each manuscript link are indexed
in the [current manuscript anchor snapshot](https://github.com/janhubicka/lean-boring-milliken/blob/main/scripts/current_manuscript_anchors.json).
