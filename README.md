# lean-boring-milliken

A reusable Lean 4 library for Halpern–Läuchli and Milliken theorems with
boring extensions, their topological Ellentuck versions, density results,
and applications to coding trees for partial orders.

The library builds on [lean-milliken](https://github.com/janhubicka/lean-milliken)
for the ambient tree and strong subtree geometry and
[lean-ramsey-space-todorcevic](https://github.com/janhubicka/lean-ramsey-space-todorcevic)
for abstract Ramsey spaces. It does not duplicate their definitions or
assume the new results as axioms.

## Install

Select the toolchain specified in `lean-toolchain` (Lean 4.35.0-rc3).
From a clean source checkout:

```sh
lake exe cache get
bash scripts/audit_all_axioms_local.sh
```

All dependencies, including Mathlib and its transitive packages, are pinned
in `lake-manifest.json`. Do not run `lake update` when reproducing a recorded
revision. For use as a Lake dependency, specify an immutable commit SHA.

## Public API

For a focused import, use one of the following modules. The umbrella
`import BoringMilliken` continues to expose all production declarations.
Existing direct imports and declaration names are preserved.

| Import | Purpose |
| --- | --- |
| `BoringMilliken.OrderedForests` | Construct ordered forests with independent root and child orders, define safe extensions and transport them along refinements |
| `BoringMilliken.RamseyTheorems` | Boring Halpern–Läuchli, Milliken for strong products and schemes, and both Ellentuck theorems |
| `BoringMilliken.DensityTheorems` | Finite and infinite weighted density; one-level extensions for independent boring systems |
| `BoringMilliken.PosetTheorems` | Coding-tree Ramsey and finite big Ramsey degrees of the universal partial order |

All four are ordinary imports of the implementation modules, not a second
set of incompatible definitions. Under the namespace `BoringMilliken`,
the main application-facing declarations are:

| Theorem or construction | Declaration |
| --- | --- |
| Ordered ambient forest | `Forest.orderedWithRootOrder` |
| Boring finite-colour Halpern–Läuchli | `OrderedForest.halpernLauchli`; `productStrong_positive` |
| Milliken for extension schemes | `OrderedForest.schemeMilliken_direct`, `schemeMilliken_relative` |
| Milliken for boring strong products | `OrderedForest.strongMilliken_finite`, `strongMilliken_global` |
| Ellentuck characterization | `OrderedForest.schemeEllentuck_characterization`, `strongEllentuck_characterization` |
| General random-walk density HL | `Density.finite_densityHL_explicit`, `Density.infinite_densityHL` |
| Quantitative one-step scheme density | `OrderedForest.SchemeDensityContext.finite`, `infinite` |
| Quantitative one-step strong density | `OrderedForest.strongApproximationDensity_finite`, `strongApproximationDensity_infinite` |
| Finite coding-tree Ramsey | `PosetWords.DenseCoding.finiteCodingTreeRamsey` |
| Finite big Ramsey degrees | `PosetWords.bigRamsey_universal`, `bigRamsey_allAmalgamation` |

For example, after importing `BoringMilliken.RamseyTheorems`, a positive-
dimensional ordered forest with an arbitrary boring system can use
`O.halpernLauchli B hd colour`. The finite-colour theorems permit
arbitrary dependent boring systems; the one-level density theorems
explicitly assume independence and bounded branching of the relevant
cone forests.

For one-step scheme density, construct an `O.SchemeDensityContext B n m`
from a compatible finite prefix, ambient scheme, common cut, independence
and positive dimension. Its `eventDensity V j` is the density of an
actual scheme event at selected tail level `j`. The finite and infinite
theorems require only this density and the context's `BranchingBound`.
The corresponding strong-subtree bounds are named
`StrongStepBranchingBound` and `StrongRootBranchingBound`.
Older, lower-level tuple interfaces remain available.

For the theorem statements, model correspondence and usage guide, see
the [maintained wiki sources](docs/wiki/Home.md) and the
[GitHub wiki](https://github.com/janhubicka/lean-boring-milliken/wiki).

See [the public API smoke tests](scripts/CheckPublicAPI.lean) for concrete
Lean signatures and [the manuscript correspondence](docs/manuscript-validation.md)
for individual source anchors.

## Verification and release

The strict gate compiles the library, runs examples and regression tests,
checks the dependency pins and all marker-linked declarations, and rejects
transitive proof axioms other than `propext`, `Classical.choice`, and
`Quot.sound`. The environment-level audit also inspects imported
declarations by their **originating module**, independently of the marker
list. GitHub CI archives the audit output at the exact revision.

Manuscript marks distinguish exact statements from statements formulated
through the ordered-forest interface; they do not claim a formalization
of every unmarked expository sentence. See [release audit](docs/release-audit.md)
for evidence, scope, and remaining pre-release checks. The earlier incremental
development notes are [archived here](docs/development-history.md).

## Licence

The project-owned Lean formalization and software scripts are licensed under
[Apache-2.0](LICENSE). Third-party dependencies retain their own notices and
licences.
