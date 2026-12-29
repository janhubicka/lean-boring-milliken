<!-- managed by docs/wiki/Home.md -->

# Ramsey theory with boring extensions in Lean 4

This library accompanies *Milliken's theorem for trees with boring
extensions* by Jan Hubička, Matěj Konečný and Jakub Smolík. It formalizes
the finite-colour Ramsey and Ellentuck theorems for locally finite pruned
trees with dependent boring extensions, the quantitative density theorems
for independent systems, and applications to coding trees for partial
orders.

The reusable library is [lean-boring-milliken](https://github.com/janhubicka/lean-boring-milliken).
Tree geometry is imported from [lean-milliken](https://github.com/janhubicka/lean-milliken),
and the abstract topological Ramsey theory is imported from
[lean-ramsey-space-todorcevic](https://github.com/janhubicka/lean-ramsey-space-todorcevic).
The project-owned software is licensed under Apache-2.0.

## Guide

- [Using the library](Boring-Milliken-Using-the-library): imports, setup and examples.
- [Mathematical model](Boring-Milliken-Mathematical-model): ordered forests, extension systems and approximation spaces.
- [Theorem statements](Boring-Milliken-Theorem-statements): public endpoints for the Ramsey, Ellentuck, density and poset results.
- [Density guide](Boring-Milliken-Density-guide): random-walk density and protected approximation events.
- [Verification and manuscript correspondence](Boring-Milliken-Verification): exact revisions, audit scope and reproduction.

For an immutable citation, use the revision identified by the manuscript
rather than the moving `main` branch. The current proof source revision is
[410a5aed83568e53d04be8a75c054916c4c34069](https://github.com/janhubicka/lean-boring-milliken/tree/410a5aed83568e53d04be8a75c054916c4c34069).
This is a proof-source snapshot, not an assertion that a release tag has
already been issued.
