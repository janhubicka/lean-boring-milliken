# lean-boring-milliken

Reusable Lean 4 library for Milliken's theorem with boring extensions.
This is the first **locally checked proof layer**, not yet a formalization
of the entire manuscript. No GitHub Actions workflow is installed while
runner budget is unavailable.

## Build and verification

The project pins Lean 4.35.0-rc3, Mathlib, `lean-milliken`, and the same
`lean-ramsey-space-todorcevic` revision that Milliken uses. To reproduce:

```sh
lake update
lake exe cache get
bash scripts/audit_all_axioms_local.sh
```

The local gate checks dependency pins and source hygiene, module reachability,
a full build of the exported library, all manuscript-linked declaration names
and source blobs, and each transitive `#print axioms` result. Only `propext`,
`Classical.choice` and `Quot.sound` are accepted.

## Reusable interfaces

* `OrderedSafety`: dependent partial prescriptions on a finite ordered level;
  right-to-left total completion, original-prefix rule, preservation of
  prescriptions and leftmost completion.
* `Conditioning`: restriction and one-level conditioning by a fixed
  prescription, plus independent singleton insertion.
* `Paths`: finite sequences of ordered levels, completion of induced maps,
  preservation of prescribed paths, and the left-path property. The variables
  have different child types at each node, with no global branching bound.
* `Examples`: the at-most-one-right system is ordered-safe but not independent.
* `Density` and `InfiniteExtraction`: reusable weighted telescoping, averaging,
  and the finite-to-infinite density extraction lemma.
* `ProjectionCore`: abstract continuous-open projection transfer of the two
  Ramsey conclusions, using Mathlib's Baire category pullback theorems.

The `drafts/` directory contains **unverified** adapters to the existing
ambient-tree and abstract Ramsey-space APIs. Neither is imported by the
public root. The abstract projection transfer is checked, but the concrete
neighbourhood lift for full boring schemes is not yet formalized.

See [the manuscript crosswalk](docs/manuscript-validation.md) and
[the roadmap](docs/roadmap.md) for precise verification boundaries.
