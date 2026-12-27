# lean-boring-milliken

Reusable Lean 4 library for Milliken's theorem with boring extensions.
This is the first **locally checked proof layer**, not yet a formalization
of the entire manuscript. No GitHub Actions workflow is installed while
runner budget is unavailable.

## Build and verification

The project pins Lean 4.35.0-rc3, Mathlib, `lean-milliken`, and a newer `lean-ramsey-space-todorcevic` revision than Milliken’s own pin.
The full Milliken library has not yet been rebuilt against this newer revision. To reproduce:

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
* `Conditioning`, `ConditionedCompletion`, `SuffixConditioning`, and
  `SublevelConditioning`: fixed admissible prescriptions, joint completion
  on free coordinates, and induced ordered-safety systems on arbitrary
  order-preserving selections. The local gate checks a coupled example with
  free nodes on both sides of a fixed node.
* `Forest` and `ForestEnumeration`: a bridge to actual `Milliken.AmbientTree`
  nodes and edges. Coherent level enumerations are derived from the given
  root and local child orders; both the parent-block order and the child
  order within each block are preserved.
* `LevelEnumeration`: a reusable construction of coherent enumerations from
  any sequence of finite ordered child sets with unique parents.
* `LeftStabilization`: the single finite-vector infinite-pigeonhole step used
  in the base-case fusion (not the whole fusion).
* `Paths`: finite sequences of ordered levels, completion of induced maps,
  preservation of prescribed paths, and the left-path property. The variables
  have different child types at each node, with no global branching bound.
* `Examples`: the at-most-one-right system is ordered-safe but not independent.
* `Density` and `InfiniteExtraction`: reusable weighted telescoping, averaging,
  and the finite-to-infinite density extraction lemma.
* `ProjectionCore`: backwards-compatible re-export of the general projection
  transfer in `RamseySpace.NeighborhoodProjection`.

The approximation-system projection theorem is checked upstream and imported
directly. The concrete neighbourhood lift for full boring schemes and the
transport of boringness to induced cone systems are not yet formalized.

See [the manuscript crosswalk](docs/manuscript-validation.md) and
[the roadmap](docs/roadmap.md) for precise verification boundaries.
