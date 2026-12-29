<!-- managed by docs/wiki/Boring-Milliken-Using-the-library.md -->

# Using the library

## Install or use as a dependency

Use the Lean version in the repository's `lean-toolchain` (currently
Lean 4.35.0-rc3) and its committed `lake-manifest.json`.

```sh
lake exe cache get
lake build BoringMilliken
```

For a reproducible dependency, a Lake TOML configuration can point to
the immutable proof-source revision:

```toml
[[require]]
name = "boring-milliken"
git = "https://github.com/janhubicka/lean-boring-milliken"
rev = "410a5aed83568e53d04be8a75c054916c4c34069"
```

Use a compatible toolchain and dependency revisions; do not overwrite
the pinned manifest when reproducing an existing proof.

## Focused imports

| Module | Public subject area |
| --- | --- |
| `BoringMilliken.OrderedForests` | Ordered tree geometry, boring extension systems, refinements |
| `BoringMilliken.RamseyTheorems` | Finite-colour Halpern–Läuchli, both Milliken forms and Ellentuck |
| `BoringMilliken.DensityTheorems` | Quantitative and infinite density, one-step approximation density |
| `BoringMilliken.PosetTheorems` | Poset word embeddings, coding trees and big Ramsey degrees |

`import BoringMilliken` is the complete umbrella. The focused imports use
the same types and definitions, not duplicate implementations.

The following examples are also checked in
[`scripts/CheckPublicAPI.lean`](https://github.com/janhubicka/lean-boring-milliken/blob/410a5aed83568e53d04be8a75c054916c4c34069/scripts/CheckPublicAPI.lean).

```lean
import BoringMilliken.RamseyTheorems
open BoringMilliken RamseySpace

example {d : Nat} {T : Forest d} (O : OrderedForest T)
    (B : O.BoringSystem) (hd : 0 < d) :
    IsTopologicalRamseySpaceTextbook
      (S := O.schemeApproximationSystem B) :=
  O.schemeEllentuck B hd

example {d : Nat} {T : Forest d} (O : OrderedForest T)
    (B : O.BoringSystem) (hd : 0 < d) :
    IsEllentuckCharacterization
      (S := O.strongApproximationSystem B hd) :=
  O.strongEllentuck_characterization B hd
```

Use `#check` on qualified names to view implicit arguments and universe
levels; prefer the public entry points over private fusion auxiliaries
unless extending the proof itself.
