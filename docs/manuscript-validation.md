# Manuscript validation (first local checkpoint)

| Manuscript item | Source | Status and exact boundary |
| --- | --- | --- |
| Boring extension system | `OrderedSafety.lean` | Relative: finite lexicographic level indexed by `Fin n`, dependent child types, hereditary and ordered-safe. |
| Completion | `OrderedSafety.lean`, `Paths.lean` | Relative/partial: basic completion kernel and arbitrary finite paths in an ordered-level representation, including preservation, left-before-domain, and the fact the completed maps remain boring. The actual forest adapter is pending. |
| Claim `branches` | `Conditioning.lean`, `ConditionedCompletion.lean`, `SuffixConditioning.lean` | Relative: after fixing any admissible earlier prefix, the one-level admissible maps on the later trees form an ordered-safety system, with a direct proof of joint free-coordinate completion. The concrete coherent-tree encoding, branch-diagonalization and coloring remain to be formalized. |
| At-most-one-right obstruction | `Examples.lean` | Partial: example is ordered-safe, not independent, and cannot have two distinct right choices. The two-level tree counterexample is not yet formalized. |
| Independence | `Conditioning.lean` | Relative: exact per-level singleton characterization and safe insertion. Full density corollary not proved. |
| Lemma `grid-amplification` | `Density.lean` | Partial: numerical telescoping conditional on the mixed-grid per-level difference bound; no grid probability estimate yet. |
| Lemma `dense-extensions` | `Density.lean`, `InfiniteExtraction.lean` | Partial finite average extraction; relative complete infinite implication under the finite-average hypothesis, with finite root families and zero for nonlater levels. |
| Lemma `ramsey-projection` (new abstract lemma) | `RamseySpace.ApproximationProjection` | Relative: the approximation-system formulation proves continuous openness, surjectivity and transfer of both Ramsey conclusions from the exact image and lift hypotheses. The geometric image and lift for boring schemes remain unverified. |
| Ordinary HL, Milliken, abstract Ellentuck | pinned existing libraries | Source inspected; complete upstream local replay unfinished; no new marker. |
| Boring HL, full extension scheme Milliken, strong-subtree Milliken and Ellentuck-space conclusions, density theorems | pending | No claim of verification. |

Use `scripts/manuscript_linked_declarations.json` to resolve marked source
identities. The script compares the exact source SHA and direct axiom audit.
The currently checked production library is imported by `BoringMilliken.lean`;
`drafts/` is deliberately not imported. The imported Mathlib revision and
upstream repository pins are recorded in `lake-manifest.json`.
