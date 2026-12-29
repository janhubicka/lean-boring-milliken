# Release audit — 29 December 2026

This is an adversarial release checkpoint, not a release tag or a claim that
every line of the manuscript is individually formalized.

## Mathematical API and scope

| Result | Main source-facing endpoint | Audit focus |
| --- | --- | --- |
| Forest and ordered extension system | `Forest.orderedWithRootOrder`, `OrderedForest.BoringSystem` | Actual locally finite pruned ambient trees, independent root and coordinate orders, and finite ordered hereditary prescriptions. |
| Halpern–Läuchli | `OrderedForest.halpernLauchli` | Positive dimension, arbitrary finite colour types and dependent boring systems. No independent-edges assumption. |
| Milliken for schemes | `OrderedForest.schemeMilliken_relative`, `schemeMilliken_direct` | Local coloured subschemes; direct combinatorial proof is distinct from the topological corollary. |
| Milliken for strong products | `OrderedForest.strongMilliken_global`, `strongMilliken_finite` | Carrier containment of actual finite approximations, not just colour agreement on a chosen infinite witness. |
| Ellentuck | `OrderedForest.schemeEllentuck_characterization`, `strongEllentuck_characterization` | Both Ramsey/Baire and Ramsey-null/meagre directions. The scheme axioms and closedness are constructed, and the strong-space result uses the exact neighbourhood projection. |
| Weighted density | `Density.finite_densityHL_explicit`, `infinite_densityHL` | Pruned variable branching, heterogeneous bounds, normalized random-walk density and selected levels in the dense level set. The all-unary case is handled separately. |
| Independent density | `OrderedForest.finite_ordered_independent_densityHL`, `infinite_ordered_independent_densityHL` | Branching bounded on the good forest, not necessarily on the entire ambient forest. |
| One-step density | `SchemeDensityContext.finite`, `SchemeDensityContext.infinite`, `strongApproximationDensity_finite`, `strongApproximationDensity_infinite` | Independence, positive density, appropriate finite or infinite dense level sets and protected prefix. Both scheme and strong density use the explicit bijections with actual one-step approximations; the empty prefix has its own endpoints. |
| Dependent density obstruction | `Examples.right_density_counterexample` | Actual binary forest, half random-walk mass, no all-red second frontier; not merely a finite abstract safety example. |
| Poset applications | `PosetWords.DenseCoding.finiteCodingTreeRamsey`, `PosetWords.bigRamsey_universal` | Actual finite coding-preserving embeddings; bounded envelope, word-map factorization, and finite degrees for a countably infinite universal partial order. |

The abstract Ellentuck theorem used in the paper explicitly employs
non-strict initial segments, matching both the implementation and the
printed book (Todorčević, pp. 93–94). The stronger proper-prefix variant
is an optional sufficient criterion, not a requirement of the book.
The upstream library also exposes the full two-sorted theorem with
Tychonoff closedness; its weaker finitization omits the reflexivity and
transitivity assumptions that the book actually makes (pp. 70–71).
No manuscript statement needs its hypotheses strengthened on that account.

## Machine-checked evidence

- The previous exact manuscript revision uses 293 anchor occurrences,
  including the two upstream links: 141 verified and 152 relative, no
  partial. The new snapshot checker verified every source blob, line,
  theorem name and matching direct axiom report. It discovered one missing
  direct check for `OrderedForest`, which was added. The historical
  crosswalk now has 2,239 exact directly audited declarations. Its status
  labels describe historical development and are no longer treated as
  current manuscript statuses.
- The full source graph has 381 production modules reachable from
  `BoringMilliken.lean`. The source hygiene check and 13 parser regression
  tests pass.
- Local recovered-Lean replay compiled the 2,196-module import closure.
  The main direct audit has 2,912 queries and the separate abstract
  Ellentuck audit has three. All passed, permitting only the three
  standard Lean axioms.
- The independent environment audit checked 10,186 declarations from
  BoringMilliken modules, 389 from the imported RamseySpace modules and
  641 from imported Milliken modules. It found no unexpected axioms or
  unsafe declarations in that environment. The upstream RamseySpace
  standalone audit separately covers all 1,116 declarations of its
  complete umbrella.
- Local execution used the recovered pinned Lean toolchain and a
  reduced-import Mathlib dependency environment with explicit recovery
  import adjustments. It is not a standard clean Lake build, nor does the
  declaration audit verify unimported dependency modules. A public
  independent clean-build pass at the release revision remains required.

## Public library structure and remaining work

The four focused domain entry points preserve the existing paths, names,
and definitions; new use can avoid importing unrelated subjects. The
positive-dimension Halpern–Läuchli entry point avoids an artificial
successor-indexed dimension. The old incremental README and validation
narrative have been archived rather than deleted. The manifest now pins
the upstream Ramsey-space release-audit revision.

### Final API pass

The protected scheme-density context packages the ambient scheme, compatible
finite prefix and common cut. `readoutEquiv` identifies the disjoint union
of selected good level products with the actual one-step extension space;
`readout_level` identifies its exact last level. Consequently
`eventDensity` measures an event of actual approximations without a
user-supplied tuple event or readout premise. The finite quantitative,
finite on infinite levels and infinite conclusions retain their original
bounds and protected-prefix guarantees. The strong density API already
uses finite approximation events; named strong-prefix and empty-prefix
branching bounds avoid spelling out the cone forest.

The reconciled manuscript snapshot, after the final marker-only review,
has 296 anchors (176 verified, 120 relative, including two upstream
links, no partial). Every anchor has a
matching direct axiom query and a checked exact source blob. The patch
applies to the supplied manuscript without whitespace errors; the
manuscript itself is not checked into the formalization repository.

The local recovered build now checks 2,198 modules (383 production modules
in this library), 2,936 named core axiom queries and the three abstract
Ellentuck queries. The environment audit checks 10,464 BoringMilliken,
389 RamseySpace and 641 Milliken declarations, with no unexpected axioms
or unsafe declarations. The current upstream RamseySpace clean workflow
at `cbe9de967d2b7e404fa9b1e37c5b6d0b941e4474` passed. The locally
recovered dependencies do not constitute a clean Git/Lake checkout and
cannot pass the dependency-HEAD check; independent clean CI remains the
release gate.

Remaining release checks:

1. Verify both clean, pinned Lake CI workflows at the final immutable
   revisions and replay downstream integrations with the chosen dependency
   pins. Do not tag until these are green.
2. Retain the relative markers for representation transports, in particular
   the relative strong approximation space. The finite coding-tree theorem
   quantifies over actual coding-preserving finite word embeddings; the
   envelope theorem gives the stated height bound with a genuine
   finite subscheme of the original scheme. The scheme-density readout
   correspondence is now an explicit equivalence. A named axiom report
   alone does not establish correspondence to prose.
3. Confirm the software citation author list (collective contributor credit
   in CITATION.cff pending approval), select stable release tags, and update
   manuscript URLs only after the release revisions are fixed.

Licence: Apache-2.0 for project-owned formalization and software.
