import BoringMilliken.DefaultStrongEvolution

namespace BoringMilliken.StrongEvolutionExample

noncomputable example {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels) : LevelEvolution :=
  O.strongEvolution B S levels hs hlevels

example {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels) (n : Nat)
    (f : Prescription ((O.strongEvolution B S levels hs hlevels).child n)) :
    ((O.strongEvolution B S levels hs hlevels).safety n).boring f ↔
      (B (levels n)).boring (f.liftSublevel (O.selectedSublevel S levels n)) :=
  O.strongEvolution_boring_iff B S levels hs hlevels n f

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (colour : U → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      ∀ n (i : Fin (E.width n)),
        colour (O.defaultStrongEvolutionNode B levels hlevels (n + 1)
          (E.target n i ((E.safety n).defaultChild i))) =
        colour (O.defaultStrongEvolutionNode B levels hlevels n i) :=
  O.exists_color_stable_defaultStrongEvolution B colour

end BoringMilliken.StrongEvolutionExample
