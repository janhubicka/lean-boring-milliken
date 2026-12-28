import BoringMilliken.StrongEvolution
import BoringMilliken.ParentDecoderUniqueness

/-! # Parent decoding for selected strong-tree levels

Every node on a positive selected level has a selected predecessor and is
reached by a unique ambient immediate child of that predecessor. -/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem castLevel_cancel {s t : Nat} (he : s = t) (z : Fin (O.width t)) :
    O.castLevel he (O.castLevel he.symm z) = z := by
  cases he
  rfl

private theorem castLevel_injective {s t : Nat} (he : s = t) :
    Function.Injective (O.castLevel he) := by
  cases he
  exact fun _ _ h => h

private theorem castLevel_enum {s t : Nat} (he : s = t) (z : Fin (O.width t)) :
    HEq (O.enum s (O.castLevel he.symm z)) (O.enum t z) := by
  cases he
  rfl

private theorem castLevel_ancestor {r s t : Nat} (he : s = t)
    (p : T.Level r) (z : Fin (O.width t))
    (h : T.Ancestor p (O.enum t z)) :
    T.Ancestor p (O.enum s (O.castLevel he.symm z)) := by
  cases he
  exact h

private theorem castLevel_selected {s t : Nat} (he : s = t) (z : Fin (O.width t))
    (hz : (O.enum t z).2.1 ∈ (S (O.enum t z).1).carrier) :
    (O.enum s (O.castLevel he.symm z)).2.1 ∈
      (S (O.enum s (O.castLevel he.symm z)).1).carrier := by
  cases he
  exact hz

/-- Every selected node after the first level is the target of an induced
edge from the preceding selected level. -/
theorem strongEvolution_target_surjective (n : Nat)
    (j : Fin ((O.strongEvolution B S levels hs hlevels).width (n + 1))) :
    ∃ (i : Fin ((O.strongEvolution B S levels hs hlevels).width n))
      (v : (O.strongEvolution B S levels hs hlevels).child n i),
      (O.strongEvolution B S levels hs hlevels).target n i v = j := by
  let e (k : Nat) := O.selectedSublevel S levels k
  let w := (e (n + 1)).index j
  let z := O.enum (levels (n + 1)) w
  have hz : z.2.1 ∈ (S z.1).carrier := O.selectedSublevel_mem S levels (n + 1) j
  have hzlevel : (T z.1).level z.2.1 = (S z.1).levels (n + 1) :=
    z.2.2.trans ((congrFun (hs z.1) (n + 1)).symm)
  obtain ⟨x, hx, hxlevel, hxz⟩ := (S z.1).predecessor_exists n z.2.1 hz hzlevel
  let p : T.Level (levels n) := ⟨z.1, ⟨x, hxlevel.trans (congrFun (hs z.1) n)⟩⟩
  let a := (O.enum (levels n)).symm p
  have ha : a ∈ O.selectedNodes S levels n := by
    apply (O.selectedNodes_mem S levels n a).2
    change (O.enum (levels n) ((O.enum (levels n)).symm p)).2.1 ∈
      (S (O.enum (levels n) ((O.enum (levels n)).symm p)).1).carrier
    rw [(O.enum (levels n)).apply_symm_apply]
    exact hx
  obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels n) a).2 ha
  have hi' : (e n).index i = a := hi
  have hpz : T.Ancestor (O.enum (levels n) ((e n).index i)) (O.enum (levels (n + 1)) w) := by
    rw [hi', (O.enum (levels n)).apply_symm_apply]
    exact ⟨rfl, hxz⟩
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let w' := O.castLevel hh.symm w
  have hanc : T.Ancestor (O.enum (levels n) ((e n).index i))
      (O.enum ((levels n + 1) + h) w') := O.castLevel_ancestor hh _ w hpz
  have hmem : (O.enum ((levels n + 1) + h) w').2.1 ∈
      (S (O.enum ((levels n + 1) + h) w').1).carrier := O.castLevel_selected S hh w hz
  obtain ⟨v, hv⟩ := O.strongChildIndex_surjective B S levels hs n h hh i w' hanc hmem
  refine ⟨i, v, ?_⟩
  apply (e (n + 1)).injective
  change (e (n + 1)).index (O.strongEvolutionTarget B S levels hs hlevels n i v) = w
  rw [O.strongEvolutionTarget_index B S levels hs hlevels n i v, hv]
  exact O.castLevel_cancel hh w

/-- Distinct immediate children of one selected node have distinct selected
successors. -/
theorem strongEvolution_target_child_injective (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :
    Function.Injective ((O.strongEvolution B S levels hs hlevels).target n i) := by
  intro a b hab
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have hcast : O.castLevel hh (O.strongChildIndex B S levels hs n h hh i a) =
      O.castLevel hh (O.strongChildIndex B S levels hs n h hh i b) := by
    calc
      _ = (O.selectedSublevel S levels (n + 1)).index
          (O.strongEvolutionTarget B S levels hs hlevels n i a) :=
        (O.strongEvolutionTarget_index B S levels hs hlevels n i a).symm
      _ = (O.selectedSublevel S levels (n + 1)).index
          (O.strongEvolutionTarget B S levels hs hlevels n i b) :=
        congrArg (O.selectedSublevel S levels (n + 1)).index hab
      _ = _ := O.strongEvolutionTarget_index B S levels hs hlevels n i b
  exact O.strongChildIndex_injective B S levels hs n h hh i (O.castLevel_injective hh hcast)

/-- Decode each selected successor into its preceding selected node and
its ambient immediate-child label. -/
noncomputable def strongEvolutionParentEdges :
    (O.strongEvolution B S levels hs hlevels).ParentEdges where
  parent n j := Classical.choose (O.strongEvolution_target_surjective B S levels hs hlevels n j)
  child n j := Classical.choose (Classical.choose_spec (O.strongEvolution_target_surjective B S levels hs hlevels n j))
  target_eq n j := Classical.choose_spec (Classical.choose_spec (O.strongEvolution_target_surjective B S levels hs hlevels n j))


/-- The selected evolution has only one parent-and-child decoder. -/
theorem strongEvolutionParentEdges_unique
    (D : (O.strongEvolution B S levels hs hlevels).ParentEdges) :
    D = O.strongEvolutionParentEdges B S levels hs hlevels := by
  exact LevelEvolution.ParentEdges.eq_of_child_target_injective D
    (O.strongEvolutionParentEdges B S levels hs hlevels)
    (O.strongEvolution_target_child_injective B S levels hs hlevels)

end OrderedForest
end BoringMilliken
