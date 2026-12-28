import BoringMilliken.DefaultStrongTree
import BoringMilliken.StrongSuccessors

/-! # Boring boundary maps of a default strong tree -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- Regard the default tree as a synchronized one-coordinate vector. -/
noncomputable def defaultStrongVector (levels : Nat → Nat) (hlevels : StrictMono levels) :
    ∀ i, Milliken.GeneralTree.StrongSubtree ((singletonForest U) i) :=
  fun _ => O.defaultStrongTree B levels hlevels

theorem defaultStrongVector_levels (levels : Nat → Nat) (hlevels : StrictMono levels) :
    ∀ i, (O.defaultStrongVector B levels hlevels i).levels = levels := by
  intro i
  rfl

/-- The default endpoint of every immediate-child boundary node belongs to
the selected next level of the actual default strong tree. -/
theorem defaultStrongTree_boundary_default_mem (levels : Nat → Nat)
    (hlevels : StrictMono levels) (n : Nat)
    (a : Fin (O.width (levels n + 1)))
    (ha : O.strongBoundary B (O.defaultStrongVector B levels hlevels) levels n a) :
    let h := levels (n + 1) - (levels n + 1)
    (O.enum ((levels n + 1) + h)
      (((O.toLevelEvolution B).tail (levels n + 1)).defaultPath a h)).2.1 ∈
        (O.defaultStrongTree B levels hlevels).carrier := by
  let S := O.defaultStrongVector B levels hlevels
  let E := O.toLevelEvolution B
  obtain ⟨i, v, rfl⟩ := ha
  let p := (O.selectedSublevel S levels n).index i
  let x := (O.enum (levels n) p).2.1
  have hxmem : x ∈ (O.defaultStrongTree B levels hlevels).carrier := by
    exact O.selectedSublevel_mem S levels n i
  have hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n :=
    ⟨hxmem, (O.enum (levels n) p).2.2⟩
  have hchosen := O.defaultStrongTree_next_mem B levels hlevels n x hx v.1 v.2
  let a := (E.tail (levels n)).target 0 p v
  have htarget := O.target_node B (levels n) p v
  change O.enum (levels n + 1) a = (singletonForest U).nextNode (O.enum (levels n) p) v at htarget
  have hend := O.defaultNode_enum B (levels n + 1) a (levels (n + 1) - (levels n + 1))
  rw [htarget] at hend
  change O.defaultNode B (levels n + 1) v.1 _ (levels (n + 1) - (levels n + 1)) = _ at hend
  change (O.enum ((levels n + 1) + (levels (n + 1) - (levels n + 1)))
    ((E.tail (levels n + 1)).defaultPath a (levels (n + 1) - (levels n + 1)))).2.1 ∈
      (O.defaultStrongTree B levels hlevels).carrier
  rw [← hend]
  exact hchosen.1

/-- The complete boundary map of a default strong tree is boring. -/
theorem defaultStrongTree_boundary_boring (levels : Nat → Nat)
    (hlevels : StrictMono levels) (n : Nat) :
    let h := levels (n + 1) - (levels n + 1)
    let hh : (levels n + 1) + h = levels (n + 1) :=
      Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))
    (O.strongBoundaryMap B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) n h hh).Boring B := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let h := levels (n + 1) - (levels n + 1)
  let hh : (levels n + 1) + h = levels (n + 1) :=
    Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))
  let F := O.strongBoundaryMap B S levels hs n h hh
  let P := (((O.toLevelEvolution B).tail (levels n + 1)).defaultPathFamily)
  have hagree : ∀ a z, F.endpoint a = some z → P.node a h = z := by
    intro a z haz
    have hactive : F.active a := by
      intro hn
      rw [haz] at hn
      cases hn
    have hab := (O.strongBoundaryMap_active B S levels hs n h hh a).1 hactive
    have hm := O.defaultStrongTree_boundary_default_mem B levels hlevels n a hab
    have hr := (O.shiftedEdges B (levels n + 1)).root_node P a h
    have hanc := O.shifted_root_ancestor B (levels n + 1) h (P.node a h)
    rw [hr] at hanc
    exact O.strongBoundaryMap_unique B S levels hs n h hh a z (P.node a h) haz hanc hm
  exact (F.boring_iff_paths B P hagree).2
    (((O.toLevelEvolution B).tail (levels n + 1)).defaultPathFamily_boring F.active h)

end OrderedForest
end BoringMilliken
