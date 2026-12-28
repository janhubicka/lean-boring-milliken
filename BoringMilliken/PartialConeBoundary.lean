import BoringMilliken.BoringConeRefinementBoundary
import BoringMilliken.PartialConeVectorRefinement

/-! # Default boundaries in the first component

For the partial-cone refinement, the free cones avoid the distinguished
component. If that component is first at the roots, all its nodes are to
the left of the active free boundaries at every level.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1000000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)

include B in
/-- Nodes in the first component precede all nodes in the other trees. -/
theorem firstComponent_before_other
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (k : Nat) (x y : Fin (O.width k)) (hx : (O.enum k x).1 = c) (hy : (O.enum k y).1 ≠ c) : x < y := by
  let D := O.parentEdges B
  let a := O.rootIndexEquiv.symm c
  have ha : (O.enum 0 a).1 = c := O.rootIndexEquiv.apply_symm_apply c
  have hrootx : D.root k x = a := O.root_eq_of_component B k a x (ha.trans hx.symm)
  have hne : D.root k y ≠ a := by
    intro he
    have hc := O.root_component B k y
    change (O.enum 0 (D.root k y)).1 = (O.enum k y).1 at hc
    rw [he, ha] at hc
    exact hy hc.symm
  have hlt : D.root k x < D.root k y := by rw [hrootx]; exact hfirst _ hne
  by_contra hn
  have hle : y ≤ x := by omega
  have hm := D.root_mono k hle
  omega

/-- Each selected free-cone node belongs to a non-distinguished component. -/
theorem partialCone_freeIndex_other_component (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)).width k)) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    (O.enum (n + k) ((F.index k).index i)).1 ≠ c := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let F := D.rootSetFreeCones roots
  have hz : (F.index k).index i ∈ D.rootSetNodes roots k :=
    (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) _).1 ⟨i, rfl⟩
  obtain ⟨x, hx⟩ := (O.partialConeNodes_iff B c n base k ((F.index k).index i)).1 hz
  have hc : (O.enum (n + k) ((F.index k).index i)).1 = c.succAbove x.1.1 := by
    rw [← hx]
    rfl
  dsimp only
  intro he
  exact Fin.succAbove_ne c x.1.1 (hc.symm.trans he)

private theorem cast_fin_inverse {a b : Nat} (h : a = b) (x : Fin a) :
    Fin.cast h.symm (Fin.cast h x) = x := by
  cases h
  rfl

variable (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

/-- Every selected tail boundary in the first component follows the
original default path in the graft. -/
theorem partialConeRefinement_tail_boundary_default
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (m : Nat) (hm : n ≤ m)
    (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
    (b : Fin (O.width (n + (levels (m - n) + 1)))) (hab : HEq a b)
    (hcomponent : (O.enum (n + (levels (m - n) + 1)) b).1 = c)
    (ha : O.strongBoundary B
      (O.boringConeRefinement B n ((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base))
        (O.partialConeModel B c n base) S levels hs hl hS) (ProtectedInitialLevels.levels n levels) m a) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    ∃ w, (O.strongBoundaryMap B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS) m
      (strongGap (ProtectedInitialLevels.levels n levels) m)
      (strongGap_eq (ProtectedInitialLevels.levels n levels) (ProtectedInitialLevels.levels_strictMono n levels hl) m)).endpoint a = some w ∧
      HEq w ((((O.toLevelEvolution B).tail n).tail (levels (m - n) + 1)).defaultPath b (strongGap levels (m - n))) := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let k := levels (m - n) + 1
  apply O.boringConeRefinement_tail_boundary_default B n F M S levels hs hl hS m hm a b hab ha
  intro z hz
  let hw := O.allLevelFreeSelection_width B n F k
  let i := Fin.cast hw z
  have hi := O.allLevelFreeSelection_index B n F k i
  change ((O.allLevelFreeSelection B n F).index k).index (Fin.cast hw.symm (Fin.cast hw z)) = _ at hi
  rw [cast_fin_inverse hw z] at hi
  rw [hi]
  exact O.firstComponent_before_other B c hfirst (n + k) b ((F.index k).index i) hcomponent
    (O.partialCone_freeIndex_other_component B c n base k i)

end OrderedForest
end BoringMilliken
