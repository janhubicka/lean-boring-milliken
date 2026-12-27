import BoringMilliken.RequirementFusion
import RamseySpace.Closed

/-! A concrete nontrivial use: successive refinements turn on specified bits
while preserving the protected prefix. -/
namespace BoringMilliken.RequirementExample

abbrev Point := Nat → Bool
abbrev S : RamseySpace.ApproximationSystem where
  Point := Point
  Approx n := Fin n → Bool
  le X Y := ∀ i, Y i = true → X i = true
  le_refl := by intro X i h; exact h
  le_trans := by intro X Y Z hXY hYZ i h; exact hXY i (hYZ i h)
  approx n X := fun i => X i
  approx_surjective := by
    intro n a
    refine ⟨fun i => if h : i < n then a ⟨i, h⟩ else false, ?_⟩
    funext i
    simp
  empty := fun i => Fin.elim0 i
  approx_zero := by intro X; funext i; exact Fin.elim0 i
  separated := by
    intro X Y h
    funext i
    have he := congrFun (h (i + 1)) ⟨i, by omega⟩
    exact he
  coherent := by
    intro X Y n he m hm
    funext i
    exact congrFun he ⟨i.val, by omega⟩

def plan : RequirementPlan S Nat where
  holds i X := X i = true
  requirements d _ := {d}
  hereditary := by intro i A B h he; exact h i he
  refine_one := by
    intro d Y i hi Z hZ
    have hid : i = d := by simpa using hi
    subst i
    refine ⟨fun j => if j = d then true else Z j, ?_, ?_⟩
    · constructor
      · intro j hj
        by_cases h : j = d <;> simp [h, hj]
      · funext j
        have h : j.val ≠ d := by have := j.isLt; omega
        simp [h]
    · simp

/-- A fusion limit is the union of the increasing sets of true bits. -/
theorem fusionComplete : RamseySpace.FusionComplete S := by
  classical
  refine ⟨?_⟩
  intro n0 Y hY
  let X : Point := fun i => if ∃ j, Y j i = true then true else false
  refine ⟨X, ?_⟩
  intro k
  constructor
  · intro i hi
    have hex : ∃ j, Y j i = true := ⟨k, hi⟩
    simp [X, hex]
  · funext i
    change X i.val = Y k i.val
    by_cases hk : Y k i.val = true
    · have hex : ∃ j, Y j i.val = true := ⟨k, hk⟩
      simp [X, hex, hk]
    · have hnone : ¬ ∃ j, Y j i.val = true := by
        rintro ⟨j, hj⟩
        apply hk
        rcases le_total j k with hjk | hkj
        · exact S.fusion_le hY hjk i.val hj
        · have he := S.fusion_approx_eq hY hkj (m := n0 + k) (by omega)
          have hv := congrFun he i
          exact hv.symm.trans hj
      simp [X, hnone]
      cases hbit : Y k i.val <;> simp_all

/-- Fusion is applicable to this plan: every bit at and after the protected
level is turned on, while the initial segment remains fixed. -/
theorem set_tail (d : Nat) (Y : Point) :
    ∃ X, X ∈ S.levelNeighborhood d Y ∧ ∀ i, d ≤ i → X i = true := by
  obtain ⟨X, hXY, h⟩ := plan.fuse fusionComplete d Y
  refine ⟨X, hXY, ?_⟩
  intro i hi
  have hz : d + (i - d) = i := by omega
  have hr := h (i - d) i
  apply hr
  simp [plan, hz]

end BoringMilliken.RequirementExample
