import BoringMilliken.PrunedAmbient

/-! # Independent extension systems in one tree

A long extension is allowed exactly when every edge it traverses is
individually allowed. This gives a downward-closed pruned kernel and the
default continuation needed to lift density witnesses. -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree

/-- Singleton admissibility with a default continuation at every node. -/
structure IndependentEdges (U : AmbientTree) where
  allowed : U → U → Prop
  has_allowed : ∀ x, ∃ y, x ⋖ y ∧ allowed x y

namespace IndependentEdges
variable {U : AmbientTree} (A : IndependentEdges U)

/-- Every edge between the start and the end is allowed. -/
def Segment (x z : U) : Prop :=
  x ≤ z ∧ ∀ a b, x ≤ a → a ⋖ b → b ≤ z → A.allowed a b

def Good (x : U) : Prop := A.Segment ⊥ x

theorem segment_refl (x : U) : A.Segment x x := by
  refine ⟨le_rfl,?_⟩
  intro a b hxa hab hbx
  exact False.elim (hab.lt.not_ge (hbx.trans hxa))

theorem segment_mono_end {x z w : U} (h : A.Segment x w) (hxz : x ≤ z) (hzw : z ≤ w) :
    A.Segment x z :=
  ⟨hxz,fun a b ha hab hb => h.2 a b ha hab (hb.trans hzw)⟩

theorem good_down {x z : U} (h : A.Good z) (hxz : x ≤ z) : A.Good x :=
  A.segment_mono_end h bot_le hxz

theorem segment_mono_start {x z w : U} (h : A.Segment x w) (hxz : x ≤ z) (hzw : z ≤ w) :
    A.Segment z w :=
  ⟨hzw,fun a b ha hab hb => h.2 a b (hxz.trans ha) hab hb⟩

theorem segment_append {x z w : U} (hxz : A.Segment x z)
    (hzw : z ⋖ w) (hw : A.allowed z w) : A.Segment x w := by
  refine ⟨hxz.1.trans hzw.le,?_⟩
  intro a b ha hab hb
  by_cases h : b ≤ z
  · exact hxz.2 a b ha hab h
  · have hzb : z ≤ b := (le_total_of_directed hzw.le hb).resolve_left h
    have he : b = w := by
      by_contra hn
      have hbw : b < w := lt_of_le_of_ne hb hn
      have hzb' : z < b := lt_of_le_of_ne hzb (fun he => h (le_of_eq he.symm))
      exact hzw.2 hzb' hbw
    subst b
    have ha' : a = z := (Order.pred_eq_of_covBy hab).symm.trans (Order.pred_eq_of_covBy hzw)
    simpa [ha'] using hw

theorem exists_segment (x : U) {n : ℕ} (h : U.level x ≤ n) :
    ∃ z, U.level z = n ∧ A.Segment x z := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨x,rfl,A.segment_refl x⟩
  | succ n _ ih =>
    obtain ⟨z,hz,hseg⟩ := ih
    obtain ⟨w,hzw,hw⟩ := A.has_allowed z
    exact ⟨w,(U.level_covBy hzw).trans (congrArg (·+1) hz),A.segment_append hseg hzw hw⟩

def kernel : PrunedKernel U where
  nodes := {x | A.Good x}
  root_mem := A.segment_refl _
  down h hz := A.good_down h hz
  child x hx := by
    obtain ⟨y,hxy,hy⟩ := A.has_allowed x
    exact ⟨y,A.segment_append hx hxy hy,hxy⟩

/-- If the end of a continuation is good, its segment beginning at an
ancestor is allowed, even when skipping arbitrarily many levels. -/
theorem good_segment {x z : U} (hz : A.Good z) (hxz : x ≤ z) :
    A.Segment x z := A.segment_mono_start hz bot_le hxz

end IndependentEdges
end BoringMilliken
