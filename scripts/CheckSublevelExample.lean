import BoringMilliken.SublevelConditioning
import BoringMilliken.Examples

/-! A non-independent example with free nodes on both sides of a fixed node.
It checks that restriction to a non-contiguous sublevel retains coupling with
the fixed boring prescription. -/

namespace BoringMilliken.SublevelExample

open Examples

def evenNodes : OrderedSublevel 2 4 where
  index i := ⟨2 * i.val, by have := i.isLt; omega⟩
  injective := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  lt_iff := by
    intro i j
    change 2 * i.val < 2 * j.val ↔ i.val < j.val
    omega

def fixedRight : Prescription (fun _ : Fin 4 => Bool) :=
  fun x => if x.val = 1 then some true else none

theorem fixedRight_boring : (oneRight 4).boring fixedRight := by
  intro x y hx hy
  have hx' : x.val = 1 := by
    by_cases h : x.val = 1
    · exact h
    · simp [fixedRight, h] at hx
  have hy' : y.val = 1 := by
    by_cases h : y.val = 1
    · exact h
    · simp [fixedRight, h] at hy
  exact Fin.ext (hx'.trans hy'.symm)

theorem fixedRight_disjoint : ∀ i, fixedRight (evenNodes.index i) = none := by
  intro i
  have hi := i.isLt
  have h : 2 * i.val ≠ 1 := by omega
  simp [fixedRight, evenNodes, h]

noncomputable def conditioned : OrderedSafety (fun _ : Fin 2 => Bool) :=
  (oneRight 4).conditionedSublevel evenNodes fixedRight fixedRight_boring fixedRight_disjoint

/-- A right choice at either selected node conflicts with the fixed middle
right choice. -/
theorem selected_right_forbidden (f : Prescription (fun _ : Fin 2 => Bool))
    (hf : conditioned.boring f) (i : Fin 2) (hi : f i = some true) : False := by
  have hglobal : (oneRight 4).boring (fixedRight.overlay (f.liftSublevel evenNodes)) := hf
  apply no_two_rights _ hglobal (x := evenNodes.index i) (y := 1)
  · intro h
    have hv := congrArg Fin.val h
    have hi' := i.isLt
    dsimp [evenNodes] at hv
    omega
  · simp [fixedRight_disjoint, hi]
  · simp [fixedRight]

end BoringMilliken.SublevelExample
