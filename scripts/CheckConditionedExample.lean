import BoringMilliken.Examples
import BoringMilliken.SuffixConditioning

/-! A genuinely coupled example: conditioning the first node to go right
forces the only allowed choice at the second node to be left. -/

namespace BoringMilliken.Examples

private def q : Prescription (fun _ : Fin (1 + 1) => Bool) :=
  Prescription.empty.insert 0 true

private theorem q_boring : (oneRight (1 + 1)).boring q := by
  intro x y hx hy
  have hx0 : x = 0 := by
    by_cases hn : x = 0
    · exact hn
    · have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin 2 => Bool)) 0 x true (Ne.symm hn)
      have hqx : q x = none := by simpa [q, Prescription.empty] using he
      rw [hqx] at hx
      cases hx
  have hy0 : y = 0 := by
    by_cases hn : y = 0
    · exact hn
    · have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin 2 => Bool)) 0 y true (Ne.symm hn)
      have hqy : q y = none := by simpa [q, Prescription.empty] using he
      rw [hqy] at hy
      cases hy
  rw [hx0, hy0]

private theorem q_disjoint : ∀ i : Fin 1, q (Fin.natAdd 1 i) = none := by
  intro i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst i
  change q 1 = none
  have h : (0 : Fin 2) ≠ 1 := by decide
  simpa [q, Prescription.empty] using
    (Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin 2 => Bool)) 0 1 true h)

private def S := (oneRight (1 + 1)).conditionedSuffix q q_boring q_disjoint

/-- The conditioned system has at least one full map, by ordered safety. -/
example : ∃ f, S.boring f ∧ f.Full := by
  exact ⟨S.complete Prescription.empty, S.complete_boring _ S.boring_empty, S.complete_full _⟩

/-- Conditioning on the first right choice forbids a second right choice. -/
example : ¬ S.boring ((Prescription.empty : Prescription (fun _ : Fin 1 => Bool)).insert 0 true) := by
  intro hf
  let f : Prescription (fun _ : Fin 1 => Bool) := Prescription.empty.insert 0 true
  have hf' : (oneRight 2).boring (q.overlay f.liftSuffix) := hf
  have h0 : (q.overlay f.liftSuffix) 0 = some true := by
    simp [q]
  let g : Prescription (fun _ : Fin 2 => Bool) := @Prescription.liftSuffix 1 1 (fun _ : Fin 2 => Bool) f
  have hgr : ∀ i : Fin 1, g (Fin.natAdd 1 i) = f i := by
    intro i
    exact @Prescription.liftSuffix_right 1 1 (fun _ : Fin 2 => Bool) f i
  have h1 : (q.overlay f.liftSuffix) 1 = some true := by
    change (q.overlay g) 1 = some true
    have hq1 : q 1 = none := q_disjoint 0
    rw [Prescription.overlay_none hq1]
    have he : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [he, hgr]
    simp [f]
  exact no_two_rights _ hf' (x := 0) (y := 1) (by decide) h0 h1

end BoringMilliken.Examples
