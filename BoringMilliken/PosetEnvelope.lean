import BoringMilliken.PosetWords
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! # Finite column certificates for poset envelopes

The bounded list of marked split levels does not depend on word lengths.
We retain level zero, each terminal level, and the first occurrence of
every column, including the absent-letter symbol. Geometric realization
by a strong subtree is a separate step.
-/

namespace BoringMilliken.PosetWords

namespace Envelope

abbrev Column (k : Nat) := Fin k → Option Letter

def column {k : Nat} (w : Fin k → Word) (j : Nat) : Column k :=
  fun i => (w i)[j]?

noncomputable def first {k : Nat} (w : Fin k → Word) (m : Nat) (c : Column k) : Nat := by
  classical
  exact if h : ∃ i, i < m ∧ column w i = c then Nat.find h else 0

noncomputable def marks {k : Nat} (w : Fin k → Word) (m : Nat) : Finset Nat := by
  classical
  exact insert 0 ((Finset.univ.image (fun i => (w i).length)) ∪
    (Finset.univ.image (first w m)))

theorem zero_marked {k : Nat} (w : Fin k → Word) (m : Nat) :
    0 ∈ marks w m := by
  classical
  simp [marks]

theorem terminal_marked {k : Nat} (w : Fin k → Word) (m : Nat) (i : Fin k) :
    (w i).length ∈ marks w m := by
  classical
  unfold marks
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem first_marked {k : Nat} (w : Fin k → Word) (m : Nat) (c : Column k) :
    first w m c ∈ marks w m := by
  classical
  unfold marks
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem marks_card {k : Nat} (w : Fin k → Word) (m : Nat) :
    (marks w m).card ≤ 1 + k + 4^k := by
  classical
  let s : Finset Nat := Finset.univ.image (fun i => (w i).length)
  let t : Finset Nat := Finset.univ.image (first w m)
  have hs : s.card ≤ k := by
    exact (Finset.card_image_le).trans (by simp)
  have ht : t.card ≤ 4^k := by
    refine (Finset.card_image_le).trans ?_
    simp
  change (insert 0 (s ∪ t)).card ≤ _
  have h₁ := Finset.card_insert_le 0 (s ∪ t)
  have h₂ := Finset.card_union_le s t
  omega

/-- A skipped free split repeats a column from a strictly earlier marked
level. All terminal levels have been retained, so the option entries also
record exactly which of the words are still present. -/
theorem skipped_column {k : Nat} (w : Fin k → Word) (m j : Nat)
    (hj : j < m) (hskip : j ∉ marks w m) :
    ∃ i, i ∈ marks w m ∧ i < j ∧ column w i = column w j := by
  classical
  have hex : ∃ i, i < m ∧ column w i = column w j := ⟨j, hj, rfl⟩
  have hfirst : first w m (column w j) = Nat.find hex := by simp [first, hex]
  have hi := first_marked w m (column w j)
  rw [hfirst] at hi
  have hle := Nat.find_min' hex ⟨hj, rfl⟩
  have hlt : Nat.find hex < j := lt_of_le_of_ne hle (fun he => hskip (he ▸ hi))
  exact ⟨Nat.find hex, hi, hlt, (Nat.find_spec hex).2⟩

/-- When a word continues past the skipped level, its repeated column
entry is a genuine letter, not the absent marker. -/
theorem skipped_letter {k : Nat} (w : Fin k → Word) (m j : Nat)
    (hj : j < m) (hskip : j ∉ marks w m) :
    ∃ i, i ∈ marks w m ∧ i < j ∧
      ∀ r : Fin k, j < (w r).length →
        letter (w r) i = letter (w r) j := by
  obtain ⟨i, hi, hij, heq⟩ := skipped_column w m j hj hskip
  refine ⟨i, hi, hij, ?_⟩
  intro r hr
  have hp := congrFun heq r
  exact congrArg (fun o => o.getD L) hp

end Envelope

end BoringMilliken.PosetWords
