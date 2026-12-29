import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.FinCases

/-! # The regular all-amalgamation partial order

Words over the ordered alphabet L < X < R, read as the numbers 0, 1, 2.
The strict relation requires an L,R witness with compatible earlier letters.
We use total access with a fixed default only at indices known to be in range.
-/

namespace BoringMilliken.PosetWords

abbrev Letter := Fin 3
abbrev Bit := Fin 2
abbrev Word := List Letter
abbrev L : Letter := 0
abbrev X : Letter := 1
abbrev R : Letter := 2

def letter (w : Word) (i : Nat) : Letter := w.getD i L

/-- The lower (already witnessed) strict poset relation. -/
def Prec (u v : Word) : Prop :=
  ∃ i, i < u.length ∧ i < v.length ∧ letter u i = L ∧ letter v i = R ∧
    ∀ j, j < i → letter u j ≤ letter v j

/-- The upper relation, on equal-length words. -/
def Upper (u v : Word) : Prop :=
  u.length = v.length ∧ ∀ j, j < u.length → letter u j ≤ letter v j

theorem prec_irrefl (w : Word) : ¬ Prec w w := by
  rintro ⟨i, _, _, hL, hR, _⟩
  rw [hL] at hR
  contradiction

theorem prec_trans {u v w : Word} (huv : Prec u v) (hvw : Prec v w) : Prec u w := by
  obtain ⟨i, hiu, hiv, hiL, hiR, hi⟩ := huv
  obtain ⟨j, hjv, hjw, hjL, hjR, hj⟩ := hvw
  rcases Nat.lt_trichotomy i j with hij | heq | hji
  · have hwi : letter w i = R := by
      have h := hj i hij
      rw [hiR] at h
      apply Fin.ext
      have h' := (letter w i).isLt
      change 2 ≤ (letter w i).val at h
      change (letter w i).val = 2
      omega
    exact ⟨i, hiu, by omega, hiL, hwi,
      fun k hk => Fin.le_trans (hi k hk) (hj k (by omega))⟩
  · subst j
    rw [hiR] at hjL
    contradiction
  · have huj : letter u j = L := by
      have h := hi j hji
      rw [hjL] at h
      apply Fin.ext
      change (letter u j).val ≤ 0 at h
      change (letter u j).val = 0
      omega
    exact ⟨j, by omega, hjw, huj, hjR,
      fun k hk => Fin.le_trans (hi k (by omega)) (hj k hk)⟩

/-- The reflexive closure is a partial order, as in the manuscript. -/
def Preceq (u v : Word) : Prop := u = v ∨ Prec u v

theorem preceq_refl (u : Word) : Preceq u u := Or.inl rfl

theorem preceq_antisymm {u v : Word} (huv : Preceq u v) (hvu : Preceq v u) :
    u = v := by
  rcases huv with h | h
  · exact h
  rcases hvu with h' | h'
  · exact h'.symm
  · exact False.elim (prec_irrefl u (prec_trans h h'))

theorem preceq_trans {u v w : Word} (huv : Preceq u v) (hvw : Preceq v w) :
    Preceq u w := by
  rcases huv with h | h
  · subst v; exact hvw
  rcases hvw with h' | h'
  · subst w; exact Or.inr h
  · exact Or.inr (prec_trans h h')

/-- Wrapper avoids installing a conflicting order on the usual list type. -/
structure AllAmalgamation where
  word : Word

instance : PartialOrder AllAmalgamation where
  le a b := Preceq a.word b.word
  le_refl a := preceq_refl _
  le_trans _ _ _ := preceq_trans
  le_antisymm a b h₁ h₂ := by
    cases a; cases b
    congr
    exact preceq_antisymm h₁ h₂

/-- Lower and upper endpoints of the three nonempty binary intervals. -/
def lower (a : Letter) : Bit := if a = R then 1 else 0

def upper (a : Letter) : Bit := if a = L then 0 else 1

theorem endpoint_order (a : Letter) : lower a ≤ upper a := by
  fin_cases a <;> decide

theorem endpoints_injective (a b : Letter)
    (hl : lower a = lower b) (hu : upper a = upper b) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [lower, upper] <;> decide

theorem letter_le_iff (a b : Letter) :
    a ≤ b ↔ lower a ≤ lower b ∧ upper a ≤ upper b := by
  fin_cases a <;> fin_cases b <;> decide

theorem cross_le_iff (a b : Letter) :
    lower b ≤ upper a ↔ ¬ (a = L ∧ b = R) := by
  fin_cases a <;> fin_cases b <;> decide

theorem upper_prec_iff {u v : Word} (h : Upper u v) :
    Prec u v ↔ ∃ j, j < u.length ∧ ¬ lower (letter v j) ≤ upper (letter u j) := by
  constructor
  · rintro ⟨i, hi, _, hL, hR, _⟩
    refine ⟨i, hi, ?_⟩
    rw [hL, hR]
    decide
  · rintro ⟨i, hi, hbad⟩
    have hw : letter u i = L ∧ letter v i = R := by
      by_contra hn
      exact hbad ((cross_le_iff _ _).2 hn)
    exact ⟨i, hi, h.1 ▸ hi, hw.1, hw.2, fun j hj => h.2 j (by omega)⟩

end BoringMilliken.PosetWords
