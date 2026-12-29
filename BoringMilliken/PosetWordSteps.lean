import BoringMilliken.PosetWords

/-! # Local preservation of poset comparisons

A free split reproduces the original letters; a boring skipped split
preserves the lower and upper relations. These results isolate the word
part of the strong-subtree embedding argument.
-/

namespace BoringMilliken.PosetWords

def snoc (w : Word) (a : Letter) : Word := w ++ [a]

@[simp] theorem snoc_length (w : Word) (a : Letter) :
    (snoc w a).length = w.length + 1 := by simp [snoc]

theorem letter_snoc_old (w : Word) (a : Letter) (j : Nat) (hj : j < w.length) :
    letter (snoc w a) j = letter w j := by
  simp only [letter, snoc, List.getD, List.getElem?_append_left hj]

@[simp] theorem letter_snoc_last (w : Word) (a : Letter) :
    letter (snoc w a) w.length = a := by
  simp [letter, snoc, List.getD, List.getElem?_append_right]

/-- At one free split, a new strict comparison is made exactly when the
previous upper relation permits it and the new letters are L,R. -/
theorem prec_snoc_iff {u v : Word} (h : u.length = v.length) (a b : Letter) :
    Prec (snoc u a) (snoc v b) ↔
      Prec u v ∨ (Upper u v ∧ a = L ∧ b = R) := by
  constructor
  · rintro ⟨i, hiu, hiv, hiL, hiR, hi⟩
    rw [snoc_length] at hiu hiv
    by_cases hil : i < u.length
    · left
      have hir : i < v.length := by omega
      refine ⟨i, hil, hir, ?_, ?_, ?_⟩
      · simpa [letter_snoc_old _ _ _ hil] using hiL
      · simpa [letter_snoc_old _ _ _ hir] using hiR
      · intro j hj
        have hju : j < u.length := by omega
        have hjv : j < v.length := by omega
        simpa [letter_snoc_old _ _ _ hju, letter_snoc_old _ _ _ hjv] using hi j hj
    · right
      have he : i = u.length := by omega
      subst i
      have hb : letter (snoc v b) u.length = b := by rw [h, letter_snoc_last]
      refine ⟨⟨h, ?_⟩, ?_, ?_⟩
      · intro j hj
        have hj' : j < v.length := by omega
        simpa [letter_snoc_old _ _ _ hj, letter_snoc_old _ _ _ hj'] using hi j hj
      · simpa using hiL
      · simpa [hb] using hiR
  · rintro (⟨i, hiu, hiv, hiL, hiR, hi⟩ | ⟨hu, ha, hb⟩)
    · refine ⟨i, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · rw [letter_snoc_old _ _ _ hiu, hiL]
      · rw [letter_snoc_old _ _ _ hiv, hiR]
      · intro j hj
        rw [letter_snoc_old _ _ _ (by omega), letter_snoc_old _ _ _ (by omega)]
        exact hi j hj
    · refine ⟨u.length, by simp, by simp; omega, ?_, ?_, ?_⟩
      · simpa using ha
      · rw [h, letter_snoc_last, hb]
      · intro j hj
        rw [letter_snoc_old _ _ _ hj, letter_snoc_old _ _ _ (by omega)]
        exact hu.2 j hj

theorem upper_snoc_iff {u v : Word} (h : u.length = v.length) (a b : Letter) :
    Upper (snoc u a) (snoc v b) ↔ Upper u v ∧ a ≤ b := by
  constructor
  · intro hn
    refine ⟨⟨h, ?_⟩, ?_⟩
    · intro j hj
      have h' := hn.2 j (by simp; omega)
      rw [letter_snoc_old _ _ _ hj, letter_snoc_old _ _ _ (by omega)] at h'
      exact h'
    · have h' := hn.2 u.length (by simp)
      rw [letter_snoc_last, h, letter_snoc_last] at h'
      exact h'
  · rintro ⟨hu, hab⟩
    refine ⟨by simp [h], ?_⟩
    intro j hj
    rw [snoc_length] at hj
    by_cases hju : j < u.length
    · rw [letter_snoc_old _ _ _ hju, letter_snoc_old _ _ _ (by omega)]
      exact hu.2 j hju
    · have he : j = u.length := by omega
      subst j
      rw [letter_snoc_last, h, letter_snoc_last]
      exact hab

/-- Absence of L,R in every coordinate, the cross-endpoint inequality. -/
def NoCross (u v : Word) : Prop :=
  ∀ j, j < u.length → lower (letter v j) ≤ upper (letter u j)

theorem upper_noCross_iff {u v : Word} (h : Upper u v) :
    NoCross u v ↔ ¬ Prec u v := by
  classical
  rw [upper_prec_iff h]
  simp [NoCross]

/-- The two relevant hypotheses of a boring extension are precisely the
preservation of the upper relation and of the cross-endpoint comparison.
These imply preservation and reflection of the strict partial order. -/
theorem boring_snoc {u v : Word} (h : u.length = v.length) (a b : Letter)
    (hupper : Upper u v → a ≤ b)
    (hcross : NoCross u v → lower b ≤ upper a) :
    (Upper (snoc u a) (snoc v b) ↔ Upper u v) ∧
      (Prec (snoc u a) (snoc v b) ↔ Prec u v) := by
  refine ⟨?_, ?_⟩
  · rw [upper_snoc_iff h]
    exact ⟨And.left, fun hu => ⟨hu, hupper hu⟩⟩
  · rw [prec_snoc_iff h]
    constructor
    · rintro (hp | ⟨hu, ha, hb⟩)
      · exact hp
      · by_contra hn
        have hc := hcross ((upper_noCross_iff hu).2 hn)
        rw [ha, hb] at hc
        exact (by decide : ¬ lower R ≤ upper L) hc
    · exact Or.inl

/-- If two pairs of words have the same upper and lower relations, then
reproducing the same pair of letters preserves this agreement. -/
theorem free_split {u v u' v' : Word}
    (h : u.length = v.length) (h' : u'.length = v'.length)
    (hup : Upper u v ↔ Upper u' v') (hp : Prec u v ↔ Prec u' v')
    (a b : Letter) :
    (Upper (snoc u a) (snoc v b) ↔ Upper (snoc u' a) (snoc v' b)) ∧
      (Prec (snoc u a) (snoc v b) ↔ Prec (snoc u' a) (snoc v' b)) := by
  rw [upper_snoc_iff h, upper_snoc_iff h', prec_snoc_iff h, prec_snoc_iff h', hup, hp]
  exact ⟨Iff.rfl, Iff.rfl⟩

end BoringMilliken.PosetWords
