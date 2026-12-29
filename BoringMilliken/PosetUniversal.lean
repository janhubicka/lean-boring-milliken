import BoringMilliken.PosetWords

/-! # Universality of the regular all-amalgamation poset

The two coordinates associated with an enumerated vertex are the two
monotone cuts in the manuscript. This construction needs neither
homogeneity nor any Ramsey hypothesis.
-/

namespace BoringMilliken.PosetWords

section Encoding
variable {A : Type*} [PartialOrder A]

noncomputable def lowerCut (a b : A) : Letter := by
  classical
  exact if a ≤ b then L else if b ≤ a then R else X

noncomputable def upperCut (a b : A) : Letter := by
  classical
  exact if b ≤ a then R else if a ≤ b then L else X

theorem lowerCut_mono {a c : A} (h : a ≤ c) (b : A) :
    lowerCut a b ≤ lowerCut c b := by
  classical
  unfold lowerCut
  by_cases hab : a ≤ b
  · simp [hab]
  · have hcb : ¬ c ≤ b := fun hcb => hab (le_trans h hcb)
    by_cases hba : b ≤ a
    · simp [hab, hcb, hba, le_trans hba h]
    · simp [hab, hcb, hba]; split <;> decide

theorem upperCut_mono {a c : A} (h : a ≤ c) (b : A) :
    upperCut a b ≤ upperCut c b := by
  classical
  unfold upperCut
  by_cases hba : b ≤ a
  · simp [hba, le_trans hba h]
  · by_cases hbc : b ≤ c
    · simp [hba, hbc]; split <;> decide
    · simp [hba, hbc]
      by_cases hcb : c ≤ b
      · simp [hcb, le_trans h hcb]
      · simp [hcb]; split <;> decide

theorem lowerCut_witness {a c b : A}
    (ha : lowerCut a b = L) (hc : lowerCut c b = R) : a < c := by
  classical
  by_cases hab : a ≤ b
  · by_cases hcb : c ≤ b
    · simp [lowerCut, hcb] at hc <;> contradiction
    · by_cases hbc : b ≤ c
      · exact lt_of_le_of_lt hab (lt_of_le_not_ge hbc hcb)
      · simp [lowerCut, hcb, hbc] at hc <;> contradiction
  · by_cases hba : b ≤ a <;> simp [lowerCut, hab, hba] at ha <;> contradiction

theorem upperCut_witness {a c b : A}
    (ha : upperCut a b = L) (hc : upperCut c b = R) : a < c := by
  classical
  by_cases hba : b ≤ a
  · simp [upperCut, hba] at ha <;> contradiction
  · by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact lt_of_lt_of_le (lt_of_le_not_ge hab hba) hbc
      · by_cases hcb : c ≤ b <;> simp [upperCut, hbc, hcb] at hc <;> contradiction
    · simp [upperCut, hba, hab] at ha <;> contradiction

/-- Even and odd coordinates are the two monotone cuts of the corresponding
reference vertex. The length agrees exactly with the written formula. -/
noncomputable def encode (p : Nat → A) (i : Nat) : Word :=
  List.ofFn (n := 2 * i + 2) fun j =>
    if j.val % 2 = 0 then lowerCut (p i) (p (j.val / 2))
    else upperCut (p i) (p (j.val / 2))

@[simp] theorem encode_length (p : Nat → A) (i : Nat) :
    (encode p i).length = 2 * i + 2 := by simp [encode]

theorem encode_letter (p : Nat → A) (i j : Nat) (hj : j < 2 * i + 2) :
    letter (encode p i) j =
      if j % 2 = 0 then lowerCut (p i) (p (j / 2))
      else upperCut (p i) (p (j / 2)) := by
  have hj' : j < (encode p i).length := by simpa using hj
  unfold letter
  rw [List.getD, List.getElem?_eq_getElem hj']
  simp only [Option.getD_some, encode, List.getElem_ofFn]

theorem encode_prec_iff (p : Nat → A) (i j : Nat) :
    Prec (encode p i) (encode p j) ↔ p i < p j := by
  constructor
  · rintro ⟨k, hki, hkj, hL, hR, _⟩
    rw [encode_length] at hki hkj
    rw [encode_letter p i k hki] at hL
    rw [encode_letter p j k hkj] at hR
    split at hL <;> rename_i hk
    · simp [hk] at hR
      exact lowerCut_witness hL hR
    · simp [hk] at hR
      exact upperCut_witness hL hR
  · intro hij
    classical
    have mono : ∀ k, k < 2*i+2 → k < 2*j+2 →
        letter (encode p i) k ≤ letter (encode p j) k := by
      intro k hki hkj
      rw [encode_letter p i k hki, encode_letter p j k hkj]
      split
      · exact lowerCut_mono (le_of_lt hij) _
      · exact upperCut_mono (le_of_lt hij) _
    by_cases h : i ≤ j
    · refine ⟨2*i, by simp, by simp; omega, ?_, ?_, ?_⟩
      · rw [encode_letter p i _ (by omega)]
        simp [lowerCut]
      · rw [encode_letter p j _ (by omega)]
        simp [lowerCut, not_le_of_gt hij, le_of_lt hij]
      · intro k hk
        exact mono k (by omega) (by omega)
    · have hdiv : (2*j+1)/2 = j := by omega
      have hmod : (2*j+1)%2 = 1 := by omega
      refine ⟨2*j+1, by simp; omega, by simp, ?_, ?_, ?_⟩
      · rw [encode_letter p i _ (by omega)]
        simp [hdiv, hmod, upperCut, not_le_of_gt hij, le_of_lt hij]
      · rw [encode_letter p j _ (by omega)]
        simp [hdiv, hmod, upperCut]
      · intro k hk
        exact mono k (by omega) (by omega)

theorem encode_injective (p : Nat → A) : Function.Injective (encode p) := by
  intro i j h
  have hl := congrArg List.length h
  simp at hl
  omega

/-- For an injective enumeration, the encoding preserves the reflexive
partial order, not merely its strict part. -/
theorem encode_preceq_iff (p : Nat → A) (hp : Function.Injective p) (i j : Nat) :
    Preceq (encode p i) (encode p j) ↔ p i ≤ p j := by
  constructor
  · rintro (heq | hlt)
    · have h := encode_injective p heq
      subst j
      exact le_refl _
    · exact le_of_lt ((encode_prec_iff p i j).1 hlt)
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · exact Or.inl (congrArg (encode p) (hp heq))
    · exact Or.inr ((encode_prec_iff p i j).2 hlt)

/-- Any partial order admitting a bijective enumeration embeds in the
regular all-amalgamation partial order. The encoding is explicit. -/
noncomputable def universalEmbedding (p : Nat ≃ A) : A ↪o AllAmalgamation where
  toFun a := ⟨encode p (p.symm a)⟩
  inj' a b h := by
    have he := congrArg AllAmalgamation.word h
    exact p.symm.injective (encode_injective p he)
  map_rel_iff' := by
    intro a b
    change Preceq (encode p (p.symm a)) (encode p (p.symm b)) ↔ a ≤ b
    simpa using encode_preceq_iff p p.injective (p.symm a) (p.symm b)

end Encoding
end BoringMilliken.PosetWords
