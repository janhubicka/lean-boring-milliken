import BoringMilliken.PosetBinaryScheme

/-! # The poset embedding induced by a full scheme

The binary scheme's endpoint vectors uniquely decode to ternary words.
We use Mathlib's exact list/tuple equivalence to obtain a global map on
words. Its free-split and boring-gap laws instantiate the checked
word-embedding criterion.
-/

namespace BoringMilliken.PosetWords

open BinaryNode

theorem ofFn_snoc {n : Nat} (w : Fin n → Letter) (a : Letter) :
    List.ofFn (Fin.snoc w a) = snoc (List.ofFn w) a := by
  rw [List.ofFn_succ_last]
  simp [snoc]

theorem letter_ofFn {n : Nat} (w : Fin n → Letter) (j : Fin n) :
    letter (List.ofFn w) j.val = w j := by
  simp [letter, List.getD, j.isLt]

theorem upper_ofFn_iff {n : Nat} (u v : Fin n → Letter) :
    Upper (List.ofFn u) (List.ofFn v) ↔ ∀ j, u j ≤ v j := by
  constructor
  · intro h j
    have hj : j.val < (List.ofFn u).length := by simpa using j.isLt
    simpa only [letter_ofFn] using h.2 j.val hj
  · intro h
    refine ⟨by simp, ?_⟩
    intro j hj
    have hj' : j < n := by simpa using hj
    rw [← show (⟨j,hj'⟩ : Fin n).val = j from rfl, letter_ofFn, letter_ofFn]
    exact h ⟨j,hj'⟩

theorem noCross_ofFn_iff {n : Nat} (u v : Fin n → Letter) :
    NoCross (List.ofFn u) (List.ofFn v) ↔ ∀ j, ¬ (u j = L ∧ v j = R) := by
  constructor
  · intro h j
    have hj : j.val < (List.ofFn u).length := by simpa using j.isLt
    exact (cross_le_iff _ _).1 (by simpa only [letter_ofFn] using h j.val hj)
  · intro h j hj
    have hj' : j < n := by simpa using hj
    rw [← show (⟨j,hj'⟩ : Fin n).val = j from rfl, letter_ofFn, letter_ofFn]
    exact (cross_le_iff _ _).2 (h ⟨j,hj'⟩)

theorem noCross_snoc_iff {u v : Word} (h : u.length = v.length) (a b : Letter) :
    NoCross (snoc u a) (snoc v b) ↔ NoCross u v ∧ lower b ≤ upper a := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · intro j hj
      have hh := hc j (by simp; omega)
      rw [letter_snoc_old _ _ _ hj, letter_snoc_old _ _ _ (by omega)] at hh
      exact hh
    · have hh := hc u.length (by simp)
      rw [letter_snoc_last, h, letter_snoc_last] at hh
      exact hh
  · rintro ⟨hc, hab⟩ j hj
    rw [snoc_length] at hj
    by_cases hju : j < u.length
    · rw [letter_snoc_old _ _ _ hju, letter_snoc_old _ _ _ (by omega)]
      exact hc j hju
    · have he : j = u.length := by omega
      subst j
      rw [letter_snoc_last, h, letter_snoc_last]
      exact hab

/-- Prefix embeddings of both endpoints are exactly prefix embeddings of
the encoded ternary words. -/
theorem prefix_of_endpoint_prefixes {u v : Word}
    (hl : u.map lower <+: v.map lower) (hu : u.map upper <+: v.map upper) : u <+: v := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.map_cons, List.cons_prefix_cons] at hl hu
      exact List.cons_prefix_cons.mpr ⟨endpoints_injective a b hl.1 hu.1, ih hl.2 hu.2⟩

namespace BinaryScheme

variable (f : BinaryScheme)

/-- The selected ternary word corresponding to a source word. -/
noncomputable def image (w : Word) : Word :=
  let p := List.equivSigmaTuple w
  List.ofFn (f.wordImage p.2)

theorem image_ofFn {n : Nat} (w : Fin n → Letter) :
    f.image (List.ofFn w) = List.ofFn (f.wordImage w) := by
  have he : List.equivSigmaTuple (List.ofFn w) = (⟨n,w⟩ : Σ n, Fin n → Letter) :=
    List.equivSigmaTuple.apply_symm_apply ⟨n,w⟩
  unfold image
  rw [he]

theorem image_length (w : Word) : (f.image w).length = f.levels w.length := by
  simp [image, List.equivSigmaTuple]

theorem image_upper_iff {u v : Word} (h : u.length = v.length) :
    Upper (f.image u) (f.image v) ↔ Upper u v := by
  induction u using List.ofFnRec with
  | h n u =>
    induction v using List.ofFnRec with
    | h m v =>
      have he : n = m := by simpa using h
      subst m
      rw [image_ofFn, image_ofFn, upper_ofFn_iff, upper_ofFn_iff, f.wordImage_upper_iff]

theorem image_cross_iff {u v : Word} (h : u.length = v.length) :
    NoCross (f.image u) (f.image v) ↔ NoCross u v := by
  induction u using List.ofFnRec with
  | h n u =>
    induction v using List.ofFnRec with
    | h m v =>
      have he : n = m := by simpa using h
      subst m
      rw [image_ofFn, image_ofFn, noCross_ofFn_iff, noCross_ofFn_iff, f.wordImage_cross_iff]

theorem image_split_prefix (w : Word) (a : Letter) :
    snoc (f.image w) a <+: f.image (snoc w a) := by
  induction w using List.ofFnRec with
  | h n w =>
    rw [← ofFn_snoc, image_ofFn, image_ofFn, ← ofFn_snoc]
    apply prefix_of_endpoint_prefixes
    · simp only [List.map_ofFn]
      exact f.wordImage_append_lower_prefix w a
    · simp only [List.map_ofFn]
      exact f.wordImage_append_upper_prefix w a

/-- The selected word map satisfies all the local boring/free split laws
on the actual binary forest scheme. -/
noncomputable def boringWordMap : BoringWordMap where
  image := f.image
  levels := f.levels
  strictLevels := f.levels_strict
  length_image := f.image_length
  split_prefix := f.image_split_prefix
  upper_gap := by
    intro u v a b h hu
    have hi : (f.image u).length = (f.image v).length := by simp [f.image_length, h]
    obtain ⟨hi', hab⟩ := (upper_snoc_iff hi a b).1 hu
    exact (f.image_upper_iff (by simp [h])).2
      ((upper_snoc_iff h a b).2 ⟨(f.image_upper_iff h).1 hi', hab⟩)
  cross_gap := by
    intro u v a b h hc
    have hi : (f.image u).length = (f.image v).length := by simp [f.image_length, h]
    obtain ⟨hi', hab⟩ := (noCross_snoc_iff hi a b).1 hc
    exact (f.image_cross_iff (by simp [h])).2
      ((noCross_snoc_iff h a b).2 ⟨(f.image_cross_iff h).1 hi', hab⟩)

/-- Global embedding of the regular all-amalgamation poset induced by the
actual full scheme, with no supplied-model or word-map hypotheses. -/
noncomputable def orderEmbedding : AllAmalgamation ↪o AllAmalgamation :=
  f.boringWordMap.orderEmbedding

theorem image_prec_iff (u v : Word) : Prec (f.image u) (f.image v) ↔ Prec u v :=
  f.boringWordMap.image_prec_iff u v

end BinaryScheme
end BoringMilliken.PosetWords
