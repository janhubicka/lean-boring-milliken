import BoringMilliken.PosetWordSteps
import Mathlib.Data.List.Infix

/-! # From boring gaps to global poset embeddings

The proof works at the word level and is independent of the particular
realizer of the strong subtree. A gap is controlled by comparability of
the two endpoints, so no induction through individual skipped levels is
needed. The global argument also treats words of different lengths.
-/

namespace BoringMilliken.PosetWords

theorem prefix_letter {u v : Word} (h : u <+: v) (j : Nat) (hj : j < u.length) :
    letter u j = letter v j := by
  obtain ⟨s, rfl⟩ := h
  simp only [letter, List.getD, List.getElem?_append_left hj]

theorem prec_prefix_mono {u v u' v' : Word} (hu : u <+: u') (hv : v <+: v') :
    Prec u v → Prec u' v' := by
  rintro ⟨i, hiu, hiv, hL, hR, hprior⟩
  refine ⟨i, lt_of_lt_of_le hiu hu.length_le, lt_of_lt_of_le hiv hv.length_le, ?_, ?_, ?_⟩
  · rw [← prefix_letter hu i hiu, hL]
  · rw [← prefix_letter hv i hiv, hR]
  · intro j hj
    rw [← prefix_letter hu j (by omega), ← prefix_letter hv j (by omega)]
    exact hprior j hj

/-- Extending the longer word cannot affect a witness whose index must
already occur in the shorter word. -/
theorem prec_prefix_right_iff {u v v' : Word} (hv : v <+: v') (h : u.length ≤ v.length) :
    Prec u v' ↔ Prec u v := by
  constructor
  · rintro ⟨i, hiu, _, hL, hR, hp⟩
    have hiv : i < v.length := by omega
    refine ⟨i, hiu, hiv, hL, ?_, ?_⟩
    · rw [prefix_letter hv i hiv, hR]
    · intro j hj
      rw [prefix_letter hv j (by omega)]
      exact hp j hj
  · exact prec_prefix_mono (List.prefix_refl _) hv

theorem prec_prefix_left_iff {u u' v : Word} (hu : u <+: u') (h : v.length ≤ u.length) :
    Prec u' v ↔ Prec u v := by
  constructor
  · rintro ⟨i, _, hiv, hL, hR, hp⟩
    have hiu : i < u.length := by omega
    refine ⟨i, hiu, hiv, ?_, hR, ?_⟩
    · rw [prefix_letter hu i hiu, hL]
    · intro j hj
      rw [prefix_letter hu j (by omega)]
      exact hp j hj
  · exact prec_prefix_mono hu (List.prefix_refl _)

/-- A long boring gap preserves the lower relation whenever it preserves
the cross-endpoint inequality. Upper reflection follows from prefixing;
upper preservation is an independent monotonicity condition. -/
theorem boring_gap {u v u' v' : Word}
    (h : u.length = v.length) (_h' : u'.length = v'.length)
    (hu : u <+: u') (hv : v <+: v')
    (hupper : Upper u v → Upper u' v')
    (hcross : NoCross u v → NoCross u' v') :
    (Upper u' v' ↔ Upper u v) ∧ (Prec u' v' ↔ Prec u v) := by
  refine ⟨⟨?_, hupper⟩, ⟨?_, prec_prefix_mono hu hv⟩⟩
  · intro hup
    refine ⟨h, fun j hj => ?_⟩
    have hjv : j < v.length := by omega
    rw [prefix_letter hu j hj, prefix_letter hv j hjv]
    exact hup.2 j (lt_of_lt_of_le hj hu.length_le)
  · rintro ⟨i, hiu, hiv, hL, hR, hp⟩
    by_cases hi : i < u.length
    · have hiv' : i < v.length := by omega
      refine ⟨i, hi, hiv', ?_, ?_, ?_⟩
      · rw [prefix_letter hu i hi, hL]
      · rw [prefix_letter hv i hiv', hR]
      · intro j hj
        rw [prefix_letter hu j (by omega), prefix_letter hv j (by omega)]
        exact hp j hj
    · have hup : Upper u v := by
        refine ⟨h, ?_⟩
        intro j hj
        rw [prefix_letter hu j hj, prefix_letter hv j (by omega)]
        exact hp j (by omega)
      by_contra hn
      have hc := hcross ((upper_noCross_iff hup).2 hn) i hiu
      rw [hL, hR] at hc
      exact (by decide : ¬ lower R ≤ upper L) hc

/-- A word map satisfying the two exact local conditions in the manuscript:
the free split reproduces the source letter, and the following boring gap
preserves the two relevant comparisons. No global embedding property is
required as data. -/
structure BoringWordMap where
  image : Word → Word
  levels : Nat → Nat
  strictLevels : StrictMono levels
  length_image : ∀ w, (image w).length = levels w.length
  split_prefix : ∀ w a, snoc (image w) a <+: image (snoc w a)
  upper_gap : ∀ u v a b, u.length = v.length →
    Upper (snoc (image u) a) (snoc (image v) b) →
      Upper (image (snoc u a)) (image (snoc v b))
  cross_gap : ∀ u v a b, u.length = v.length →
    NoCross (snoc (image u) a) (snoc (image v) b) →
      NoCross (image (snoc u a)) (image (snoc v b))

namespace BoringWordMap

variable (F : BoringWordMap)

theorem image_prefix {u v : Word} (h : u <+: v) : F.image u <+: F.image v := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    rw [← List.append_assoc]
    exact ih.trans ((List.prefix_append _ [a]).trans (F.split_prefix (u ++ s) a))

/-- The selected coordinates recover every source letter. -/
theorem image_letter (w : Word) (j : Nat) (hj : j < w.length) :
    letter (F.image w) (F.levels j) = letter w j := by
  let p := w.take j
  have hp : p.length = j := by simp [p, Nat.min_eq_left (Nat.le_of_lt hj)]
  let a := letter w j
  have ha : a = w[j] := by simp [a, letter, List.getD, List.getElem?_eq_getElem hj]
  have hpre : snoc p a <+: w := by
    rw [ha]
    change w.take j ++ [w[j]] <+: w
    rw [← List.concat_eq_append, List.take_concat_get hj]
    exact List.take_prefix _ _
  have hs := (F.split_prefix p a).trans (F.image_prefix hpre)
  have he : (F.image p).length = F.levels j := by rw [F.length_image, hp]
  have hl := prefix_letter hs (F.image p).length (by simp)
  rw [letter_snoc_last, he] at hl
  exact hl.symm

theorem image_injective : Function.Injective F.image := by
  intro u v h
  have hlen : u.length = v.length := by
    apply F.strictLevels.injective
    rw [← F.length_image u, ← F.length_image v, h]
  apply List.ext_getElem hlen
  intro j hu hv
  have hl := F.image_letter u j hu
  have hr := F.image_letter v j hv
  rw [h] at hl
  have he := hl.symm.trans hr
  simpa [letter, List.getD, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv] using he

/-- Induction only over *selected* levels: the free split and the entire
following gap each preserve agreement of the two relations. -/
theorem equal_length_relations (u v : Word) (h : u.length = v.length) :
    (Upper (F.image u) (F.image v) ↔ Upper u v) ∧
      (Prec (F.image u) (F.image v) ↔ Prec u v) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    exact ⟨⟨fun _ => ⟨rfl, by simp⟩, fun _ => ⟨rfl, fun _ _ => le_rfl⟩⟩,
      ⟨fun hn => False.elim (prec_irrefl _ hn), fun hn => False.elim (prec_irrefl _ hn)⟩⟩
  | append_singleton u a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at h
    | append_singleton v b _ =>
      change (snoc u a).length = (snoc v b).length at h
      rw [snoc_length, snoc_length] at h
      have hv : u.length = v.length := by omega
      have him : (F.image u).length = (F.image v).length := by simp [F.length_image, hv]
      have hfree := free_split him hv (ih v hv).1 (ih v hv).2 a b
      have h₁ : (snoc (F.image u) a).length = (snoc (F.image v) b).length := by simp [him]
      have h₂ : (F.image (snoc u a)).length = (F.image (snoc v b)).length := by
        simp [F.length_image, hv]
      have hg := boring_gap h₁ h₂ (F.split_prefix _ _) (F.split_prefix _ _)
        (F.upper_gap u v a b hv) (F.cross_gap u v a b hv)
      exact ⟨hg.1.trans hfree.1, hg.2.trans hfree.2⟩

/-- Different word lengths are handled by passing to the prefix of the
longer word at the shorter selected level. -/
theorem image_prec_iff (u v : Word) : Prec (F.image u) (F.image v) ↔ Prec u v := by
  by_cases h : u.length ≤ v.length
  · let w := v.take u.length
    have hw : w.length = u.length := by simp [w, Nat.min_eq_left h]
    have hpre : w <+: v := List.take_prefix _ _
    have him : (F.image u).length = (F.image w).length := by simp [F.length_image, hw]
    exact (prec_prefix_right_iff (F.image_prefix hpre) him.le).trans
      ((F.equal_length_relations u w hw.symm).2.trans
        (prec_prefix_right_iff hpre hw.ge).symm)
  · have h' : v.length ≤ u.length := by omega
    let w := u.take v.length
    have hw : w.length = v.length := by simp [w, Nat.min_eq_left h']
    have hpre : w <+: u := List.take_prefix _ _
    have him : (F.image v).length = (F.image w).length := by simp [F.length_image, hw]
    exact (prec_prefix_left_iff (F.image_prefix hpre) him.le).trans
      ((F.equal_length_relations w v hw).2.trans
        (prec_prefix_left_iff hpre hw.ge).symm)

/-- The global embedding of the universal partial order obtained from
the local boring/free split laws. -/
def orderEmbedding : AllAmalgamation ↪o AllAmalgamation where
  toFun w := ⟨F.image w.word⟩
  inj' u v h := by
    cases u; cases v
    exact congrArg AllAmalgamation.mk (F.image_injective (congrArg AllAmalgamation.word h))
  map_rel_iff' := by
    intro u v
    change Preceq (F.image u.word) (F.image v.word) ↔ Preceq u.word v.word
    unfold Preceq
    rw [F.image_prec_iff]
    exact or_congr (⟨fun h => F.image_injective h, congrArg F.image⟩) Iff.rfl

end BoringWordMap
end BoringMilliken.PosetWords
