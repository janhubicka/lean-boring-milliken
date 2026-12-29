import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import BoringMilliken.DensityPrescriptions
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Lower bound for the proportion of onto prescriptions

A list of length at least the number of labels is surjective whenever
its initial block is a permutation of the labels. Here the number of
bijections is Mathlib's `Fintype.card_equiv`.
-/
open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- Prefix an arbitrary tail by a bijective list of the labels. -/
noncomputable def ontoPrefix (β : Type*) [Fintype β] (t : ℕ) :
    ((Fin (Fintype.card β) ≃ β) × (Fin t → β)) →
      {s : Fin (Fintype.card β + t) → β // Function.Surjective s} :=
  fun p => ⟨Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm, by
    intro x
    obtain ⟨i, hi⟩ := p.1.surjective x
    exact ⟨finSumFinEquiv (Sum.inl i), by simp [hi]⟩⟩

theorem ontoPrefix_injective (β : Type*) [Fintype β] (t : ℕ) :
    Function.Injective (ontoPrefix β t) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have he := congrFun (congrArg Subtype.val h) (finSumFinEquiv (Sum.inl i))
    simpa [ontoPrefix] using he
  · funext i
    have he := congrFun (congrArg Subtype.val h) (finSumFinEquiv (Sum.inr i))
    simpa [ontoPrefix] using he

/-- Cardinality estimate before normalizing. -/
theorem onto_list_card_lower (β : Type*) [Fintype β] (b : ℕ)
    (hk : Fintype.card β ≤ b) :
    (Fintype.card β).factorial * (Fintype.card β)^(b-Fintype.card β) ≤
      Fintype.card {s : Fin b → β // Function.Surjective s} := by
  classical
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he := Fintype.card_le_of_injective (ontoPrefix β t) (ontoPrefix_injective β t)
  rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivFin β).symm,
    Fintype.card_fin, Fintype.card_pi_const] at he
  simpa using he

/-- The probability of a surjective list is at least the permutation fraction
for its full length, even when the actual number of labels is smaller. -/
theorem onto_list_fraction_lower (β : Type*) [Fintype β] (b : ℕ)
    (hk : 0 < Fintype.card β) (hkb : Fintype.card β ≤ b) :
    (b.factorial : ℝ) / (b : ℝ)^b ≤
      (Fintype.card {s : Fin b → β // Function.Surjective s} : ℝ) /
        (Fintype.card (Fin b → β) : ℝ) := by
  classical
  refine (factorial_fraction_antitone hk hkb).trans ?_
  rw [Fintype.card_pi_const]
  let k := Fintype.card β
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcard := onto_list_card_lower β b hkb
  change k.factorial * k^(b-k) ≤ _ at hcard
  have hc : (k.factorial : ℝ) * (k : ℝ)^(b-k) ≤
      (Fintype.card {s : Fin b → β // Function.Surjective s} : ℝ) := by exact_mod_cast hcard
  have hb : (k : ℝ)^b = (k : ℝ)^k * (k : ℝ)^(b-k) := by
    rw [← pow_add, Nat.add_sub_of_le hkb]
  change (k.factorial : ℝ) / (k : ℝ)^k ≤ _ / (↑(k^b) : ℝ)
  rw [Nat.cast_pow, hb]
  apply (le_div_iff₀ (mul_pos (pow_pos hk' _) (pow_pos hk' _))).2
  calc
    _ = (k.factorial : ℝ) * (k : ℝ)^(b-k) := by field_simp [ne_of_gt hk']
    _ ≤ _ := hc

/-- The onto prescription family is a product of the onto list families. -/
noncomputable def ontoPrescriptionEquiv {ι : Type*} (J B : ι → Type*) :
    OntoPrescription J B ≃ (∀ i, {s : J i → B i // Function.Surjective s}) where
  toFun s i := ⟨s.val i, s.property i⟩
  invFun s := ⟨fun i => (s i).val, fun i => (s i).property⟩
  left_inv s := by apply Subtype.ext; rfl
  right_inv s := by funext i; apply Subtype.ext; rfl

/-- Independent lists satisfy exactly the product lower bound used in the
mixed-grid argument. -/
theorem onto_prescription_fraction_lower {ι : Type*} [Fintype ι]
    (B : ι → Type*) [∀ i, Fintype (B i)] (b : ι → ℕ)
    (hk : ∀ i, 0 < Fintype.card (B i)) (hkb : ∀ i, Fintype.card (B i) ≤ b i) :
    (∏ i, ((b i).factorial : ℝ) / (b i : ℝ)^(b i)) ≤
      (Fintype.card (OntoPrescription (fun i => Fin (b i)) B) : ℝ) /
        (Fintype.card (∀ i, Fin (b i) → B i) : ℝ) := by
  classical
  rw [Fintype.card_congr (ontoPrescriptionEquiv _ _), Fintype.card_pi, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => onto_list_fraction_lower (B i) (b i) (hk i) (hkb i))

end BoringMilliken.Density
