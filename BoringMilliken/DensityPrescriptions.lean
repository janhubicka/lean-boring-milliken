import BoringMilliken.DensityWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

/-! # Symmetry of successor prescriptions

A prescribed position in each list has the uniform product marginal even
after restricting to surjective prescriptions. This follows by independently
swapping the codomain labels in each coordinate. The lower bound on the
number of surjective prescriptions is a separate counting problem.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} {J B : ι → Type*}
variable [Fintype ι] [∀ i, Fintype (J i)] [∀ i, Fintype (B i)]

/-- A prescription lists one successor label for each position in each
coordinate. Surjectivity means every successor label occurs. -/
abbrev OntoPrescription (J B : ι → Type*) :=
  {s : ∀ i, J i → B i // ∀ i, Function.Surjective (s i)}

/-- Read the successor tuple at the chosen list positions. -/
def prescriptionRead (l : ∀ i, J i) (s : OntoPrescription J B) : ∀ i, B i :=
  fun i => s.val i (l i)

/-- The fibres of a prescribed position tuple are equinumerous, by relabelling
the successors independently in each coordinate. -/
noncomputable def prescriptionFiberEquiv (l : ∀ i, J i) (a b : ∀ i, B i) :
    {s : OntoPrescription J B // prescriptionRead l s = a} ≃
      {s : OntoPrescription J B // prescriptionRead l s = b} := by
  classical
  let swap (s : OntoPrescription J B) : OntoPrescription J B :=
    ⟨fun i j => Equiv.swap (a i) (b i) (s.val i j),
      fun i => (Equiv.swap (a i) (b i)).surjective.comp (s.property i)⟩
  have inv (s : OntoPrescription J B) : swap (swap s) = s := by
    apply Subtype.ext
    funext i j
    exact Equiv.swap_apply_self _ _ _
  refine
    { toFun := fun s => ⟨swap s.val, ?_⟩
      invFun := fun s => ⟨swap s.val, ?_⟩
      left_inv := fun s => Subtype.ext (inv s.val)
      right_inv := fun s => Subtype.ext (inv s.val) }
  · funext i
    change Equiv.swap (a i) (b i) (s.val.val i (l i)) = b i
    have he := congrFun s.property i
    change s.val.val i (l i) = a i at he
    rw [he, Equiv.swap_apply_left]
  · funext i
    change Equiv.swap (a i) (b i) (s.val.val i (l i)) = a i
    have he := congrFun s.property i
    change s.val.val i (l i) = b i at he
    rw [he, Equiv.swap_apply_right]

/-- Every readout tuple occurs equally often among the onto prescriptions. -/
theorem prescription_uniform_fiber (l : ∀ i, J i) (a b : ∀ i, B i) :
    (Finset.univ.filter (fun s : OntoPrescription J B => prescriptionRead l s = a)).card =
    (Finset.univ.filter (fun s : OntoPrescription J B => prescriptionRead l s = b)).card := by
  classical
  calc
    _ = Fintype.card {s : OntoPrescription J B // prescriptionRead l s = a} :=
      (Fintype.card_of_subtype _ (by intro s; simp)).symm
    _ = Fintype.card {s : OntoPrescription J B // prescriptionRead l s = b} :=
      Fintype.card_congr (prescriptionFiberEquiv l a b)
    _ = _ := Fintype.card_of_subtype _ (by intro s; simp)

/-- The exact uniform-marginal identity, including the case of no
surjective prescriptions (then both sides vanish). -/
theorem prescription_uniform_average (l : ∀ i, J i) (Q : (∀ i, B i) → ℝ)
    (a : ∀ i, B i) :
    (Fintype.card (∀ i, B i) : ℝ) *
      (∑ s : OntoPrescription J B, Q (prescriptionRead l s)) =
      (Fintype.card (OntoPrescription J B) : ℝ) * (∑ b, Q b) := by
  classical
  let c : ℕ := (Finset.univ.filter
    (fun s : OntoPrescription J B => prescriptionRead l s = a)).card
  have hs : ∑ s : OntoPrescription J B, Q (prescriptionRead l s) =
      (c : ℝ) * ∑ b, Q b := by
    rw [← Finset.sum_fiberwise' Finset.univ (prescriptionRead l), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast prescription_uniform_fiber l b a
  have hc : Fintype.card (OntoPrescription J B) = Fintype.card (∀ i, B i) * c := by
    have he : (∑ b : (∀ i, B i),
        (Finset.univ.filter (fun s : OntoPrescription J B => prescriptionRead l s = b)).card) =
        Fintype.card (OntoPrescription J B) := by
      simpa using (Finset.sum_fiberwise' (Finset.univ : Finset (OntoPrescription J B))
        (prescriptionRead l) (fun _ => (1 : ℕ)))
    rw [← he]
    calc
      _ = ∑ b : (∀ i, B i), c := by
        apply Finset.sum_congr rfl
        intro b hb
        exact prescription_uniform_fiber l b a
      _ = _ := by simp [mul_comm]
  rw [hs, hc]
  push_cast
  ring

/-- The probability of seeing a permutation in a list of exactly the
number of available labels decreases as that number grows. -/
theorem factorial_fraction_antitone {k b : ℕ} (hk : 0 < k) (hkb : k ≤ b) :
    ((b.factorial : ℕ) : ℝ) / (b : ℝ)^b ≤ ((k.factorial : ℕ) : ℝ) / (k : ℝ)^k := by
  induction b, hkb using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine le_trans ?_ ih
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (hk.trans_le hb)
    have hsucc : (0 : ℝ) < (b+1 : ℕ) := by positivity
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    have hcancel : ((b : ℝ) + 1) * (b.factorial : ℝ) /
        (((b : ℝ) + 1)^b * ((b : ℝ) + 1)) =
        (b.factorial : ℝ) / ((b : ℝ)+1)^b := by
      field_simp [show (b : ℝ)+1 ≠ 0 by positivity]
    rw [hcancel]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hb' _)
      (pow_le_pow_left₀ hb'.le (by linarith) _)

end BoringMilliken.Density
