import BoringMilliken.DensityFiniteHeight
import Mathlib.Analysis.Complex.Exponential

/-! # Arithmetic of the finite density Halpern–Läuchli bound -/

open scoped BigOperators
namespace BoringMilliken.Density

/-- Uniform branching factorial estimate; Mathlib's exponential series
bounds each term, and its elementary bound at 1 is sufficient. -/
theorem branching_factorial_bound (m : ℕ) :
    (m : ℝ)^m / (m.factorial : ℝ) ≤ (3 : ℝ)^m := by
  have he : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  calc
    _ ≤ Real.exp (m : ℝ) := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
    _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul]; simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _

/-- The nontrivial branching bounds have sum at most their product.
Factors equal to one contribute zero to this sum. -/
theorem nontrivial_sum_le_prod {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, if b i = 1 then 0 else b i) ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hba := hb a (Finset.mem_insert_self _ _)
    have hbs : ∀ i ∈ s, 0 < b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsum := ih hbs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases h : b a = 1
    · simpa [h] using hsum
    · rw [ite_eq_right h]
      have htwo : 2 ≤ b a := by omega
      have hp : 1 ≤ ∏ i ∈ s, b i := Finset.one_le_prod (fun i hi => hbs i hi)
      by_cases hp1 : (∏ i ∈ s, b i) = 1
      · have hall := (Finset.prod_eq_one_iff_of_one_le (fun i hi => hbs i hi)).mp hp1
        have hzero : (∑ i ∈ s, if b i = 1 then 0 else b i) = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hall i hi, ite_eq_left rfl])
        rw [hzero,hp1]
        omega
      · have hp2 : 2 ≤ ∏ i ∈ s, b i := by omega
        have hh : b a + (∏ i ∈ s, b i) ≤ b a * (∏ i ∈ s, b i) := by
          zify at htwo hp2 ⊢
          nlinarith
        omega

/-- The manuscript's usable lower bound for the product of factorial
fractions, including coordinates of branching bound one. -/
theorem gridGamma_lower_pow {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) : (1 / 3 : ℝ)^(∏ i, b i) ≤ gridGamma b := by
  classical
  let e (i : ι) := if b i = 1 then 0 else b i
  have he : ∑ i, e i ≤ ∏ i, b i := nontrivial_sum_le_prod Finset.univ b (fun i _ => hb i)
  calc
    _ ≤ (1 / 3 : ℝ)^(∑ i, e i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    _ = ∏ i, (1 / 3 : ℝ)^(e i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ gridGamma b := by
      unfold gridGamma
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      by_cases h : b i = 1
      · simp [e,h]
      · simp only [e,h,ite_false]
        have hfac := branching_factorial_bound (b i)
        have hpos : 0 < (b i : ℝ)^b i := pow_pos (Nat.cast_pos.mpr (hb i)) _
        have hfactpos : 0 < ((b i).factorial : ℝ) := by positivity
        rw [div_pow, one_pow]
        apply (div_le_div_iff₀ (by positivity) hpos).2
        have h' := (div_le_iff₀ hfactpos).mp hfac
        simpa [mul_comm] using h'

/-- The exponent E_k appearing in the manuscript. Height zero is harmless. -/
def densityExponent {ι : Type*} [Fintype ι] (b : ι → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r+2 => ∏ i, b i ^ (∑ q ∈ Finset.range (r+1), b i ^ q)

/-- The ratio E_{r+3}/M, written without division. -/
def densityTailExponent {ι : Type*} [Fintype ι] (b : ι → ℕ) (r : ℕ) : ℕ :=
  ∏ i, b i ^ (b i * ∑ q ∈ Finset.range (r+1), b i ^ q)

theorem densityExponent_two {ι : Type*} [Fintype ι] (b : ι → ℕ) :
    densityExponent b 2 = ∏ i, b i := by simp [densityExponent]

theorem branching_geometric_succ (b r : ℕ) :
    (∑ q ∈ Finset.range (r+2), b^q) = 1 + b * ∑ q ∈ Finset.range (r+1), b^q := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', add_comm]

theorem densityExponent_step {ι : Type*} [Fintype ι] (b : ι → ℕ) (r : ℕ) :
    densityExponent b (r+3) = (∏ i, b i) * densityTailExponent b r := by
  simp only [densityExponent, densityTailExponent]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [branching_geometric_succ, pow_add, pow_one]

theorem branching_product_ge_two {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) (h : ∃ i, 2 ≤ b i) : 2 ≤ ∏ i, b i := by
  obtain ⟨i,hi⟩ := h
  exact hi.trans (Finset.single_le_prod (fun i _ => hb i) (Finset.mem_univ _))

theorem densityTailExponent_ge_four {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) (h : ∃ i, 2 ≤ b i) (r : ℕ) :
    4 ≤ densityTailExponent b r := by
  obtain ⟨i,hi⟩ := h
  have hs : 1 ≤ ∑ q ∈ Finset.range (r+1), b i^q := by
    simpa using (Finset.single_le_sum (f := fun q => b i^q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ r)))
  have hpow : 2 ≤ b i * ∑ q ∈ Finset.range (r+1), b i^q := by
    nlinarith
  calc
    4 = 2^2 := by decide
    _ ≤ b i^2 := Nat.pow_le_pow_left hi _
    _ ≤ b i^(b i * ∑ q ∈ Finset.range (r+1), b i^q) :=
      Nat.pow_le_pow_right (hb i) hpow
    _ ≤ densityTailExponent b r := Finset.single_le_prod (f := fun a => b a ^ (b a * ∑ q ∈ Finset.range (r+1), b a^q))
      (fun a _ => Nat.one_le_pow _ _ (hb a)) (Finset.mem_univ i)

/-- Repeating the bound of a coordinate for its actual children can only
decrease the exponent from the worst-case tail exponent. -/
theorem split_densityExponent_le {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b) (r : ℕ) :
    densityExponent (splitBounds T j x b) (r+2) ≤ densityTailExponent b r := by
  classical
  let f (i : Fin d) := b i ^ (∑ q ∈ Finset.range (r+1), b i ^ q)
  calc
    _ = ∏ a : SplitChild T j x, f a.1 :=
      Fintype.prod_equiv (splitEnum T j x) _ _ (fun _ => rfl)
    _ = ∏ i, f i ^ Fintype.card (ForestChild T j x i) := by
      rw [Fintype.prod_sigma]
      simp
    _ ≤ ∏ i, f i ^ b i := by
      apply Finset.prod_le_prod
      intro i _
      apply Nat.pow_le_pow_right
      · exact Nat.pow_pos (hb i)
      · rw [forestChild_card]
        exact hbranch j x i
    _ = _ := by
      unfold densityTailExponent
      apply Finset.prod_congr rfl
      intro i _
      dsimp [f]
      rw [← pow_mul, Nat.mul_comm]

theorem splitBounds_nontrivial {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (b : Fin d → ℕ) (h : ∃ i, 2 ≤ b i) :
    ∃ a, 2 ≤ splitBounds T j x b a := by
  obtain ⟨i,hi⟩ := h
  let a : SplitChild T j x := ⟨i, Classical.choice inferInstance⟩
  refine ⟨(splitEnum T j x).symm a,?_⟩
  simpa [splitBounds,a] using hi

/-- Budgets for height two and for the higher-height threshold extraction. -/
theorem finite_density_budget {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) (hM : 2 ≤ ∏ i, b i) {ε R : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hR : (8/ε)^(∏ i, b i) ≤ R) :
    (3/2 : ℝ) < gridGamma b * R * (ε/2)^(∏ i, b i) := by
  let M := ∏ i, b i
  have hRpos : 0 ≤ R := (by positivity : 0 ≤ (8/ε)^M).trans hR
  have hα : 0 ≤ (ε/2)^M := by positivity
  have hg := gridGamma_lower_pow b hb
  have hmul := mul_le_mul hg hR (by positivity) (gridGamma_pos b hb).le
  have h := mul_le_mul_of_nonneg_right hmul hα
  have he : (1/3 : ℝ)^M * (8/ε)^M * (ε/2)^M = (4/3 : ℝ)^M := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
    <;> ring
  change _ ≤ gridGamma b * R * (ε/2)^M at h
  rw [he] at h
  have hh : (4/3 : ℝ)^2 ≤ (4/3 : ℝ)^M := pow_le_pow_right₀ (by norm_num) hM
  norm_num at hh
  linarith

theorem finite_density_budget_large {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) (hM : 2 ≤ ∏ i, b i) {ε R : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) {E : ℕ} (hE : 4 ≤ E)
    (hR : (8/ε)^((∏ i, b i)*E) ≤ R) :
    (12 : ℝ) < gridGamma b * R * (ε/2)^(∏ i, b i) := by
  let M := ∏ i, b i
  have hbase : 8 ≤ (8/ε : ℝ) := by
    apply (le_div_iff₀ hε).2
    linarith
  have hR' : (8/ε)^M * (8 : ℝ)^M ≤ R := by
    calc
      _ ≤ (8/ε)^M * (8/ε)^M := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hbase M) (by positivity)
      _ = (8/ε)^(M*2) := by rw [← pow_add]; congr 1; omega
      _ ≤ (8/ε)^(M*E) := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ R := hR
  have hRpos : 0 ≤ R := (by positivity : 0 ≤ (8/ε)^M * (8 : ℝ)^M).trans hR'
  have hg := gridGamma_lower_pow b hb
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hg hR' (by positivity) (gridGamma_pos b hb).le)
    (show 0 ≤ (ε/2)^M by positivity)
  have he : (1/3 : ℝ)^M * ((8/ε)^M * 8^M) * (ε/2)^M = (32/3 : ℝ)^M := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
    <;> ring
  change _ ≤ gridGamma b * R * (ε/2)^M at h
  rw [he] at h
  have hh : (32/3 : ℝ)^2 ≤ (32/3 : ℝ)^M := pow_le_pow_right₀ (by norm_num) hM
  norm_num at hh
  linarith

end BoringMilliken.Density
