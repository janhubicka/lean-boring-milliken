import BoringMilliken.InfiniteExtraction
import BoringMilliken.DensityWalkAverage
import BoringMilliken.DensityThreshold

/-! # Infinite extraction with dependent levels -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- The diagonal extraction lemma, for actual root tuples whose type
depends on the level. It uses no global infinitude or countability of
the root types, only the finiteness of the candidate roots at each level. -/
theorem infinite_extensions_of_dependent_average {A : ℕ → Type*}
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ j, Finset (A j))
    (H : (Σ j, A j) → ℕ → ℝ) {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 0 < N)
    (hzero : ∀ j (x : A j) n, n ≤ j → H ⟨j,x⟩ n = 0)
    (hav : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ L → s.card = N →
      ∃ j ∈ s, ∃ x ∈ D j, 2 * η * (s.card : ℝ) ≤ ∑ n ∈ s, H ⟨j,x⟩ n) :
    ∃ j ∈ L, ∃ x ∈ D j, {n | n ∈ L ∧ η ≤ H ⟨j,x⟩ n}.Infinite := by
  classical
  let e (j : ℕ) : A j ↪ (Σ j, A j) :=
    ⟨fun x => ⟨j,x⟩, fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let D' (j : ℕ) := (D j).map (e j)
  let H' (j : ℕ) (x : Σ j, A j) (n : ℕ) := if x.1 = j then H x n else 0
  have hz : ∀ j x n, n ≤ j → H' j x n = 0 := by
    intro j x n hn
    rcases x with ⟨k,x⟩
    by_cases h : k = j
    · subst k
      simp only [H', ite_true]
      exact hzero j x n hn
    · simp [H', h]
  have ha : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ L → s.card = N →
      ∃ j ∈ s, ∃ x ∈ D' j, 2 * η * (s.card : ℝ) ≤ ∑ n ∈ s, H' j x n := by
    intro s hs hc
    obtain ⟨j,hj,x,hx,hh⟩ := hav s hs hc
    exact ⟨j,hj,e j x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,by
      change _ ≤ ∑ n ∈ s, (if j = j then H ⟨j,x⟩ n else 0)
      simpa only [ite_eq_left (rfl : j = j), ite_true] using hh⟩
  obtain ⟨j,hj,x,hx,hh⟩ := infinite_extensions_of_finite_average L hL D' H' hη hN hz ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  refine ⟨j,hj,y,hy,?_⟩
  change {n | n ∈ L ∧ η ≤ (if j = j then H ⟨j,y⟩ n else 0)}.Infinite at hh
  simpa only [ite_eq_left (rfl : j = j), ite_true] using hh

/-- An averaged finite selection theorem with the manuscript's error
term implies the infinite threshold conclusion, with no geometry
assumed for the levels. -/
theorem infinite_extensions_of_dense_average {A : ℕ → Type*}
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ j, Finset (A j))
    (H : (Σ j, A j) → ℕ → ℝ) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hzero : ∀ j (x : A j) n, n ≤ j → H ⟨j,x⟩ n = 0)
    (hav : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ L → s.Nonempty →
      ∃ j ∈ s, ∃ x ∈ D j, α - 3 / (2 * γ * (s.card : ℝ)) ≤
        (∑ n ∈ s, H ⟨j,x⟩ n) / (s.card : ℝ)) :
    ∃ j ∈ L, ∃ x ∈ D j, {n | n ∈ L ∧ α / 4 ≤ H ⟨j,x⟩ n}.Infinite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3 / (γ * α))
  have hNpos : 0 < N := by
    have hh : 0 < (N : ℝ) := (by positivity : 0 < 3 / (γ * α)).trans hN
    exact_mod_cast hh
  refine infinite_extensions_of_dependent_average L hL D H (by positivity) hNpos hzero ?_
  intro s hs hc
  have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (hc ▸ hNpos)
  obtain ⟨j,hj,x,hx,hxavg⟩ := hav s hs (Finset.card_pos.mp (hc ▸ hNpos))
  refine ⟨j,hj,x,hx,?_⟩
  have hh : 3 / (γ * α) < (s.card : ℝ) := by simpa [hc] using hN
  have h3 := (div_lt_iff₀ (mul_pos hγ hα)).mp hh
  have he : 3 / (2 * γ * (s.card : ℝ)) ≤ α / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have ha := (le_div_iff₀ hcard).mp hxavg
  have hb : 2 * (α / 4) ≤ α - 3 / (2 * γ * (s.card : ℝ)) := by linarith
  exact (mul_le_mul_of_nonneg_right hb hcard.le).trans ha

end BoringMilliken.Density
