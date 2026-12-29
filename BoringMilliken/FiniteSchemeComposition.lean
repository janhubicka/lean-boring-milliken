import BoringMilliken.SchemeCompositionOrder

/-! # Finite omitted-map comparison, including the empty prefix -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
open FullScheme
variable {n m : Nat} (a : O.FiniteScheme B n) (b : O.FiniteScheme B m)

/-- The finite composition comparison. Only the values of the index map
below n and the blocks of b below m occur in the witnesses. -/
def RawCompositionSubscheme : Prop :=
  ∃ μ : Nat → Nat, (∀ i j, i < j → j < n → μ i < μ j) ∧
    ∀ k (hk : k < n), μ k < m ∧
      Nonempty (RawIntervalComposition (a.block ⟨k,hk⟩) b.extend (firstIndex μ k) (μ k))

def CompositionSubscheme : Prop :=
  ∃ μ : Nat → Nat, (∀ i j, i < j → j < n → μ i < μ j) ∧
    ∀ k (hk : k < n), μ k < m ∧
      Nonempty (IntervalComposition (a.block ⟨k,hk⟩) b.extend (firstIndex μ k) (μ k))

/-- The finite range order, including height zero, has common boring
omitted-map witnesses on every retained interval. -/
theorem rangeSubscheme_iff_composition :
    a.RangeSubscheme b ↔ a.CompositionSubscheme b := by
  constructor
  · intro h
    classical
    let μ : Nat → Nat := fun k => if hk : k < n then (Classical.choose (h.levels ⟨k,hk⟩)).val else 0
    have hm (k : Nat) (hk : k < n) : μ k < m := by
      simpa only [μ,dite_eq_left hk] using (Classical.choose (h.levels ⟨k,hk⟩)).isLt
    have he (k : Nat) (hk : k < n) : a.levels ⟨k,hk⟩ = b.levels ⟨μ k,hm k hk⟩ := by
      have hh := Classical.choose_spec (h.levels ⟨k,hk⟩)
      simpa only [μ,dite_eq_left hk,Fin.eta] using hh
    have hμ (i j : Nat) (hij : i < j) (hj : j < n) : μ i < μ j := by
      have hi : i < n := by omega
      have hlt : b.levels ⟨μ i,hm i hi⟩ < b.levels ⟨μ j,hm j hj⟩ := by
        rw [← he i hi,← he j hj]
        exact a.levels_strict hij
      exact b.levels_strict.lt_iff_lt.mp hlt
    refine ⟨μ,hμ,?_⟩
    intro k hk
    have hab : firstIndex μ k ≤ μ k := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k => exact Nat.succ_le_of_lt (hμ k (k+1) (by omega) hk)
    have hfirst : firstIndex μ k < m := hab.trans_lt (hm k hk)
    have hs : (a.block ⟨k,hk⟩).source = (b.extend.block (firstIndex μ k)).source := by
      cases k with
      | zero => rw [a.source_zero hk,firstIndex,b.extend.source_zero]
      | succ k =>
        rw [a.consecutive k hk,firstIndex,b.extend.consecutive]
        have hprev : k < n := by omega
        have hprev' : μ k < m := hm k hprev
        change (a.block ⟨k,hprev⟩).finish + 1 = b.extend.levels (μ k) + 1
        rw [b.extend_levels ⟨μ k,hprev'⟩]
        exact congrArg (·+1) (he k hprev)
    have ht : (a.block ⟨k,hk⟩).finish = b.extend.levels (μ k) := by
      rw [b.extend_levels ⟨μ k,hm k hk⟩]
      exact he k hk
    refine ⟨hm k hk,intervalComposition_of_respects _ _ _ _ hab hs ht ?_⟩
    intro j hj hj'
    have hjm : j < m := hj'.trans_lt (hm k hk)
    change (a.block ⟨k,hk⟩).Respects (b.extensionBlock j)
    rw [b.extensionBlock_of_lt j hjm]
    apply h.respects ⟨k,hk⟩ ⟨j,hjm⟩
    · rw [hs,← b.extend_levels ⟨j,hjm⟩]
      exact (b.extend.source_strict.monotone hj).trans (b.extend.source_le_finish j)
    · rw [← b.extend_levels ⟨j,hjm⟩,show a.levels ⟨k,hk⟩ = b.extend.levels (μ k) from ht]
      exact b.extend.levels_strict.monotone hj'
  · rintro ⟨μ,hμ,h⟩
    constructor
    · intro k
      obtain ⟨hm,hc⟩ := h k k.isLt
      refine ⟨⟨μ k,hm⟩,?_⟩
      exact hc.some.finish_eq.trans (b.extend_levels ⟨μ k,hm⟩)
    · intro k j hs ht
      obtain ⟨hm,hc⟩ := h k k.isLt
      let c := hc.some
      have hleft : firstIndex μ k ≤ j := by
        by_contra hn
        have hbad := b.extend.finish_lt_source (show j.val < firstIndex μ k by omega)
        rw [← c.source_eq,b.extend_levels j] at hbad
        exact (not_lt_of_ge hs) hbad
      have hright : j.val ≤ μ k := by
        apply b.extend.levels_strict.le_iff_le.mp
        rw [b.extend_levels j,← c.finish_eq]
        exact ht
      have hr := c.respects j hleft hright
      change (a.block k).Respects (b.extensionBlock j) at hr
      rw [b.extensionBlock_of_lt j j.isLt] at hr
      exact hr

/-- The arbitrary basic choices in the manuscript can always be replaced
by boring choices, with no change in any finite final map. -/
theorem rangeSubscheme_iff_rawComposition :
    a.RangeSubscheme b ↔ a.RawCompositionSubscheme b := by
  rw [rangeSubscheme_iff_composition]
  constructor
  · rintro ⟨μ,hμ,h⟩
    refine ⟨μ,hμ,?_⟩
    intro k hk
    obtain ⟨hm,hc⟩ := h k hk
    exact ⟨hm,⟨hc.some.toRaw⟩⟩
  · rintro ⟨μ,hμ,h⟩
    refine ⟨μ,hμ,?_⟩
    intro k hk
    obtain ⟨hm,hc⟩ := h k hk
    let c := hc.some
    exact ⟨hm,intervalComposition_of_respects _ _ _ _ c.ordered c.source_eq c.finish_eq c.respects⟩

end FiniteScheme
end OrderedForest
end BoringMilliken
