import BoringMilliken.SchemeApproximations

/-! # Finite range-ancestor comparisons

The finite comparison is exactly the restriction of the same blockwise
range-ancestor conditions used on infinite schemes. -/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n m : Nat} (a : O.FiniteScheme B n)

def levels (i : Fin n) : Nat := (a.block i).finish

theorem extend_levels (i : Fin n) : a.extend.levels i = a.levels i := by
  change (a.extensionBlock i).finish = (a.block i).finish
  rw [a.extensionBlock_of_lt i i.isLt]

theorem levels_strict : StrictMono a.levels := by
  intro i j hij
  rw [← a.extend_levels i, ← a.extend_levels j]
  exact a.extend.levels_strict hij

structure RangeSubscheme (a : O.FiniteScheme B n) (b : O.FiniteScheme B m) : Prop where
  levels : ∀ i, ∃ j, a.levels i = b.levels j
  respects : ∀ i j, (a.block i).source ≤ b.levels j → b.levels j ≤ a.levels i →
    (a.block i).Respects (b.block j)

theorem rangeSubscheme_refl : a.RangeSubscheme a where
  levels i := ⟨i,rfl⟩
  respects i j hs ht := by
    have he : j.val = i.val := by
      apply a.extend.index_eq_of_interval
      · change (a.extensionBlock i).source ≤ a.extend.levels j
        rw [a.extensionBlock_of_lt i i.isLt, a.extend_levels j]
        exact hs
      · rwa [a.extend_levels j,a.extend_levels i]
    have hij : j = i := Fin.ext he
    subst j
    exact ExtensionBlock.respects_refl _

theorem exists_covering_block (t : Nat) (j₀ : Fin n) (ht : t ≤ a.levels j₀) :
    ∃ j : Fin n, (a.block j).source ≤ t ∧ t ≤ a.levels j ∧ j ≤ j₀ := by
  obtain ⟨j,hjs,hjt,hjj₀⟩ := a.extend.exists_covering_block t j₀
    (by rwa [a.extend_levels j₀])
  let k : Fin n := ⟨j, by omega⟩
  refine ⟨k, ?_, ?_, hjj₀⟩
  · change (a.extensionBlock j).source ≤ t at hjs
    rwa [a.extensionBlock_of_lt j k.isLt] at hjs
  · simpa only [← a.extend_levels k] using hjt

theorem rangeSubscheme_trans {l : Nat} {b : O.FiniteScheme B m} {c : O.FiniteScheme B l}
    (ab : a.RangeSubscheme b) (bc : b.RangeSubscheme c) : a.RangeSubscheme c where
  levels i := by
    obtain ⟨j,hj⟩ := ab.levels i
    obtain ⟨k,hk⟩ := bc.levels j
    exact ⟨k,hj.trans hk⟩
  respects i k hs ht := by
    obtain ⟨j₀,hj₀⟩ := ab.levels i
    obtain ⟨j,hjs,hjt,hjj₀⟩ := b.exists_covering_block (c.levels k) j₀ (by rwa [← hj₀])
    have h₁ := hs.trans hjt
    have h₂ : b.levels j ≤ a.levels i :=
      (b.levels_strict.monotone hjj₀).trans hj₀.symm.le
    exact ExtensionBlock.respects_trans (ab.respects i j h₁ h₂) (bc.respects j k hjs hjt)

theorem truncate_rangeSubscheme (m : Nat) (hm : m ≤ n) :
    (a.truncate m hm).RangeSubscheme a where
  levels i := ⟨⟨i,by omega⟩,rfl⟩
  respects i j hs ht := by
    exact a.rangeSubscheme_refl.respects ⟨i,by omega⟩ j hs ht

theorem empty_rangeSubscheme (a : O.FiniteScheme B n) :
    (empty : O.FiniteScheme B 0).RangeSubscheme a where
  levels i := Fin.elim0 i
  respects i := Fin.elim0 i

end FiniteScheme

namespace FullScheme

theorem prefix_rangeSubscheme_iff {g f : O.FullScheme B} :
    g.RangeSubscheme f ↔ ∀ n, ∃ m, (g.approx n).RangeSubscheme (f.approx m) := by
  constructor
  · intro h n
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [g.prefix_zero]
      exact FiniteScheme.empty_rangeSubscheme _
    | succ n =>
      obtain ⟨m,hm⟩ := h.levels n
      refine ⟨m+1, ?_⟩
      constructor
      · intro i
        obtain ⟨j,hj⟩ := h.levels i
        have hji : f.levels j ≤ f.levels m := by
          rw [← hj, ← hm]
          exact g.levels_strict.monotone (by omega)
        have hjm : j ≤ m := f.levels_strict.le_iff_le.mp hji
        exact ⟨⟨j,by omega⟩,hj⟩
      · intro i j hs ht
        exact h.respects i j hs ht
  · intro h
    constructor
    · intro k
      obtain ⟨m,hm⟩ := h (k+1)
      obtain ⟨j,hj⟩ := hm.levels ⟨k,by omega⟩
      exact ⟨j,hj⟩
    · intro k j hs ht
      obtain ⟨m,hm⟩ := h (k+1)
      obtain ⟨i,hi⟩ := hm.levels ⟨k,by omega⟩
      change g.levels k = f.levels i at hi
      have hj : j ≤ i := f.levels_strict.le_iff_le.mp (ht.trans hi.le)
      exact hm.respects ⟨k,by omega⟩ ⟨j,by omega⟩ hs ht

end FullScheme
end OrderedForest
end BoringMilliken
