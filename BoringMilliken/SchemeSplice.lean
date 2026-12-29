import BoringMilliken.SchemeFinitization

/-! # Exact cuts and splicing of full schemes

A finite scheme records the whole last map. Its next source level is
therefore an absolute cut, independent of any containing scheme. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

/-- The next source after a finite scheme, including the empty scheme. -/
def cut : Nat := a.extend.block n |>.source

theorem cut_zero (a : O.FiniteScheme B 0) : a.cut = 0 := a.extend.source_zero

theorem cut_succ (a : O.FiniteScheme B (n+1)) :
    a.cut = (a.block ⟨n,by omega⟩).finish + 1 := by
  change (a.extend.block (n+1)).source = _
  rw [a.extend.consecutive n]
  change (a.extensionBlock n).finish + 1 = _
  rw [a.extensionBlock_of_lt n (by omega)]

theorem finish_lt_cut (i : Fin n) : (a.block i).finish < a.cut := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [a.cut_succ]
    have h := a.levels_strict.monotone (show i ≤ (⟨n,by omega⟩ : Fin (n+1)) by
      change i.val ≤ n
      omega)
    change (a.block i).finish ≤ (a.block ⟨n,by omega⟩).finish at h
    omega

end FiniteScheme

namespace FullScheme
variable (f : O.FullScheme B)

theorem source_le_finish (k : Nat) : (f.block k).source ≤ f.levels k := by
  change (f.block k).source ≤ (f.block k).source + (f.block k).gap
  omega

theorem source_strict : StrictMono (fun k => (f.block k).source) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [f.consecutive k]
  exact Nat.lt_succ_of_le (f.source_le_finish k)

theorem finish_lt_source {j m : Nat} (h : j < m) :
    f.levels j < (f.block m).source := by
  cases m with
  | zero => omega
  | succ m =>
    rw [f.consecutive m]
    exact Nat.lt_succ_of_le (f.levels_strict.monotone (by omega))

theorem prefix_cut (n : Nat) : (f.approx n).cut = (f.block n).source := by
  cases n with
  | zero => rw [FiniteScheme.cut_zero,f.source_zero]
  | succ n =>
    rw [FiniteScheme.cut_succ,f.consecutive]
    rfl

theorem block_eq_of_prefix_eq {g : O.FullScheme B} {n k : Nat}
    (h : f.approx n = g.approx n) (hk : k < n) :
    f.block k = g.block k :=
  congrArg (fun a : O.FiniteScheme B n => a.block ⟨k,hk⟩) h

/-- Concatenate a finite scheme and the tail of an infinite scheme, at
exactly matching absolute source levels. -/
def splice {n : Nat} (a : O.FiniteScheme B n) (m : Nat)
    (hc : a.cut = (f.block m).source) : O.FullScheme B where
  block k := if h : k < n then a.block ⟨k,h⟩ else f.block (m+(k-n))
  source_zero := by
    by_cases h : 0 < n
    · simp [h,a.source_zero h]
    · have hn : n = 0 := by omega
      subst n
      simp only [Nat.not_lt_zero,Nat.sub_zero,Nat.add_zero]
      exact hc.symm.trans (a.cut_zero)
  consecutive k := by
    by_cases h : k+1 < n
    · simpa only [dite_eq_left h,dite_eq_left (show k<n by omega)] using a.consecutive k h
    · by_cases hk : k < n
      · have hn : n = k+1 := by omega
        subst n
        simp only [Nat.lt_irrefl,Nat.sub_self,Nat.add_zero,
          dite_eq_left (Nat.lt_succ_self k)]
        exact hc.symm.trans a.cut_succ
      · simp only [dite_eq_right h,dite_eq_right hk]
        rw [show m+(k+1-n) = (m+(k-n))+1 by omega, f.consecutive]

theorem splice_block_prefix {n : Nat} (a : O.FiniteScheme B n) (m : Nat)
    (hc : a.cut = (f.block m).source) {k : Nat} (hk : k<n) :
    (f.splice a m hc).block k = a.block ⟨k,hk⟩ := dite_eq_left hk

theorem splice_block_tail {n : Nat} (a : O.FiniteScheme B n) (m : Nat)
    (hc : a.cut = (f.block m).source) (j : Nat) :
    (f.splice a m hc).block (n+j) = f.block (m+j) := by
  change (if h : n+j<n then a.block ⟨n+j,h⟩ else f.block (m+(n+j-n))) = _
  simp [show ¬ n+j<n by omega,show n+j-n=j by omega]

theorem splice_prefix {n : Nat} (a : O.FiniteScheme B n) (m : Nat)
    (hc : a.cut = (f.block m).source) :
    (f.splice a m hc).approx n = a := by
  apply FiniteScheme.ext_block
  funext k
  exact f.splice_block_prefix a m hc k.isLt

end FullScheme

namespace FiniteScheme
variable {n m : Nat} {a : O.FiniteScheme B n} {f : O.FullScheme B}

/-- Finite comparison with an initial segment already checks all crossed
blocks of the infinite containing scheme. -/
theorem respects_of_prefix (h : a.RangeSubscheme (f.approx m)) (i : Fin n) (j : Nat)
    (hs : (a.block i).source ≤ f.levels j) (ht : f.levels j ≤ a.levels i) :
    (a.block i).Respects (f.block j) := by
  obtain ⟨l,hl⟩ := h.levels i
  change a.levels i = f.levels l at hl
  have hj : j ≤ l := f.levels_strict.le_iff_le.mp (ht.trans hl.le)
  exact h.respects i ⟨j,by omega⟩ hs ht

/-- Restrict the containing prefix once it still contains the last
target of the smaller scheme. -/
theorem rangeSubscheme_shorter {k : Nat} (h : a.RangeSubscheme (f.approx m))
    (hcut : ∀ i, a.levels i < (f.block k).source) :
    a.RangeSubscheme (f.approx k) where
  levels i := by
    obtain ⟨j,hj⟩ := h.levels i
    have hh := hcut i
    change a.levels i = f.levels j at hj
    have hjk : j.val < k := by
      by_contra hn
      have hle := f.source_strict.monotone (show k≤j.val by omega)
      have hh' := f.source_le_finish j
      omega
    exact ⟨⟨j,hjk⟩,hj⟩
  respects i j hs ht := respects_of_prefix h i j hs ht

end FiniteScheme

namespace FullScheme

/-- Splicing a compatible finite prefix onto a tail of a reduction
preserves the comparison with the containing scheme. -/
theorem splice_rangeSubscheme {n m p : Nat} {a : O.FiniteScheme B n} {f g : O.FullScheme B}
    (hc : a.cut = (f.block m).source)
    (ha : a.RangeSubscheme (g.approx p)) (hf : f.RangeSubscheme g) :
    (f.splice a m hc).RangeSubscheme g where
  levels k := by
    by_cases hk : k<n
    · obtain ⟨j,hj⟩ := ha.levels ⟨k,hk⟩
      refine ⟨j,?_⟩
      change ((f.splice a m hc).block k).finish = g.levels j
      rw [f.splice_block_prefix a m hc hk]
      exact hj
    · have hk' : k = n+(k-n) := by omega
      obtain ⟨j,hj⟩ := hf.levels (m+(k-n))
      refine ⟨j,?_⟩
      change ((f.splice a m hc).block k).finish = g.levels j
      rw [hk', f.splice_block_tail]
      exact hj
  respects k j hs ht := by
    by_cases hk : k<n
    · have he := f.splice_block_prefix a m hc hk
      change ((f.splice a m hc).block k).finish ≥ g.levels j at ht
      rw [he] at hs ht ⊢
      exact FiniteScheme.respects_of_prefix ha ⟨k,hk⟩ j hs ht
    · have he : (f.splice a m hc).block k = f.block (m+(k-n)) := by
        conv_lhs => rw [show k=n+(k-n) by omega]
        exact f.splice_block_tail a m hc (k-n)
      change g.levels j ≤ ((f.splice a m hc).block k).finish at ht
      rw [he] at hs ht ⊢
      exact hf.respects _ j hs ht

end FullScheme
end OrderedForest
end BoringMilliken
