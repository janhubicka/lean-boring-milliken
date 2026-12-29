import BoringMilliken.SchemeSplice

/-! # Exact depth of a finite scheme -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n m : Nat} {a : O.FiniteScheme B n} {f : O.FullScheme B}

/-- A finite comparison entails that the cut of the smaller scheme is
no later than the cut of the containing prefix. -/
theorem cut_le_of_prefix (h : a.RangeSubscheme (f.approx m)) :
    a.cut ≤ (f.block m).source := by
  cases n with
  | zero => rw [a.cut_zero]; exact Nat.zero_le _
  | succ n =>
    obtain ⟨j,hj⟩ := h.levels ⟨n,by omega⟩
    change (a.block ⟨n,by omega⟩).finish = f.levels j at hj
    rw [a.cut_succ,hj]
    exact f.finish_lt_source j.isLt

/-- The depth is exactly the index of the next source level. For nonempty
schemes that is one plus the index of the last retained target. -/
theorem hasDepth_iff_cut :
    (O.schemeFinitization B).HasDepth a f m ↔
      a.RangeSubscheme (f.approx m) ∧ a.cut = (f.block m).source := by
  constructor
  · intro h
    change a.RangeSubscheme (f.approx m) ∧ _
    have ha : a.RangeSubscheme (f.approx m) := h.1
    refine ⟨ha,?_⟩
    cases n with
    | zero =>
      have hm : m=0 := by
        by_contra hn
        have hbad := h.2 0 (Nat.pos_of_ne_zero hn)
        change ¬ a.RangeSubscheme (f.approx 0) at hbad
        apply hbad
        rw [a.eq_empty]
        exact empty_rangeSubscheme _
      subst m
      rw [a.cut_zero,f.source_zero]
    | succ n =>
      obtain ⟨j,hj⟩ := ha.levels ⟨n,by omega⟩
      change (a.block ⟨n,by omega⟩).finish = f.levels j at hj
      have hcut : a.cut = (f.block (j+1)).source := by
        rw [a.cut_succ,hj,f.consecutive]
        rfl
      have hle : j.val+1 ≤ m := j.isLt
      have hm : m = j.val+1 := by
        by_contra hn
        have hbad := h.2 (j+1) (by omega)
        change ¬ a.RangeSubscheme (f.approx (j+1)) at hbad
        apply hbad
        apply rangeSubscheme_shorter ha
        intro i
        change (a.block i).finish < (f.block (j+1)).source
        rw [← hcut]
        exact a.finish_lt_cut i
      rw [hm]
      exact hcut
  · rintro ⟨ha,hc⟩
    refine ⟨ha,?_⟩
    intro e he hbad
    have hle := cut_le_of_prefix (show a.RangeSubscheme (f.approx e) from hbad)
    rw [hc] at hle
    exact (not_le_of_gt (f.source_strict he)) hle

end FiniteScheme

namespace FullScheme

/-- A finite subscheme of depth m always extends to an infinite one
inside the given scheme, by following the unchanged tail at m. -/
theorem extend_at_depth {n m : Nat} {a : O.FiniteScheme B n} {f : O.FullScheme B}
    (h : (O.schemeFinitization B).HasDepth a f m) :
    ∃ X : O.FullScheme B, X.RangeSubscheme f ∧ X.approx n = a := by
  obtain ⟨ha,hc⟩ := FiniteScheme.hasDepth_iff_cut.mp h
  exact ⟨f.splice a m hc, splice_rangeSubscheme hc ha (rangeSubscheme_refl f),
    f.splice_prefix a m hc⟩

end FullScheme
end OrderedForest
end BoringMilliken
