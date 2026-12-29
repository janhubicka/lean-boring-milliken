import BoringMilliken.SchemeDepth
import RamseySpace.Closed

/-! # A.3 and closedness for full schemes

Amalgamation uses only the exact absolute cuts and the range comparison.
The comparison with the omitted-map definition is a separate issue. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

/-- After a fixed finite prefix, comparison depends only on the tail
starting at that prefix's absolute cut. -/
theorem rangeSubscheme_of_matching_tails {n r m p : Nat}
    {a : O.FiniteScheme B n} {X f g : O.FullScheme B}
    (hX : X.approx n = a) (hXf : X.RangeSubscheme f)
    (ha : a.RangeSubscheme (g.approx p))
    (hf : a.cut = (f.block r).source)
    (hg : a.cut = (g.block m).source)
    (he : ∀ j, f.block (r+j) = g.block (m+j)) :
    X.RangeSubscheme g := by
  have hcut : (X.block n).source = a.cut := by
    rw [← hX,X.prefix_cut]
  have hbefore {k : Nat} (hk : k<n) : X.block k = a.block ⟨k,hk⟩ :=
    congrArg (fun b : O.FiniteScheme B n => b.block ⟨k,hk⟩) hX
  have hafter {k : Nat} (hk : n≤k) : a.cut ≤ (X.block k).source := by
    rw [← hcut]
    exact X.source_strict.monotone hk
  constructor
  · intro k
    by_cases hk : k<n
    · obtain ⟨j,hj⟩ := ha.levels ⟨k,hk⟩
      refine ⟨j,?_⟩
      change (X.block k).finish = g.levels j
      rw [hbefore hk]
      exact hj
    · obtain ⟨j,hj⟩ := hXf.levels k
      have hjr : r≤j := by
        by_contra hn
        have hbad := f.finish_lt_source (show j<r by omega)
        rw [← hf,← hj] at hbad
        exact (not_lt_of_ge ((hafter (by omega)).trans (X.source_le_finish k))) hbad
      have hb : f.block j = g.block (m+(j-r)) := by
        conv_lhs => rw [show j=r+(j-r) by omega]
        exact he (j-r)
      exact ⟨m+(j-r),hj.trans (congrArg ExtensionBlock.finish hb)⟩
  · intro k j hs ht
    by_cases hk : k<n
    · change g.levels j ≤ (X.block k).finish at ht
      rw [hbefore hk] at hs ht ⊢
      exact FiniteScheme.respects_of_prefix ha ⟨k,hk⟩ j hs ht
    · have hjm : m≤j := by
        by_contra hn
        have hb := g.finish_lt_source (show j < m by omega)
        rw [← hg] at hb
        exact (not_lt_of_ge ((hafter (by omega)).trans hs)) hb
      have hblock : f.block (r+(j-m)) = g.block j := by
        conv_rhs => rw [show j=m+(j-m) by omega]
        exact he (j-m)
      rw [← hblock]
      apply hXf.respects
      · change (X.block k).source ≤ (f.block (r+(j-m))).finish
        rwa [hblock]
      · change (f.block (r+(j-m))).finish ≤ X.levels k
        rwa [hblock]

end FullScheme

variable (O B)

/-- A.3(1) at the exact depth of the finite scheme. -/
theorem schemeAmalgamation_nonempty {n m : Nat}
    (a : (O.schemeApproximationSystem B).Approx n)
    (f : (O.schemeApproximationSystem B).Point)
    (hd : (O.schemeFinitization B).HasDepth a f m)
    {g : (O.schemeApproximationSystem B).Point}
    (hg : g ∈ (O.schemeApproximationSystem B).levelNeighborhood m f) :
    ((O.schemeApproximationSystem B).neighborhood a g).Nonempty := by
  have hdg := ((O.schemeFinitization B).hasDepth_iff_of_mem_levelNeighborhood hg).mpr hd
  exact FullScheme.extend_at_depth hdg

/-- A.3(2): preserve the containing prefix at its depth and use the
intermediate reduction's tail at its own depth. -/
theorem schemeAmalgamation_refine_eq {n m : Nat}
    (a : (O.schemeApproximationSystem B).Approx n)
    (f : (O.schemeApproximationSystem B).Point)
    (hd : (O.schemeFinitization B).HasDepth a f m)
    {g : (O.schemeApproximationSystem B).Point}
    (hg : (O.schemeApproximationSystem B).le g f)
    (hne : ((O.schemeApproximationSystem B).neighborhood a g).Nonempty) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (O.schemeApproximationSystem B).neighborhood a c =
        (O.schemeApproximationSystem B).neighborhood a g := by
  obtain ⟨X,hX⟩ := hne
  obtain ⟨r,hdr⟩ := (O.schemeFinitization B).exists_hasDepth_of_mem_neighborhood hX
  obtain ⟨ha,hcf⟩ := FiniteScheme.hasDepth_iff_cut.mp hd
  obtain ⟨hagr,hcg⟩ := FiniteScheme.hasDepth_iff_cut.mp hdr
  have hc : (f.approx m).cut = (g.block r).source :=
    (f.prefix_cut m).trans (hcf.symm.trans hcg)
  let c := g.splice (f.approx m) r hc
  have hcp : c.approx m = f.approx m := g.splice_prefix _ r hc
  have hcf' : c.RangeSubscheme f :=
    FullScheme.splice_rangeSubscheme hc (FiniteScheme.rangeSubscheme_refl _) hg
  refine ⟨c, ⟨hcf',hcp⟩,?_⟩
  have hccut : (c.block m).source = a.cut := by
    rw [← c.prefix_cut,hcp,f.prefix_cut,← hcf]
  have hac : a.RangeSubscheme (c.approx m) := by
    rw [hcp]
    exact ha
  ext Y
  constructor
  · intro hY
    exact ⟨FullScheme.rangeSubscheme_of_matching_tails hY.2 hY.1 hagr hccut.symm hcg
      (fun j => g.splice_block_tail _ r hc j),hY.2⟩
  · intro hY
    exact ⟨FullScheme.rangeSubscheme_of_matching_tails hY.2 hY.1 hac hcg hccut.symm
      (fun j => (g.splice_block_tail _ r hc j).symm),hY.2⟩

/-- A.3(2), in the exact inclusion form required by the abstract interface. -/
theorem schemeAmalgamation_refine {n m : Nat}
    (a : (O.schemeApproximationSystem B).Approx n)
    (f : (O.schemeApproximationSystem B).Point)
    (hd : (O.schemeFinitization B).HasDepth a f m)
    {g : (O.schemeApproximationSystem B).Point}
    (hg : (O.schemeApproximationSystem B).le g f)
    (hne : ((O.schemeApproximationSystem B).neighborhood a g).Nonempty) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (O.schemeApproximationSystem B).neighborhood a c ⊆
        (O.schemeApproximationSystem B).neighborhood a g := by
  obtain ⟨c,hc,he⟩ := O.schemeAmalgamation_refine_eq B a f hd hg hne
  exact ⟨c,hc,he.le⟩

/-- The actual closedness hypothesis consumed by the abstract Ellentuck theorem. -/
theorem schemeIsMetricallyClosed : (O.schemeApproximationSystem B).IsMetricallyClosed := by
  intro a ha
  apply O.schemePrefixes_closed B a
  intro n
  obtain ⟨f,hf⟩ := ha (n+1)
  exact ⟨Nat.le_succ n,f,hf n (by omega),hf (n+1) le_rfl⟩

/-- The concrete scheme space admits protected fusion, without using A.4. -/
theorem schemeFusionComplete : RamseySpace.FusionComplete (O.schemeApproximationSystem B) :=
  (O.schemeFinitization B).fusionComplete_of_isMetricallyClosed (O.schemeIsMetricallyClosed B)

end OrderedForest
end BoringMilliken
