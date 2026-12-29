import BoringMilliken.TailBlockTransport

/-! # Exact tails of full boring extension schemes

A common absolute cut determines the actual forest of all cones. A
scheme tail is an ordinary full scheme there; grafting its refinement
back onto a finite prefix preserves the ambient subscheme order. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

variable (f : O.FullScheme B)

/-- An individual tail block, rebased at the source of block m. -/
noncomputable def tailBlock (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    (O.allLevelConeModel B s).ordered.ExtensionBlock (O.allLevelConeModel B s).boringSystem :=
  O.blockToCones B s (f.block (m+j)) (by rw [hs]; exact f.source_strict.monotone (by omega))

theorem tailBlock_recover (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    O.blockFromCones B s (f.tailBlock m s hs j) = f.block (m+j) :=
  O.blockFromCones_toCones B s _ _

theorem tailBlock_source (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    s+(f.tailBlock m s hs j).source = (f.block (m+j)).source :=
  (O.blockFromCones_source B s _).symm.trans (congrArg ExtensionBlock.source (f.tailBlock_recover m s hs j))

theorem tailBlock_finish (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    s+(f.tailBlock m s hs j).finish = f.levels (m+j) :=
  (O.blockFromCones_finish B s _).symm.trans (congrArg ExtensionBlock.finish (f.tailBlock_recover m s hs j))

/-- The suffix is a genuine full boring scheme on the all-cone forest. -/
noncomputable def rebaseTail (m s : Nat) (hs : s = (f.block m).source) :
    (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem where
  block := f.tailBlock m s hs
  source_zero := by
    have hh := f.tailBlock_source m s hs 0
    rw [Nat.add_zero,← hs] at hh
    omega
  consecutive j := by
    have ha := f.tailBlock_source m s hs (j+1)
    have hb := f.tailBlock_finish m s hs j
    rw [show m+(j+1) = m+j+1 by omega,f.consecutive (m+j)] at ha
    change s+(f.tailBlock m s hs (j+1)).source = f.levels (m+j)+1 at ha
    omega

theorem rebaseTail_recover (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    O.blockFromCones B s ((f.rebaseTail m s hs).block j) = f.block (m+j) :=
  f.tailBlock_recover m s hs j

theorem rebaseTail_levels (m s : Nat) (hs : s = (f.block m).source) (j : Nat) :
    s+(f.rebaseTail m s hs).levels j = f.levels (m+j) :=
  f.tailBlock_finish m s hs j

/-- Subscheme comparison passes to tails starting at the same actual cut. -/
theorem rebaseTail_mono {g : O.FullScheme B} (hg : g.RangeSubscheme f)
    (r m s : Nat) (hsg : s = (g.block r).source) (hsf : s = (f.block m).source) :
    (g.rebaseTail r s hsg).RangeSubscheme (f.rebaseTail m s hsf) where
  levels k := by
    obtain ⟨j,hj⟩ := hg.levels (r+k)
    have hjm : m ≤ j := by
      by_contra hn
      have hbad := f.finish_lt_source (show j < m by omega)
      have hle := (g.source_strict.monotone (show r≤r+k by omega)).trans (g.source_le_finish (r+k))
      rw [← hsf, hsg, ← hj] at hbad
      exact (not_lt_of_ge hle) hbad
    refine ⟨j-m,?_⟩
    have ha := g.rebaseTail_levels r s hsg k
    have hb := f.rebaseTail_levels m s hsf (j-m)
    have he : m+(j-m) = j := by omega
    rw [he,← hj] at hb
    omega
  respects k j hlo hhi := by
    apply (O.blockFromCones_respects_iff B s _ _).1
    rw [g.rebaseTail_recover r s hsg k,f.rebaseTail_recover m s hsf j]
    apply hg.respects
    · have ha := g.tailBlock_source r s hsg k
      have hb := f.rebaseTail_levels m s hsf j
      change (g.tailBlock r s hsg k).source ≤ (f.rebaseTail m s hsf).levels j at hlo
      omega
    · have ha := g.rebaseTail_levels r s hsg k
      have hb := f.rebaseTail_levels m s hsf j
      omega

end FullScheme

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

/-- Concatenate a finite scheme and a scheme in the cone forest at its cut. -/
noncomputable def graftCones (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem) :
    O.FullScheme B where
  block k := if hk : k<n then a.block ⟨k,hk⟩ else O.blockFromCones B s (g.block (k-n))
  source_zero := by
    by_cases h : 0<n
    · simpa only [dite_eq_left h] using a.source_zero h
    · have hn : n=0 := by omega
      subst n
      rw [dite_eq_right (Nat.not_lt_zero 0),Nat.sub_zero,O.blockFromCones_source,g.source_zero,Nat.add_zero]
      exact hs.symm.trans a.cut_zero
  consecutive k := by
    by_cases h : k+1<n
    · simpa only [dite_eq_left h,dite_eq_left (show k<n by omega)] using a.consecutive k h
    · by_cases hk : k<n
      · have hn : n=k+1 := by omega
        subst n
        simp only [dite_eq_right (Nat.lt_irrefl (k+1)),Nat.sub_self,
          dite_eq_left (Nat.lt_succ_self k),O.blockFromCones_source,g.source_zero,Nat.add_zero]
        exact hs.symm.trans a.cut_succ
      · simp only [dite_eq_right h,dite_eq_right hk,O.blockFromCones_source,O.blockFromCones_finish]
        rw [show k+1-n = (k-n)+1 by omega,g.consecutive]
        omega

theorem graftCones_block_prefix (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem)
    {k : Nat} (hk : k<n) :
    (a.graftCones s hs g).block k = a.block ⟨k,hk⟩ := dite_eq_left hk

theorem graftCones_block_tail (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem)
    (k : Nat) :
    (a.graftCones s hs g).block (n+k) = O.blockFromCones B s (g.block k) := by
  change (if hk : n+k<n then a.block ⟨n+k,hk⟩ else O.blockFromCones B s (g.block (n+k-n))) = _
  simp [show ¬ n+k<n by omega,show n+k-n=k by omega]

theorem graftCones_prefix (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem) :
    (a.graftCones s hs g).approx n = a := by
  apply FiniteScheme.ext_block
  funext k
  exact a.graftCones_block_prefix s hs g k.isLt

/-- Rebasing at the graft boundary recovers the full cone scheme exactly. -/
theorem graftCones_rebaseTail (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem)
    (hc : s = ((a.graftCones s hs g).block n).source) :
    (a.graftCones s hs g).rebaseTail n s hc = g := by
  apply FullScheme.ext_block
  funext k
  apply O.blockFromCones_injective B s
  rw [FullScheme.rebaseTail_recover,a.graftCones_block_tail]

/-- Grafting a cone reduction onto a compatible finite prefix gives a
reduction of the original scheme. The retained prefix need not be
the whole prefix of the original scheme at that cut. -/
theorem graftCones_rangeSubscheme {m s : Nat} {f : O.FullScheme B}
    (hs : a.cut = s) (hf : s = (f.block m).source)
    (ha : a.RangeSubscheme (f.approx m))
    {g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem}
    (hg : g.RangeSubscheme (f.rebaseTail m s hf)) :
    (a.graftCones s hs g).RangeSubscheme f where
  levels k := by
    by_cases hk : k<n
    · obtain ⟨j,hj⟩ := ha.levels ⟨k,hk⟩
      refine ⟨j,?_⟩
      change ((a.graftCones s hs g).block k).finish = f.levels j
      rw [a.graftCones_block_prefix s hs g hk]
      exact hj
    · obtain ⟨j,hj⟩ := hg.levels (k-n)
      refine ⟨m+j,?_⟩
      have he : k = n+(k-n) := by omega
      change ((a.graftCones s hs g).block k).finish = f.levels (m+j)
      rw [he,a.graftCones_block_tail,O.blockFromCones_finish]
      change s+g.levels (k-n) = f.levels (m+j)
      rw [hj,f.rebaseTail_levels]
  respects k j hlo hhi := by
    by_cases hk : k<n
    · change f.levels j ≤ ((a.graftCones s hs g).block k).finish at hhi
      rw [a.graftCones_block_prefix s hs g hk] at hlo hhi ⊢
      exact FiniteScheme.respects_of_prefix ha ⟨k,hk⟩ j hlo hhi
    · have he : (a.graftCones s hs g).block k = O.blockFromCones B s (g.block (k-n)) := by
        conv_lhs => rw [show k = n+(k-n) by omega]
        exact a.graftCones_block_tail s hs g (k-n)
      have hjm : m ≤ j := by
        by_contra hn
        have hbad := f.finish_lt_source (show j < m by omega)
        rw [← hf] at hbad
        rw [he,O.blockFromCones_source] at hlo
        omega
      have hblock : f.block j = O.blockFromCones B s ((f.rebaseTail m s hf).block (j-m)) := by
        rw [f.rebaseTail_recover]
        congr 1
        omega
      change f.levels j ≤ ((a.graftCones s hs g).block k).finish at hhi
      change (f.block j).finish ≤ ((a.graftCones s hs g).block k).finish at hhi
      change ((a.graftCones s hs g).block k).source ≤ (f.block j).finish at hlo
      rw [he,hblock,O.blockFromCones_source,O.blockFromCones_finish] at hlo
      rw [he,hblock,O.blockFromCones_finish,O.blockFromCones_finish] at hhi
      rw [he,hblock]
      apply (O.blockFromCones_respects_iff B s _ _).2
      apply hg.respects
      · change (g.block (k-n)).source ≤ ((f.rebaseTail m s hf).block (j-m)).finish
        omega
      · change ((f.rebaseTail m s hf).block (j-m)).finish ≤ (g.block (k-n)).finish
        omega

end FiniteScheme
end OrderedForest
end BoringMilliken
