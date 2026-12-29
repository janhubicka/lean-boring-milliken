import BoringMilliken.FiniteScheme
import Milliken.GeneralTree.Extensionality

/-! # Range/ancestor comparison for full extension schemes

A candidate subscheme is compared using the ranges of the maps it
crosses: each of its final nodes must have an ancestor in every crossed
ambient map's range. This formulation is useful because actual endpoint
paths are unique. The equivalence to the manuscript's composition with
intermediate basic maps will be checked separately. -/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace ExtensionBlock

/-- All endpoints of `g` descend from endpoints of `f`. -/
def Respects (g f : O.ExtensionBlock B) : Prop :=
  ∀ a : Fin (O.width g.source), ∃ b : Fin (O.width f.source),
    T.Ancestor (O.enum f.finish (f.map.image b)) (O.enum g.finish (g.map.image a))

theorem respects_refl (f : O.ExtensionBlock B) : f.Respects f :=
  fun a => ⟨a, T.ancestor_refl _⟩

theorem respects_trans {h g f : O.ExtensionBlock B}
    (hg : h.Respects g) (gf : g.Respects f) : h.Respects f := by
  intro a
  obtain ⟨b,hb⟩ := hg a
  obtain ⟨c,hc⟩ := gf b
  exact ⟨c,T.ancestor_trans hc hb⟩

/-- On the same source and target levels, range inclusion already implies
equality of full maps. The source of a range node is its unique ancestor
at the source level. -/
theorem eq_of_respects_of_levels {g f : O.ExtensionBlock B}
    (h : g.Respects f) (hs : g.source = f.source) (ht : g.finish = f.finish) :
    g = f := by
  cases g with
  | mk s k g =>
    cases f with
    | mk t l f =>
      dsimp at hs
      subst t
      have hk : k = l := by
        change s+k = s+l at ht
        omega
      subst l
      congr 1
      apply FullExtensionMap.ext_image
      funext a
      obtain ⟨b,hb⟩ := h a
      have he : O.enum (s+k) (f.image b) = O.enum (s+k) (g.image a) :=
        T.ancestor_unique _ _ _ hb (T.ancestor_refl _)
      have ha := f.image_descends b
      rw [he] at ha
      have hab := (O.enum s).injective (T.ancestor_unique _ _ _ ha (g.image_descends a))
      subst b
      exact (O.enum (s+k)).injective he.symm

end ExtensionBlock

namespace FullScheme

/-- Range-ancestor version of the subscheme comparison. We keep it named
explicitly until its equivalence with the omitted-map definition is proved. -/
structure RangeSubscheme (g f : O.FullScheme B) : Prop where
  levels : ∀ k, ∃ j, g.levels k = f.levels j
  respects : ∀ k j, (g.block k).source ≤ f.levels j → f.levels j ≤ g.levels k →
    (g.block k).Respects (f.block j)

theorem index_eq_of_interval (f : O.FullScheme B) {k j : Nat}
    (hs : (f.block k).source ≤ f.levels j) (ht : f.levels j ≤ f.levels k) : j = k := by
  have hjk : j ≤ k := f.levels_strict.le_iff_le.mp ht
  cases k with
  | zero => omega
  | succ k =>
    rw [f.consecutive k] at hs
    change f.levels k + 1 ≤ f.levels j at hs
    have hkj : k < j := f.levels_strict.lt_iff_lt.mp (by omega)
    omega

theorem rangeSubscheme_refl (f : O.FullScheme B) : f.RangeSubscheme f where
  levels k := ⟨k,rfl⟩
  respects k j hs ht := by
    have he := f.index_eq_of_interval hs ht
    subst j
    exact ExtensionBlock.respects_refl _

/-- Choose the unique block covering a given intermediate level below an
existing target. Only strict increase and the exact domain-level rule
are used. -/
theorem exists_covering_block (f : O.FullScheme B) (t j₀ : Nat)
    (ht : t ≤ f.levels j₀) :
    ∃ j, (f.block j).source ≤ t ∧ t ≤ f.levels j ∧ j ≤ j₀ := by
  let h : ∃ j, t ≤ f.levels j := ⟨j₀,ht⟩
  let j := Nat.find h
  have hj : t ≤ f.levels j := Nat.find_spec h
  have hj₀ : j ≤ j₀ := Nat.find_min' h ht
  refine ⟨j, ?_, hj, hj₀⟩
  cases he : j with
  | zero => rw [f.source_zero]; omega
  | succ k =>
    rw [f.consecutive k]
    have hn : ¬ t ≤ f.levels k := Nat.find_min h (by omega)
    change f.levels k + 1 ≤ t
    omega

theorem rangeSubscheme_trans {h g f : O.FullScheme B}
    (hg : h.RangeSubscheme g) (gf : g.RangeSubscheme f) : h.RangeSubscheme f where
  levels k := by
    obtain ⟨j,hj⟩ := hg.levels k
    obtain ⟨i,hi⟩ := gf.levels j
    exact ⟨i,hj.trans hi⟩
  respects k i hs ht := by
    obtain ⟨j₀,hj₀⟩ := hg.levels k
    obtain ⟨j,hjs,hjt,hjj₀⟩ := g.exists_covering_block (f.levels i) j₀ (by rwa [← hj₀])
    have h₁ : (h.block k).source ≤ g.levels j := hs.trans hjt
    have h₂ : g.levels j ≤ h.levels k := (g.levels_strict.monotone hjj₀).trans (hj₀.symm.le)
    exact ExtensionBlock.respects_trans (hg.respects k j h₁ h₂) (gf.respects j i hjs hjt)

/-- A mutual range comparison fixes all target levels and every map, not
just the projected strong subtree. -/
theorem rangeSubscheme_antisymm {g f : O.FullScheme B}
    (gf : g.RangeSubscheme f) (fg : f.RangeSubscheme g) : g = f := by
  have he : g.levels = f.levels := by
    apply Milliken.GeneralTree.strictMono_eq_of_range_eq g.levels_strict f.levels_strict
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨j,hj⟩ := gf.levels k
      exact ⟨j,hj.symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨k,hk⟩ := fg.levels j
      exact ⟨k,hk.symm⟩
  apply ext_block
  funext k
  have ht : (g.block k).finish = (f.block k).finish := congrFun he k
  have hs : (g.block k).source = (f.block k).source := by
    cases k with
    | zero => rw [g.source_zero,f.source_zero]
    | succ k =>
      rw [g.consecutive k,f.consecutive k]
      exact congrArg (· + 1) (congrFun he k)
  apply ExtensionBlock.eq_of_respects_of_levels _ hs ht
  apply gf.respects k k
  · rw [← he]
    change (g.block k).source ≤ (g.block k).source + (g.block k).gap
    omega
  · rw [← he]

end FullScheme
end OrderedForest
end BoringMilliken
