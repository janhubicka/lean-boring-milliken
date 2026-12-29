import BoringMilliken.DensityRootedCone
import Milliken.GeneralTree.Ancestry

/-! # Glue synchronized strong subtrees of the immediate-successor cones

The construction is infinite. Its first k+1 levels consequently also
realize the finite height induction when only the first k levels of the
cone subtrees were prescribed. -/

namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

variable (U : AmbientTree) {j : ℕ} (x : NodeLevel U j)

/-- Actual immediate successors, represented in the next level. -/
abbrev RootChild := {y : NodeLevel U (j+1) // treeParent U j y = x}

theorem rootChild_covBy (a : RootChild U x) : x.val ⋖ a.val.val :=
  (treeChildEquiv U j x a).property

theorem rootChild_eq_of_below {a b : RootChild U x} {z : U}
    (ha : a.val.val ≤ z) (hb : b.val.val ≤ z) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  have hc : a.val.val ≤ b.val.val ∨ b.val.val ≤ a.val.val := le_total_of_directed hb ha
  rcases hc with h | h
  · have hh := U.eq_of_le_of_level_eq h (a.val.property.trans b.val.property.symm)
    exact hh
  · have hh := U.eq_of_le_of_level_eq h (b.val.property.trans a.val.property.symm)
    exact hh.symm

/-- Prepending the root shifts all selected levels by one plus its height. -/
def gluedLevels (j : ℕ) (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => j
  | k+1 => j+1+l k

theorem gluedLevels_strict {l : ℕ → ℕ} (hl : StrictMono l) :
    StrictMono (gluedLevels j l) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [gluedLevels]; omega
  | succ k =>
    have h := hl (Nat.lt_succ_self k)
    simpa [gluedLevels] using Nat.add_lt_add_left h (j+1)

variable (P : ∀ a : RootChild U x, StrongSubtree (rootedCone U a.val))

/-- The selected frontiers are a singleton root followed by a disjoint
union of images of the corresponding cone frontiers. -/
def gluedFrontier : ℕ → Set U
  | 0 => {x.val}
  | k+1 => {z | ∃ (a : RootChild U x) (w : rootedCone U a.val),
      w ∈ (P a).sourceLevel k ∧ rootedConeMap U a.val w = z}

variable (l : ℕ → ℕ) (hs : ∀ a, (P a).levels = l)

include hs in
theorem gluedFrontier_level (k : ℕ) {z : U} (hz : z ∈ gluedFrontier U x P k) :
    U.level z = gluedLevels j l k := by
  cases k with
  | zero =>
    have he : z = x.val := hz
    rw [he,x.property]
    rfl
  | succ k =>
    obtain ⟨a,w,hw,rfl⟩ := hz
    rw [rootedConeMap_level, hw.2, hs a]
    rfl

theorem gluedFrontier_above (k : ℕ) {z : U} (hz : z ∈ gluedFrontier U x P k) :
    x.val ≤ z := by
  cases k with
  | zero =>
    have he : z = x.val := hz
    rw [he]
  | succ k =>
    obtain ⟨a,w,hw,rfl⟩ := hz
    exact (rootChild_covBy U x a).le.trans (rootedConeMap_above U a.val w)

/-- Exact predecessor existence in the glued forest. -/
theorem gluedFrontier_predecessor (k : ℕ) {z : U}
    (hz : z ∈ gluedFrontier U x P (k+1)) :
    ∃ w ∈ gluedFrontier U x P k, w ≤ z := by
  cases k with
  | zero =>
    exact ⟨x.val,rfl,gluedFrontier_above U x P 1 hz⟩
  | succ k =>
    obtain ⟨a,w,hw,rfl⟩ := hz
    obtain ⟨v,hv,hvl,hvw⟩ := (P a).predecessor_exists k w hw.1 hw.2
    exact ⟨rootedConeMap U a.val v,⟨a,v,⟨hv,hvl⟩,rfl⟩,
      (rootedConeMap_le_iff U a.val v w).mpr hvw⟩

/-- Exact successor uniqueness, including the first transition from the
new root to the cone subtrees. -/
theorem gluedFrontier_successor (k : ℕ) {z : U} (hz : z ∈ gluedFrontier U x P k)
    (y : U) (hzy : z ⋖ y) :
    ∃! w : U, w ∈ gluedFrontier U x P (k+1) ∧ y ≤ w := by
  cases k with
  | zero =>
    have he : z = x.val := hz
    subst z
    let a : RootChild U x := (treeChildEquiv U j x).symm ⟨y,hzy⟩
    have hay : a.val.val = y := rfl
    refine ⟨rootedConeMap U a.val (P a).root, ⟨⟨a,(P a).root,
      ⟨(P a).root_mem,(P a).root_level⟩,rfl⟩,?_⟩,?_⟩
    · exact hay ▸ rootedConeMap_above U a.val (P a).root
    · rintro w ⟨hw,hyw⟩
      obtain ⟨b,v,hv,rfl⟩ := hw
      have hab : a = b := rootChild_eq_of_below U x (hay.symm ▸ hyw)
        (rootedConeMap_above U b.val v)
      subst b
      have hroot : v = (P a).root :=
        ((rootedCone U a.val).eq_of_le_of_level_eq ((P a).root_below v hv.1)
          ((P a).root_level.trans hv.2.symm)).symm
      rw [hroot]
  | succ k =>
    obtain ⟨a,u,hu,rfl⟩ := hz
    have ha : a.val.val ≤ y := (rootedConeMap_above U a.val u).trans hzy.le
    obtain ⟨v,hv⟩ := (rootedConeMap_range U a.val y).2 ha
    have hcov : u ⋖ v := (rootedConeMap_covBy_iff U a.val u v).mp
      (hv.symm ▸ hzy)
    obtain ⟨w,hw,huniq⟩ := (P a).successor_unique k u hu.1 hu.2 v hcov
    refine ⟨rootedConeMap U a.val w,⟨⟨a,w,⟨hw.1,hw.2.1⟩,rfl⟩,?_⟩,?_⟩
    · rw [← hv]
      exact (rootedConeMap_le_iff U a.val v w).mpr hw.2.2
    · rintro w' ⟨hw',hyw'⟩
      obtain ⟨b,w',hw',rfl⟩ := hw'
      have hab : a = b := rootChild_eq_of_below U x (ha.trans hyw')
        (rootedConeMap_above U b.val w')
      subst b
      have hle : v ≤ w' := (rootedConeMap_le_iff U a.val v w').mp (hv.symm ▸ hyw')
      rw [huniq w' ⟨hw'.1,hw'.2,hle⟩]

/-- Gluing on the given common level function produces a genuine
infinite strong subtree of the original ambient tree. -/
noncomputable def gluedStrongTree (hl : StrictMono l) : StrongSubtree U where
  levels := gluedLevels j l
  levels_strictMono := gluedLevels_strict hl
  carrier := ⋃ k : ℕ, gluedFrontier U x P k
  root := x.val
  root_mem := Set.mem_iUnion.mpr ⟨0,rfl⟩
  root_level := x.property
  root_below z hz := by
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    exact gluedFrontier_above U x P k hk
  carrier_levels z hz := by
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    exact ⟨k,gluedFrontier_level U x P l hs k hk⟩
  predecessor_exists k z hz hlev := by
    obtain ⟨k',hk'⟩ := Set.mem_iUnion.mp hz
    have he : k' = k+1 := (gluedLevels_strict hl).injective
      ((gluedFrontier_level U x P l hs k' hk').symm.trans hlev)
    subst k'
    obtain ⟨w,hw,hwz⟩ := gluedFrontier_predecessor U x P k hk'
    exact ⟨w,Set.mem_iUnion.mpr ⟨k,hw⟩,gluedFrontier_level U x P l hs k hw,hwz⟩
  successor_unique k z hz hlev y hzy := by
    obtain ⟨k',hk'⟩ := Set.mem_iUnion.mp hz
    have he : k' = k := (gluedLevels_strict hl).injective
      ((gluedFrontier_level U x P l hs k' hk').symm.trans hlev)
    subst k'
    obtain ⟨w,hw,huniq⟩ := gluedFrontier_successor U x P k hk' y hzy
    refine ⟨w,⟨Set.mem_iUnion.mpr ⟨k+1,hw.1⟩,
      gluedFrontier_level U x P l hs (k+1) hw.1,hw.2⟩,?_⟩
    intro w' hw'
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hw'.1
    have he : m = k+1 := (gluedLevels_strict hl).injective
      ((gluedFrontier_level U x P l hs m hm).symm.trans hw'.2.1)
    subst m
    exact huniq w' ⟨hm,hw'.2.2⟩

/-- The selected levels of the glued tree have exactly the desired
frontiers, with neither missing nor extraneous nodes. -/
theorem gluedStrongTree_sourceLevel (hl : StrictMono l) (k : ℕ) :
    (gluedStrongTree U x P l hs hl).sourceLevel k = gluedFrontier U x P k := by
  ext z
  constructor
  · rintro ⟨hz,hlev⟩
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hz
    have he : m = k := (gluedLevels_strict hl).injective
      ((gluedFrontier_level U x P l hs m hm).symm.trans hlev)
    exact he ▸ hm
  · intro hz
    exact ⟨Set.mem_iUnion.mpr ⟨k,hz⟩,gluedFrontier_level U x P l hs k hz⟩

end BoringMilliken.Density
