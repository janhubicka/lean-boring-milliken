import BoringMilliken.SchemeRelativeProjection

/-! # Monotonicity of the projection

An ambient range condition along the ancestor route characterizes
membership in the projected subtree at every selected level. In
particular, the scheme order preserves projected carrier inclusion. -/
namespace BoringMilliken
namespace Forest

variable {d : Nat} {T : Forest d}

/-- Ancestors of the same endpoint are ordered by their levels. -/
theorem ancestor_of_common_descendant {s t u : Nat}
    {x : T.Level s} {y : T.Level t} {z : T.Level u}
    (hst : s ≤ t) (hx : T.Ancestor x z) (hy : T.Ancestor y z) :
    T.Ancestor x y := by
  rcases x with ⟨i,⟨x,hxL⟩⟩
  rcases y with ⟨j,⟨y,hyL⟩⟩
  rcases z with ⟨k,⟨z,hzL⟩⟩
  obtain ⟨hi,hxz⟩ := hx
  obtain ⟨hj,hyz⟩ := hy
  cases hi
  cases hj
  refine ⟨rfl,?_⟩
  rcases le_total_of_directed hxz hyz with hyx | hxy
  · rcases hyx.eq_or_lt with he | hlt
    · exact he.ge
    · change y < x at hlt
      have h := (T i).level_lt hlt
      omega
  · exact hxy

end Forest

namespace OrderedForest
open Milliken.GeneralTree
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

/-- All points of the root-map range belong to the projected root level. -/
theorem projection_root_range (f : O.FullScheme B) (a : Fin (O.width (f.block 0).source)) :
    let z := O.enum (f.levels 0) ((f.block 0).map.image a)
    z.2.1 ∈ (f.projection z.1).sourceLevel 0 := by
  rcases he : O.enum (f.levels 0) ((f.block 0).map.image a) with ⟨i,⟨z,hz⟩⟩
  change z ∈ (f.projection i).sourceLevel 0
  have hr := (f.projection i).root_mem
  have hroot : (f.projection i).root ∈ (f.projection i).sourceLevel 0 := by
    rw [(f.projection i).sourceLevel_zero_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨b,hb⟩ := f.projection_node_in_range 0 i _ hroot
  have ha := (f.block 0).map.image_descends a
  have hb' := (f.block 0).map.image_descends b
  change T.Ancestor (O.enum (f.block 0).source a)
    (O.enum (f.levels 0) ((f.block 0).map.image a)) at ha
  rw [he] at ha
  change T.Ancestor (O.enum (f.block 0).source b)
    (O.enum (f.levels 0) ((f.block 0).map.image b)) at hb'
  rw [hb,Equiv.apply_symm_apply] at hb'
  have hab : a = b := by
    apply (O.enum _).injective
    have hcomp : (O.enum (f.block 0).source a).1 =
        (O.enum (f.block 0).source b).1 := ha.1.trans hb'.1.symm
    rcases hA : O.enum (f.block 0).source a with ⟨j,⟨x,hx⟩⟩
    rcases hB : O.enum (f.block 0).source b with ⟨k,⟨y,hy⟩⟩
    simp only [hA,hB] at hcomp
    change j = k at hcomp
    subst k
    have hx0 : x = (⊥ : T j) :=
      (T j).eq_of_le_of_level_eq bot_le ((T j).level_root.trans (hx.trans f.source_zero).symm) |>.symm
    have hy0 : y = (⊥ : T j) :=
      (T j).eq_of_le_of_level_eq bot_le ((T j).level_root.trans (hy.trans f.source_zero).symm) |>.symm
    subst x
    subst y
    rfl
  subst a
  rw [hb,Equiv.apply_symm_apply] at he
  have hz' : z = (f.projection i).root := by
    cases he
    rfl
  exact hz'.symm ▸ hroot

/-- The range of the next block above a projected node stays in the
projection, since its source is an immediate child of that node. -/
theorem projection_step_range (f : O.FullScheme B) (n : Nat) (i : Fin d)
    (x : T i) (hx : x ∈ (f.projection i).sourceLevel n)
    (a : Fin (O.width (f.block (n+1)).source))
    (ha : T.Ancestor (⟨i,⟨x,hx.2⟩⟩ : T.Level (f.levels n))
      (O.enum (f.levels (n+1)) ((f.block (n+1)).map.image a))) :
    let z := O.enum (f.levels (n+1)) ((f.block (n+1)).map.image a)
    z.2.1 ∈ (f.projection z.1).sourceLevel (n+1) := by
  let b := f.block (n+1)
  have haa := b.map.image_descends a
  have hsrc : f.levels n ≤ b.source := by
    change f.levels n ≤ (f.block (n+1)).source
    rw [f.consecutive n]
    exact Nat.le_succ _
  have hxa := Forest.ancestor_of_common_descendant hsrc ha haa
  rcases he : O.enum (b.source) a with ⟨j,⟨y,hy⟩⟩
  rw [he] at hxa haa
  obtain ⟨hij,hxy⟩ := hxa
  change i = j at hij
  subst j
  have hyl : (T i).level y = f.levels n+1 := hy.trans (f.consecutive n)
  have hxl : (T i).level x = f.levels n := hx.2
  have hcov : x ⋖ y := by
    have hne : x ≠ y := by
      intro h
      rw [← h,hxl] at hyl
      omega
    refine ⟨lt_of_le_of_ne hxy hne,?_⟩
    intro w hxw hwy
    have h₁ := (T i).level_lt hxw
    have h₂ := (T i).level_lt hwy
    omega
  obtain ⟨q,hq,huniq⟩ := (f.projection i).successor_unique n x hx.1 hx.2 y hcov
  have hq' : q ∈ (f.projection i).sourceLevel (n+1) := ⟨hq.1,hq.2.1⟩
  obtain ⟨c,hc⟩ := f.projection_node_in_range (n+1) i q hq'
  have hcc := b.map.image_descends c
  change T.Ancestor (O.enum b.source c)
    (O.enum (f.levels (n+1)) ((f.block (n+1)).map.image c)) at hcc
  rw [hc,Equiv.apply_symm_apply] at hcc
  have hyq : T.Ancestor (O.enum b.source a) (⟨i,⟨q,hq'.2⟩⟩ : T.Level (f.levels (n+1))) := by
    rw [he]
    exact ⟨rfl,hq.2.2⟩
  have hac : a = c := (O.enum _).injective (T.ancestor_unique _ _ _ hyq hcc)
  subst c
  rw [hc,Equiv.apply_symm_apply]
  exact hq'

/-- Membership on a selected level is characterized by the ranges of
all earlier blocks along the unique ancestor route. -/
theorem projection_of_earlier_ranges (f : O.FullScheme B) (k : Nat)
    (z : T.Level (f.levels k))
    (h : ∀ j, j ≤ k → ∃ a : Fin (O.width (f.block j).source),
      T.Ancestor (O.enum (f.levels j) ((f.block j).map.image a)) z) :
    z.2.1 ∈ (f.projection z.1).sourceLevel k := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := h 0 le_rfl
    have he := T.ancestor_unique _ _ _ ha (T.ancestor_refl z)
    rw [← he]
    exact f.projection_root_range a
  | succ k ih =>
    obtain ⟨a,ha⟩ := h (k+1) le_rfl
    obtain ⟨b,hb⟩ := h k (Nat.le_succ k)
    let w := O.enum (f.levels k) ((f.block k).map.image b)
    have hw : w.2.1 ∈ (f.projection w.1).sourceLevel k := by
      apply ih w
      intro j hj
      obtain ⟨c,hc⟩ := h j (hj.trans (Nat.le_succ k))
      exact ⟨c,Forest.ancestor_of_common_descendant (f.levels_strict.monotone hj) hc hb⟩
    have hwz := Forest.ancestor_of_common_descendant
      (f.levels_strict.monotone (Nat.le_succ k)) hb ha
    change T.Ancestor w _ at hwz
    rcases hW : w with ⟨i,⟨x,hx⟩⟩
    rw [hW] at hw hwz
    have he := T.ancestor_unique _ _ _ ha (T.ancestor_refl z)
    rw [← he]
    exact f.projection_step_range k i x hw a hwz

/-- A projected node of a subscheme has an ancestor in every earlier
range of the ambient scheme, including ranges skipped by the subscheme. -/
theorem projection_respects_earlier {g f : O.FullScheme B} (hg : g.RangeSubscheme f)
    (k : Nat) (i : Fin d) (z : T i) (hz : z ∈ (g.projection i).sourceLevel k)
    (j : Nat) (hj : f.levels j ≤ g.levels k) :
    ∃ a : Fin (O.width (f.block j).source),
      T.Ancestor (O.enum (f.levels j) ((f.block j).map.image a))
        (⟨i,⟨z,hz.2⟩⟩ : T.Level (g.levels k)) := by
  induction k generalizing z with
  | zero =>
    obtain ⟨b,hb⟩ := g.projection_node_in_range 0 i z hz
    obtain ⟨a,ha⟩ := hg.respects 0 j (by rw [g.source_zero]; omega) hj b
    change T.Ancestor (O.enum (f.levels j) ((f.block j).map.image a))
      (O.enum (g.levels 0) ((g.block 0).map.image b)) at ha
    rw [hb,Equiv.apply_symm_apply] at ha
    exact ⟨a,ha⟩
  | succ k ih =>
    by_cases h : f.levels j ≤ g.levels k
    · obtain ⟨y,hy,hyz⟩ := (g.projection i).exists_sourceLevel_ancestor (Nat.le_succ k) hz
      obtain ⟨a,ha⟩ := ih y hy h
      exact ⟨a,T.ancestor_trans ha (show T.Ancestor
        (⟨i,⟨y,hy.2⟩⟩ : T.Level (g.levels k))
        (⟨i,⟨z,hz.2⟩⟩ : T.Level (g.levels (k+1))) from ⟨rfl,hyz⟩)⟩
    · obtain ⟨b,hb⟩ := g.projection_node_in_range (k+1) i z hz
      obtain ⟨a,ha⟩ := hg.respects (k+1) j (by rw [g.consecutive k]; change g.levels k + 1 ≤ f.levels j; omega) hj b
      change T.Ancestor (O.enum (f.levels j) ((f.block j).map.image a))
        (O.enum (g.levels (k+1)) ((g.block (k+1)).map.image b)) at ha
      rw [hb,Equiv.apply_symm_apply] at ha
      exact ⟨a,ha⟩

/-- Forward monotonicity of the projection of infinite schemes. -/
theorem projection_mono {g f : O.FullScheme B} (hg : g.RangeSubscheme f) :
    ∀ i, (g.projection i).carrier ⊆ (f.projection i).carrier := by
  intro i x hx
  obtain ⟨k,hk⟩ := (g.projection i).carrier_levels x hx
  obtain ⟨b,hb⟩ := hg.levels k
  let z : T.Level (f.levels b) := ⟨i,⟨x,hk.trans hb⟩⟩
  have h := f.projection_of_earlier_ranges b z (by
    intro j hj
    obtain ⟨a,ha⟩ := projection_respects_earlier hg k i x ⟨hx,hk⟩ j
      ((f.levels_strict.monotone hj).trans hb.symm.le)
    exact ⟨a,ha.1,ha.2⟩)
  exact h.1

end FullScheme
end OrderedForest
end BoringMilliken
