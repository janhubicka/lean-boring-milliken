import BoringMilliken.SchemeBasicChoices
import BoringMilliken.SchemeSplice

/-! # Omitted-map composition of full schemes

An interval of ambient full maps is evaluated on each source, with one
common basic map at each omitted level. The equations at adjacent levels
are expressed by ancestry at equal absolute levels so no dependent
casts are stored in the witnesses. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace ExtensionBlock

/-- At equal absolute levels, ancestry of enumerated nodes is exactly
equality of indices (after transporting across the level equality). -/
theorem ancestor_iff_index_eq {s t : Nat} (h : s = t)
    (x : Fin (O.width s)) (y : Fin (O.width t)) :
    T.Ancestor (O.enum s x) (O.enum t y) ↔ HEq x y := by
  subst t
  constructor
  · intro hx
    exact heq_of_eq ((O.enum s).injective (T.ancestor_unique _ _ _ hx (T.ancestor_refl _)))
  · intro he
    cases he
    exact T.ancestor_refl _

/-- Two presentations of the same absolute level give the same route node. -/
theorem pathAt_equal_level (g : O.ExtensionBlock B) (x : Fin (O.width g.source))
    {s t : Nat} (h : s = t) (hs : s ≤ g.finish) (ht : t ≤ g.finish) :
    T.Ancestor (O.enum s (g.pathAt x s hs)) (O.enum t (g.pathAt x t ht)) := by
  subst t
  exact T.ancestor_refl _

end ExtensionBlock

namespace FullScheme

/-- The manuscript's finite composition evaluated along its intermediate
sources. The basic maps are common choices independent of the starting
node. They are defined on full levels, so in particular on the range of
each preceding map. The start, step, and finish equations use ancestry
between nodes on equal absolute levels, i.e. literal equality. -/
structure IntervalComposition (g : O.ExtensionBlock B) (f : O.FullScheme B)
    (a b : Nat) where
  ordered : a ≤ b
  source_eq : g.source = (f.block a).source
  finish_eq : g.finish = f.levels b
  basic : ∀ j, a ≤ j → j < b → O.BasicChoice B (f.levels j)
  enter : ∀ j, j ≤ b → Fin (O.width g.source) → Fin (O.width (f.block j).source)
  start : ∀ x, T.Ancestor (O.enum g.source x) (O.enum (f.block a).source (enter a ordered x))
  step : ∀ j (haj : a ≤ j) (hjb : j < b) x,
    T.Ancestor
      (O.enum (f.levels j+1) ((basic j haj hjb).image ((f.block j).map.image (enter j hjb.le x))))
      (O.enum (f.block (j+1)).source (enter (j+1) (by omega) x))
  finish : ∀ x, T.Ancestor (O.enum (f.levels b) ((f.block b).map.image (enter b le_rfl x)))
    (O.enum g.finish (g.map.image x))

/-- Unrestricted omitted-level maps, with domain exactly the range of
each preceding map, represented by its injective source parametrization.
No boringness hypothesis appears in this witness. -/
structure RawIntervalComposition (g : O.ExtensionBlock B) (f : O.FullScheme B)
    (a b : Nat) where
  ordered : a ≤ b
  source_eq : g.source = (f.block a).source
  finish_eq : g.finish = f.levels b
  basic : ∀ j, a ≤ j → j < b → (x : Fin (O.width (f.block j).source)) →
    O.Child (f.levels j) ((f.block j).map.image x)
  enter : ∀ j, j ≤ b → Fin (O.width g.source) → Fin (O.width (f.block j).source)
  start : ∀ x, T.Ancestor (O.enum g.source x) (O.enum (f.block a).source (enter a ordered x))
  step : ∀ j (haj : a ≤ j) (hjb : j < b) x,
    T.Ancestor
      (O.enum (f.levels j+1) ((O.toLevelEvolution B).target (f.levels j)
        ((f.block j).map.image (enter j hjb.le x)) (basic j haj hjb (enter j hjb.le x))))
      (O.enum (f.block (j+1)).source (enter (j+1) (by omega) x))
  finish : ∀ x, T.Ancestor (O.enum (f.levels b) ((f.block b).map.image (enter b le_rfl x)))
    (O.enum g.finish (g.map.image x))

namespace IntervalComposition

/-- Restrict each completed full basic choice to the required range. -/
noncomputable def toRaw {g : O.ExtensionBlock B} {f : O.FullScheme B} {a b : Nat}
    (c : IntervalComposition g f a b) : RawIntervalComposition g f a b where
  ordered := c.ordered
  source_eq := c.source_eq
  finish_eq := c.finish_eq
  basic j hj hk x := (c.basic j hj hk).child ((f.block j).map.image x)
  enter := c.enter
  start := c.start
  step := c.step
  finish := c.finish

end IntervalComposition

namespace RawIntervalComposition


/-- Evaluation of a composition implies range comparison at every crossed
map. No boringness of the intermediate maps is needed in this direction. -/
theorem respects {g : O.ExtensionBlock B} {f : O.FullScheme B} {a b : Nat}
    (c : RawIntervalComposition g f a b) (j : Nat) (haj : a ≤ j) (hjb : j ≤ b) :
    g.Respects (f.block j) := by
  intro x
  refine ⟨c.enter j hjb x,?_⟩
  have chain (k : Nat) (hjk : j ≤ k) (hkb : k ≤ b) :
      T.Ancestor (O.enum (f.levels j) ((f.block j).map.image (c.enter j hjb x)))
        (O.enum (f.levels k) ((f.block k).map.image (c.enter k hkb x))) := by
    induction k,hjk using Nat.le_induction with
    | base => exact T.ancestor_refl _
    | succ k hjk ih =>
      have hk : k < b := by omega
      have hnext : T.Ancestor (O.enum (f.levels k) ((f.block k).map.image (c.enter k hk.le x)))
          (O.enum (f.levels k+1) ((O.toLevelEvolution B).target (f.levels k)
            ((f.block k).map.image (c.enter k hk.le x))
            (c.basic k (haj.trans hjk) hk (c.enter k hk.le x)))) := by
        let z : Fin (O.width (f.levels k)) := (f.block k).map.image (c.enter k hk.le x)
        let u : O.Child (f.levels k) z := c.basic k (haj.trans hjk) hk (c.enter k hk.le x)
        change T.Ancestor (O.enum (f.levels k) z) (O.enum (f.levels k+1) ((O.toLevelEvolution B).target (f.levels k) z u))
        exact (O.target_node B (f.levels k) z u).symm ▸ T.ancestor_next _ u
      exact T.ancestor_trans (ih hk.le)
        (T.ancestor_trans hnext
          (T.ancestor_trans (c.step k (haj.trans hjk) hk x)
            ((f.block (k+1)).map.image_descends _)))
  exact T.ancestor_trans (chain b hjb le_rfl) (c.finish x)

end RawIntervalComposition

theorem IntervalComposition.respects {g : O.ExtensionBlock B} {f : O.FullScheme B}
    {a b : Nat} (c : IntervalComposition g f a b) (j : Nat) (haj : a ≤ j) (hjb : j ≤ b) :
    g.Respects (f.block j) := c.toRaw.respects j haj hjb

/-- The range test produces actual simultaneous boring choices and an
evaluation of the entire finite composition. -/
theorem intervalComposition_of_respects (g : O.ExtensionBlock B) (f : O.FullScheme B)
    (a b : Nat) (hab : a ≤ b) (hs : g.source = (f.block a).source)
    (ht : g.finish = f.levels b)
    (hr : ∀ j, a ≤ j → j ≤ b → g.Respects (f.block j)) :
    Nonempty (IntervalComposition g f a b) := by
  have finish_le (j : Nat) (hj : j ≤ b) : f.levels j ≤ g.finish := by
    rw [ht]
    exact f.levels_strict.monotone hj
  have source_le (j : Nat) (hj : j ≤ b) : (f.block j).source ≤ g.finish :=
    (f.source_le_finish j).trans (finish_le j hj)
  have opts (j : Nat) (haj : a ≤ j) (hjb : j < b) :
      ∃ p : O.BasicChoice B (f.levels j), ∀ x : Fin (O.width g.source),
        p.image (g.pathAt x (f.levels j) (finish_le j hjb.le)) =
          g.pathAt x (f.levels j+1) (by rw [ht]; have h := f.levels_strict hjb; omega) := by
    apply g.exists_basicChoice
    · rw [hs]
      exact (f.source_strict.monotone haj).trans (f.source_le_finish j)
    · rw [ht]
      exact f.levels_strict hjb
  let p := fun j haj hjb => Classical.choose (opts j haj hjb)
  let en := fun j hj x => g.pathAt x (f.block j).source (source_le j hj)
  refine ⟨⟨hab,hs,ht,p,en,?_,?_,?_⟩⟩
  · intro x
    change T.Ancestor (O.enum g.source x) (O.enum (f.block a).source
      (g.pathAt x (f.block a).source _))
    have h := g.pathAt_equal_level x hs (by change g.source ≤ g.source + g.gap; omega) (source_le a hab)
    rw [g.pathAt_start x] at h
    exact h
  · intro j haj hjb x
    have hm := (ExtensionBlock.respects_iff_traverses (finish_le j hjb.le)).mp
      (hr j haj hjb.le) x
    have hp := Classical.choose_spec (opts j haj hjb) x
    change T.Ancestor (O.enum (f.levels j+1) ((p j haj hjb).image
      ((f.block j).map.image (g.pathAt x (f.block j).source _))))
      (O.enum (f.block (j+1)).source (g.pathAt x (f.block (j+1)).source _))
    have he : (p j haj hjb).image ((f.block j).map.image (g.pathAt x (f.block j).source _)) =
      g.pathAt x (f.levels j+1) _ :=
      (congrArg (p j haj hjb).image hm).trans hp
    rw [he]
    exact g.pathAt_equal_level x (f.consecutive j).symm _ _
  · intro x
    have hm := (ExtensionBlock.respects_iff_traverses (finish_le b le_rfl)).mp
      (hr b hab le_rfl) x
    change T.Ancestor (O.enum (f.levels b) ((f.block b).map.image
      (g.pathAt x (f.block b).source _))) (O.enum g.finish (g.map.image x))
    exact (congrArg (O.enum (f.levels b)) hm) ▸ g.pathAt_ancestor x (f.levels b) _

/-- The first ambient block in the composition for a retained index. -/
def firstIndex (μ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => μ k+1

/-- The omitted-map comparison with simultaneous boring basic choices. -/
def CompositionSubscheme (g f : O.FullScheme B) : Prop :=
  ∃ μ : Nat → Nat, StrictMono μ ∧ ∀ k,
    Nonempty (IntervalComposition (g.block k) f (firstIndex μ k) (μ k))

/-- The infinite range comparison is precisely the omitted-level
composition comparison with boring intermediate maps. -/
theorem rangeSubscheme_iff_composition {g f : O.FullScheme B} :
    g.RangeSubscheme f ↔ g.CompositionSubscheme f := by
  constructor
  · intro h
    choose μ hm using h.levels
    have hμ : StrictMono μ := by
      intro i j hij
      apply f.levels_strict.lt_iff_lt.mp
      rw [← hm i,← hm j]
      exact g.levels_strict hij
    refine ⟨μ,hμ,?_⟩
    intro k
    have hab : firstIndex μ k ≤ μ k := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k => exact Nat.succ_le_of_lt (hμ (Nat.lt_succ_self k))
    have hs : (g.block k).source = (f.block (firstIndex μ k)).source := by
      cases k with
      | zero => rw [g.source_zero, firstIndex, f.source_zero]
      | succ k =>
        rw [g.consecutive,firstIndex,f.consecutive]
        exact congrArg (·+1) (hm k)
    apply intervalComposition_of_respects _ _ _ _ hab hs (hm k)
    intro j hj hj'
    apply h.respects k j
    · rw [hs]
      exact (f.source_strict.monotone hj).trans (f.source_le_finish j)
    · rw [hm k]
      exact f.levels_strict.monotone hj'
  · rintro ⟨μ,hμ,h⟩
    constructor
    · intro k
      exact ⟨μ k,(h k).some.finish_eq⟩
    · intro k j hs ht
      let c := (h k).some
      apply c.respects j
      · by_contra hn
        have hbad := f.finish_lt_source (show j < firstIndex μ k by omega)
        rw [← c.source_eq] at hbad
        exact (not_lt_of_ge hs) hbad
      · change f.levels j ≤ (g.block k).finish at ht
        rw [c.finish_eq] at ht
        exact f.levels_strict.le_iff_le.mp ht

/-- The unrestricted comparison from the manuscript. -/
def RawCompositionSubscheme (g f : O.FullScheme B) : Prop :=
  ∃ μ : Nat → Nat, StrictMono μ ∧ ∀ k,
    Nonempty (RawIntervalComposition (g.block k) f (firstIndex μ k) (μ k))

/-- The manuscript's omitted-level relation agrees with the range order,
and hence admits simultaneous boring basic choices. -/
theorem rangeSubscheme_iff_rawComposition {g f : O.FullScheme B} :
    g.RangeSubscheme f ↔ g.RawCompositionSubscheme f := by
  constructor
  · intro h
    obtain ⟨μ,hμ,h⟩ := rangeSubscheme_iff_composition.mp h
    exact ⟨μ,hμ,fun k => ⟨(h k).some.toRaw⟩⟩
  · rintro ⟨μ,hμ,h⟩
    constructor
    · intro k
      exact ⟨μ k,(h k).some.finish_eq⟩
    · intro k j hs ht
      let c := (h k).some
      apply c.respects j
      · by_contra hn
        have hbad := f.finish_lt_source (show j < firstIndex μ k by omega)
        rw [← c.source_eq] at hbad
        exact (not_lt_of_ge hs) hbad
      · change f.levels j ≤ (g.block k).finish at ht
        rw [c.finish_eq] at ht
        exact f.levels_strict.le_iff_le.mp ht

theorem rawComposition_iff_composition {g f : O.FullScheme B} :
    g.RawCompositionSubscheme f ↔ g.CompositionSubscheme f :=
  rangeSubscheme_iff_rawComposition.symm.trans rangeSubscheme_iff_composition

end FullScheme
end OrderedForest
end BoringMilliken
