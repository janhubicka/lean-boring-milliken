import BoringMilliken.SchemeCompression

/-! # Assembling arbitrary retained intervals

Unlike the envelope compression, the first retained index need not be
zero, and the omitted choices can be independently prescribed in each
interval. We also evaluate a composition witness as the actual full map.
-/
namespace BoringMilliken.OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

theorem castLevel_val {s t : Nat} (e : s = t) (x : Fin (O.width s)) :
    (O.castLevel e x).val = x.val := by subst t; rfl

theorem index_val_of_heq {s t : Nat} (e : s = t) (x : Fin (O.width s))
    (y : Fin (O.width t)) (h : HEq x y) : x.val = y.val := by
  subst t
  exact congrArg Fin.val (eq_of_heq h)

namespace FullScheme

variable (f : O.FullScheme B)

/-- A scheme obtained by composing precisely the crossed blocks in each
interval of a strictly increasing sequence, including the first one. -/
noncomputable def intervalScheme (μ : Nat → Nat) (hμ : StrictMono μ)
    (q : ∀ (_k : Nat) (j : Nat), O.BasicChoice B (f.levels j)) : O.FullScheme B where
  block k := (f.intervalMap (q k) (firstIndex μ k) (μ k) (by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact hμ (Nat.lt_succ_self k))).toBlock
  source_zero := f.source_zero
  consecutive k := by
    change (f.block (μ k+1)).source =
      (f.intervalMap (q k) (firstIndex μ k) (μ k) _).toBlock.finish+1
    rw [AbsoluteFullMap.toBlock_finish]
    exact f.consecutive (μ k)

theorem intervalScheme_levels (μ : Nat → Nat) (hμ : StrictMono μ)
    (q : ∀ (_k : Nat) (j : Nat), O.BasicChoice B (f.levels j)) (k : Nat) :
    (f.intervalScheme μ hμ q).levels k = f.levels (μ k) :=
  (f.intervalMap (q k) (firstIndex μ k) (μ k) _).finish_eq

theorem intervalScheme_source (μ : Nat → Nat) (hμ : StrictMono μ)
    (q : ∀ (_k : Nat) (j : Nat), O.BasicChoice B (f.levels j)) (k : Nat) :
    ((f.intervalScheme μ hμ q).block k).source = (f.block (firstIndex μ k)).source := rfl

theorem intervalScheme_refines (μ : Nat → Nat) (hμ : StrictMono μ)
    (q : ∀ (_k : Nat) (j : Nat), O.BasicChoice B (f.levels j)) :
    (f.intervalScheme μ hμ q).RangeSubscheme f := by
  refine ⟨fun k => ⟨μ k,f.intervalScheme_levels μ hμ q k⟩,?_⟩
  intro k j hs ht
  rw [f.intervalScheme_levels] at ht
  change (f.block (firstIndex μ k)).source ≤ f.levels j at hs
  have hj : firstIndex μ k ≤ j := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      change (f.block (μ k+1)).source ≤ f.levels j at hs
      rw [f.consecutive] at hs
      change f.levels (μ k)+1 ≤ f.levels j at hs
      change μ k+1 ≤ j
      have hlt : μ k < j := f.levels_strict.lt_iff_lt.mp (by omega)
      omega
  exact AbsoluteFullMap.respects_toBlock _ _
    (f.intervalMap_respects (q k) (firstIndex μ k) (μ k) _ j hj (f.levels_strict.le_iff_le.mp ht))

/-- The actual map corresponding to an interval-composition witness has
the same endpoint on every source node. -/
theorem IntervalComposition.intervalMap_val {g : O.ExtensionBlock B} {a b : Nat}
    (c : IntervalComposition g f a b) (q : ∀ j, O.BasicChoice B (f.levels j))
    (hq : ∀ j (ha : a ≤ j) (hb : j < b), q j = c.basic j ha hb)
    (x : Fin (O.width g.source)) :
    ((f.intervalMap q a b c.ordered).image (O.castLevel c.source_eq x)).val =
      (g.map.image x).val := by
  have start : O.castLevel c.source_eq x = c.enter a c.ordered x := by
    have h := (ExtensionBlock.ancestor_iff_index_eq c.source_eq _ _).1 (c.start x)
    have hval := index_val_of_heq c.source_eq _ _ h
    apply Fin.ext
    exact (castLevel_val c.source_eq x).trans hval
  have step (j : Nat) (hj : a ≤ j) (hj' : j < b) :
      O.castLevel (f.consecutive j).symm ((q j).image ((f.block j).map.image (c.enter j hj'.le x))) =
        c.enter (j+1) (by omega) x := by
    have h := c.step j hj hj' x
    have hval := index_val_of_heq (f.consecutive j).symm _ _
      ((ExtensionBlock.ancestor_iff_index_eq (f.consecutive j).symm _ _).1 h)
    rw [hq j hj hj']
    apply Fin.ext
    exact (castLevel_val _ _).trans hval
  have run (k : Nat) (hk : a+k ≤ b) :
      (f.runInterval q a k).image (O.castLevel c.source_eq x) =
        (f.block (a+k)).map.image (c.enter (a+k) hk x) := by
    induction k with
    | zero =>
      rw [f.runInterval_zero_image,start]
      rfl
    | succ k ih =>
      rw [f.runInterval_succ_image, ih (by omega), f.boundaryAbsolute_image]
      exact congrArg ((f.block (a+k+1)).map.image) (step (a+k) (by omega) (by omega))
  let G := f.runInterval q a (b-a)
  have he : a+(b-a) = b := by have := c.ordered; omega
  have h := run (b-a) (by omega)
  have e : f.levels (a+(b-a)) = f.levels b := congrArg f.levels he
  have hval : ((f.intervalMap q a b c.ordered).image (O.castLevel c.source_eq x)).val =
      ((f.block b).map.image (c.enter b le_rfl x)).val := by
    unfold intervalMap
    rw [AbsoluteFullMap.reindexTarget_image,castLevel_val,h]
    have aux (j : Nat) (hj : j ≤ b) (e : j = b) :
        ((f.block j).map.image (c.enter j hj x)).val =
          ((f.block b).map.image (c.enter b le_rfl x)).val := by
      subst j; rfl
    exact aux _ _ he
  exact hval.trans (index_val_of_heq c.finish_eq.symm _ _
    ((ExtensionBlock.ancestor_iff_index_eq c.finish_eq.symm _ _).1 (c.finish x)))

end FullScheme
end BoringMilliken.OrderedForest
