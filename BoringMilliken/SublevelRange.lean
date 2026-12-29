import BoringMilliken.SublevelComposition
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Card

/-! # Canonical equality of ordered selections

A finite ordered sublevel is determined by its actual set of indices.
In particular, two different ways of constructing the same selected
nodes have the same size and the same enumeration, with the canonical
cast between the two finite index types.
-/
namespace BoringMilliken
namespace OrderedSublevel
variable {m k n : Nat}

/-- The unique order isomorphism identifying two selections with equal
ranges, taking each selected node to the same ambient node. -/
noncomputable def rangeOrderIso (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) : Fin m ≃o Fin k := by
  let forward (i : Fin m) : ∃ j, f.index j = e.index i := by
    have hi : e.index i ∈ Set.range e.index := ⟨i, rfl⟩
    rw [h] at hi
    exact hi
  let backward (j : Fin k) : ∃ i, e.index i = f.index j := by
    have hj : f.index j ∈ Set.range f.index := ⟨j, rfl⟩
    rw [← h] at hj
    exact hj
  let g : Fin m → Fin k := fun i => Classical.choose (forward i)
  let r : Fin k → Fin m := fun j => Classical.choose (backward j)
  have hg (i : Fin m) : f.index (g i) = e.index i := Classical.choose_spec (forward i)
  have hr (j : Fin k) : e.index (r j) = f.index j := Classical.choose_spec (backward j)
  refine {
    toFun := g
    invFun := r
    left_inv := fun i => e.injective ((hr (g i)).trans (hg i))
    right_inv := fun j => f.injective ((hg (r j)).trans (hr j))
    map_rel_iff' := ?_
  }
  intro i j
  change g i ≤ g j ↔ i ≤ j
  rw [← not_lt, ← not_lt, ← f.lt_iff, hg, hg, e.lt_iff]

/-- The order isomorphism of equal ranges preserves the actual index. -/
theorem rangeOrderIso_index (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) (i : Fin m) :
    f.index (e.rangeOrderIso f h i) = e.index i := by
  have hi : e.index i ∈ Set.range e.index := ⟨i, rfl⟩
  have hx : ∃ j, f.index j = e.index i := by
    rw [h] at hi
    exact hi
  change f.index (Classical.choose hx) = e.index i
  exact Classical.choose_spec hx

/-- Two ordered selections with the same range have the same size. -/
theorem range_card_eq (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) : m = k := by
  have hc := Fintype.card_congr (e.rangeOrderIso f h).toEquiv
  simpa only [Fintype.card_fin] using hc

/-- The identifying order isomorphism is the canonical finite-index cast. -/
theorem rangeOrderIso_eq_cast (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) (i : Fin m) :
    e.rangeOrderIso f h i = Fin.cast (e.range_card_eq f h) i := by
  apply Fin.ext
  exact Fin.coe_orderIso_apply (e.rangeOrderIso f h) i

/-- Exact index agreement after casting the common width. -/
theorem range_index_eq_cast (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) (i : Fin m) :
    f.index (Fin.cast (e.range_card_eq f h) i) = e.index i := by
  rw [← e.rangeOrderIso_eq_cast f h, e.rangeOrderIso_index f h]

/-- The entire selection is determined by the range, also when the
index types were constructed separately. -/
theorem heq_of_range_eq (e : OrderedSublevel m n) (f : OrderedSublevel k n)
    (h : Set.range e.index = Set.range f.index) : HEq e f := by
  have hk := e.range_card_eq f h
  subst k
  apply heq_of_eq
  have hi : e.index = f.index := by
    funext i
    exact (e.range_index_eq_cast f h i).symm
  cases e
  cases f
  cases hi
  rfl

end OrderedSublevel
end BoringMilliken
