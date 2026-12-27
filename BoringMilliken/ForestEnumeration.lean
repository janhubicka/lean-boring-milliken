import BoringMilliken.Forest
import BoringMilliken.LevelEnumeration

/-! # Constructing coherent enumerations of a forest

The root enumeration is the given order of the tree coordinates. At each
level the children are sorted by parent and then by the original order of
the children. The ambient tree predecessor gives the unique parent of each
node at the next level.
-/

namespace BoringMilliken
namespace Forest

variable {d : Nat} (T : Forest d)

noncomputable def rootEquiv : Fin d ≃ T.Level 0 where
  toFun i := ⟨i, ⟨⊥, (T i).level_root⟩⟩
  invFun x := x.1
  left_inv := by intro i; rfl
  right_inv := by
    rintro ⟨i, ⟨x, hx⟩⟩
    have heq : x = (⊥ : T i) := by
      apply ((T i).eq_of_le_of_level_eq bot_le ?_).symm
      simpa only [(T i).level_root] using hx.symm
    subst x
    rfl

noncomputable def parentChild {k : Nat} (z : T.Level (k + 1)) :
    Σ x : T.Level k, T.ChildAt x := by
  let i := z.1
  let y := z.2.1
  have hy : (T i).level y = k + 1 := z.2.2
  have hne : y ≠ (⊥ : T i) := by
    intro he
    rw [he, (T i).level_root] at hy
    omega
  have hcov : Order.pred y ⋖ y :=
    Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hne)
  have hlevel : (T i).level (Order.pred y) = k := by
    have hs := (T i).level_covBy hcov
    omega
  exact ⟨⟨i, ⟨Order.pred y, hlevel⟩⟩, ⟨y, hcov⟩⟩

private theorem child_heq {k : Nat} {p q : T.Level k}
    (a : T.ChildAt p) (b : T.ChildAt q) (hpq : p = q) (hab : HEq a.1 b.1) : HEq a b := by
  cases hpq
  exact heq_of_eq (Subtype.ext (eq_of_heq hab))

noncomputable def childEquiv (k : Nat) : (Σ x : T.Level k, T.ChildAt x) ≃ T.Level (k + 1) where
  toFun p := T.nextNode p.1 p.2
  invFun z := T.parentChild z
  left_inv := by
    rintro ⟨⟨i, ⟨x, hx⟩⟩, ⟨y, hxy⟩⟩
    have hp : Order.pred y = x := Order.pred_eq_of_covBy hxy
    dsimp [parentChild, nextNode]
    have hpar : (⟨i, ⟨Order.pred y, by simpa [hp] using hx⟩⟩ : T.Level k) = ⟨i, ⟨x, hx⟩⟩ := by
      exact congrArg (fun v : {z : T i // (T i).level z = k} =>
        (⟨i, v⟩ : T.Level k)) (Subtype.ext hp)
    apply Sigma.ext hpar
    exact T.child_heq _ _ hpar HEq.rfl
  right_inv := by
    rintro ⟨i, ⟨y, hy⟩⟩
    rfl

/-- The order on the children is part of the given forest data. -/
abbrev LocalChildOrders := ∀ {k} (x : T.Level k), LinearOrder (T.ChildAt x)

noncomputable def levels (orders : T.LocalChildOrders) : BranchingLevels where
  Level := T.Level
  rootWidth := d
  rootEnum := T.rootEquiv
  Child := fun x => T.ChildAt x
  childFinite := fun x => ((T x.1).finite_children x.2.1).fintype
  childOrder := orders
  nextEquiv := T.childEquiv

noncomputable def ordered (orders : T.LocalChildOrders) : OrderedForest T where
  width := fun k => ((T.levels orders).stages k).width
  enum := fun k => ((T.levels orders).stages k).enum
  coherent := by
    intro k i j hij a b
    exact (T.levels orders).next_parent_order ((T.levels orders).stages k) i j hij a b

theorem ordered_child_order (orders : T.LocalChildOrders) (k : Nat)
    (i : Fin ((T.ordered orders).width k))
    (a b : T.ChildAt ((T.ordered orders).enum k i))
    (hab : @LT.lt _ (orders ((T.ordered orders).enum k i)).toLT a b) :
    ((T.ordered orders).enum (k + 1)).symm (T.nextNode ((T.ordered orders).enum k i) a) <
      ((T.ordered orders).enum (k + 1)).symm (T.nextNode ((T.ordered orders).enum k i) b) := by
  exact (T.levels orders).next_child_order ((T.levels orders).stages k) i a b hab

end Forest
end BoringMilliken
