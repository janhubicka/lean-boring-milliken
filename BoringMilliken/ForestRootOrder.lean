import BoringMilliken.ForestEnumeration

/-! # Independent root and coordinate orders

The manuscript allows the order of the roots to differ from the indexing
of the coordinate trees. This constructor accepts the root enumeration
explicitly and preserves the existing `Forest.ordered` API.
-/

namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest d)

/-- Supply the root order as a permutation of the coordinate indices. -/
noncomputable def levelsWithRootOrder (rootOrder : Equiv.Perm (Fin d))
    (orders : T.LocalChildOrders) : BranchingLevels where
  Level := T.Level
  rootWidth := d
  rootEnum := rootOrder.trans T.rootEquiv
  Child := fun x => T.ChildAt x
  childFinite := fun x => ((T x.1).finite_children x.2.1).fintype
  childOrder := orders
  nextEquiv := T.childEquiv

/-- Enumerate each level by the selected root order and the given local
child orders, preserving the original coordinate labels. -/
noncomputable def orderedWithRootOrder (rootOrder : Equiv.Perm (Fin d))
    (orders : T.LocalChildOrders) : OrderedForest T where
  width := fun k => ((T.levelsWithRootOrder rootOrder orders).stages k).width
  enum := fun k => ((T.levelsWithRootOrder rootOrder orders).stages k).enum
  coherent := by
    intro k i j hij a b
    exact (T.levelsWithRootOrder rootOrder orders).next_parent_order
      ((T.levelsWithRootOrder rootOrder orders).stages k) i j hij a b

/-- The order on the roots is exactly the supplied permutation, independent
of the coordinate labels used for product tuples. -/
theorem orderedWithRootOrder_root (rootOrder : Equiv.Perm (Fin d))
    (orders : T.LocalChildOrders) (a : Fin d) :
    ((T.orderedWithRootOrder rootOrder orders).enum 0 a).1 = rootOrder a := rfl

/-- Within every parent block the given local child order is preserved. -/
theorem orderedWithRootOrder_child_order (rootOrder : Equiv.Perm (Fin d))
    (orders : T.LocalChildOrders) (k : Nat)
    (i : Fin ((T.orderedWithRootOrder rootOrder orders).width k))
    (a b : T.ChildAt ((T.orderedWithRootOrder rootOrder orders).enum k i))
    (hab : @LT.lt _ (orders ((T.orderedWithRootOrder rootOrder orders).enum k i)).toLT a b) :
    ((T.orderedWithRootOrder rootOrder orders).enum (k + 1)).symm
      (T.nextNode ((T.orderedWithRootOrder rootOrder orders).enum k i) a) <
    ((T.orderedWithRootOrder rootOrder orders).enum (k + 1)).symm
      (T.nextNode ((T.orderedWithRootOrder rootOrder orders).enum k i) b) := by
  exact (T.levelsWithRootOrder rootOrder orders).next_child_order
    ((T.levelsWithRootOrder rootOrder orders).stages k) i a b hab

end Forest
end BoringMilliken
