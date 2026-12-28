import BoringMilliken.ForestWithout
import BoringMilliken.RootDenseTransport
import BoringMilliken.BranchRootTuple
import BoringMilliken.BranchReflect

/-! # Applying the dimension hypothesis to a conditioned branch -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
  (P : (O.toLevelEvolution B).PathFamily)
  (hbor : ∀ k, ((O.toLevelEvolution B).safety k).boring
    (Prescription.empty.insert (P.node a k) (P.child a k)))

include hfirst in
/-- The lower-dimensional dense product hypothesis applies to the actual
conditioned evolution of the remaining components, for every coloring of
its boring root tuples. -/
theorem branchConditioned_dense_of_productDense {κ : Type u}
    (hd : ProductDenseStatement d κ) :
    RootDenseStatement (((O.parentEdges B).branchConditioning P a hbor).freeEvolution) κ := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  let R := O.rightForestOrdered B a hfirst P hbor
  let BR := O.rightForestBoringSystem B a hfirst P hbor
  let Child := fun k i => R.Child k i
  let e := fun k i => O.rightForestChildEquiv B a hfirst k i
  have hR : RootDenseStatement (R.toLevelEvolution BR) κ :=
    R.rootDenseStatement_of_productDense BR (hd _ R BR)
  have he : R.toLevelEvolution BR = C.freeEvolution.relabel Child e :=
    O.rightForestEvolution_eq_relabel B a hfirst P hbor
  have hrel : RootDenseStatement (C.freeEvolution.relabel Child e) κ :=
    (rootDenseStatement_transport he).1 hR
  exact rootDenseStatement_of_relabel C.freeEvolution Child e hrel

include hfirst in
/-- The first root and the remaining roots exhaust the ambient roots. -/
theorem branchConditioned_root_cover :
    ∀ r : Fin ((O.toLevelEvolution B).width 0),
      r = ((O.parentEdges B).branchConditioning P a hbor).node 0 ∨
      ∃ i, (((O.parentEdges B).branchConditioning P a hbor).freeIndex 0).index i = r := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  intro r
  change Fin (O.width 0) at r
  by_cases hr : r = a
  · left
    have ha : C.node 0 = a := P.start a
    exact hr.trans ha.symm
  · right
    have hm : r ∈ (O.parentEdges B).rightRootNodes a 0 := by
      apply ((O.parentEdges B).mem_rightRootNodes a 0 r).2
      exact hfirst r hr
    exact (OrderedSublevel.mem_range_ofFinset ((O.parentEdges B).rightRootNodes a 0) r).2 hm

include hfirst in
/-- Adjoining the branch is the unique ambient boring tuple with the given
branch and free-tree endpoints. -/
theorem branchConditioned_adjoin_unique (n : Nat)
    (x : (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).BoringRootTuple n)
    (y : (O.toLevelEvolution B).BoringRootTuple n)
    (hbranch : y.1 (((O.parentEdges B).branchConditioning P a hbor).node 0) =
      ((O.parentEdges B).branchConditioning P a hbor).node n)
    (hfree : ∀ i, y.1 ((((O.parentEdges B).branchConditioning P a hbor).freeIndex 0).index i) =
      (((O.parentEdges B).branchConditioning P a hbor).freeIndex n).index (x.1 i)) :
    y = ((O.parentEdges B).branchConditioning P a hbor).adjoinBranch n x := by
  exact ((O.parentEdges B).branchConditioning P a hbor).adjoinBranch_unique n x y
    (O.branchConditioned_root_cover B a hfirst P hbor) hbranch hfree

include hfirst in
/-- A tuple in the remaining forest is conditioned-boring precisely when
the corresponding ambient tuple with the fixed branch is boring. -/
theorem branchConditioned_boring_iff_ambient (n : Nat)
    (x : (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).RootTuple n)
    (y : (O.toLevelEvolution B).RootTuple n)
    (hbranch : y (((O.parentEdges B).branchConditioning P a hbor).node 0) =
      ((O.parentEdges B).branchConditioning P a hbor).node n)
    (hfree : ∀ i, y ((((O.parentEdges B).branchConditioning P a hbor).freeIndex 0).index i) =
      (((O.parentEdges B).branchConditioning P a hbor).freeIndex n).index (x i)) :
    x.Boring ↔ y.Boring := by
  exact ((O.parentEdges B).branchConditioning P a hbor).free_boring_iff_ambient
    (O.parentEdges B) (fun k i => O.target_child_injective B k i) n x y
    (O.branchConditioned_root_cover B a hfirst P hbor) hbranch hfree

include hfirst in
/-- The lower-dimensional dense hypothesis applies to the coloring obtained
by adjoining the fixed branch to every conditioned boring tuple. -/
theorem branchColour_dense_of_productDense {κ : Type u}
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ) :
    ∃ (m : Nat)
      (base : (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).BoringRootTuple m)
      (c : κ), ∀ t, 0 < t →
      RootTuple.HasHomogeneous (((O.parentEdges B).branchConditioning P a hbor).freeEvolution)
        (((O.parentEdges B).branchConditioning P a hbor).freeParentEdges) m base
        (((O.parentEdges B).branchConditioning P a hbor).branchColour colour) t c := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  exact (O.branchConditioned_dense_of_productDense B a hfirst P hbor hd)
    C.freeParentEdges (C.branchColour colour)

include hfirst in
/-- The same conclusion for an original coloring of actual forest product
tuples, pulled back by adjoining the branch. -/
theorem branchProductColour_dense_of_productDense {κ : Type u}
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    ∃ (m : Nat)
      (base : (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).BoringRootTuple m)
      (c : κ), ∀ t, 0 < t →
      RootTuple.HasHomogeneous (((O.parentEdges B).branchConditioning P a hbor).freeEvolution)
        (((O.parentEdges B).branchConditioning P a hbor).freeParentEdges) m base
        (((O.parentEdges B).branchConditioning P a hbor).branchColour
          (O.productColourToRoots B colour)) t c :=
  O.branchColour_dense_of_productDense B a hfirst P hbor hd (O.productColourToRoots B colour)

end OrderedForest
end BoringMilliken
