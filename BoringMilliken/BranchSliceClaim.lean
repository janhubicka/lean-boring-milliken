import BoringMilliken.BranchSliceAbstract

/-! # The branch-slice claim from lower-dimensional density

The general diagonalization works for any parent-decoded level evolution.
Here the actual forest geometry shows that its conditioned free evolutions
are covered by the lower-dimensional product theorem.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0)) (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- The branch-slice claim follows from the dense product theorem in the
other coordinates. No independence of the boring system is assumed. -/
theorem branchSliceClaim_of_productDense {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    (O.toLevelEvolution B).BranchSliceClaim a (O.productColourToRoots B colour) := by
  apply (O.toLevelEvolution B).branchSliceClaim_of_conditionedDense (O.parentEdges B) a hfirst
    (fun k i => O.target_child_injective B k i) _ (O.productColourToRoots B colour)
  intro branch hedges
  exact O.branchConditioned_dense_of_productDense B a hfirst branch hedges hd

end OrderedForest
end BoringMilliken
