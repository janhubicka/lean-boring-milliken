import BoringMilliken.BranchConditionedDense
import BoringMilliken.DefaultStrongTransfer

/-! Check the dimension-one dense theorem on the branch-conditioned system
of an arbitrary two-tree forest. The boring system need not be independent,
and the first root is chosen in level order rather than by coordinate label.
-/
namespace BoringMilliken.ConditionedForestExample
open LevelEvolution

variable (T : Forest 2) (O : OrderedForest T) (B : O.BoringSystem)

private noncomputable def branch := (O.toLevelEvolution B).defaultPathFamily

private theorem branch_boring (k : Nat) :
    ((O.toLevelEvolution B).safety k).boring
      (Prescription.empty.insert ((branch T O B).node O.firstRootIndex k)
        ((branch T O B).child O.firstRootIndex k)) :=
  ParentEdges.path_edge_boring (branch T O B) O.firstRootIndex
    ((O.toLevelEvolution B).defaultPathFamily_boring (fun _ => True)) k

private noncomputable def C := (O.parentEdges B).branchConditioning
  (branch T O B) O.firstRootIndex (branch_boring T O B)

/-- The conditioned coloring has a dense homogeneous base for every
three-coloring of actual boring products in the original forest. -/
example (colour : (n : Nat) → O.BoringProductTuple B n → Fin 3) :
    ∃ (m : Nat) (base : (C T O B).freeEvolution.BoringRootTuple m) (c : Fin 3),
      ∀ t, 0 < t → RootTuple.HasHomogeneous (C T O B).freeEvolution (C T O B).freeParentEdges
        m base ((C T O B).branchColour (O.productColourToRoots B colour)) t c := by
  exact O.branchProductColour_dense_of_productDense B O.firstRootIndex O.firstRootIndex_first
    (branch T O B) (branch_boring T O B) productDense_one colour

/-- At every finite level, adjoining the branch preserves and reflects
joint boringness. -/
example (n : Nat) (x : (C T O B).freeEvolution.RootTuple n)
    (y : (O.toLevelEvolution B).RootTuple n)
    (hb : y ((C T O B).node 0) = (C T O B).node n)
    (hf : ∀ i, y (((C T O B).freeIndex 0).index i) = ((C T O B).freeIndex n).index (x i)) :
    x.Boring ↔ y.Boring := by
  exact O.branchConditioned_boring_iff_ambient B O.firstRootIndex O.firstRootIndex_first
    (branch T O B) (branch_boring T O B) n x y hb hf

end BoringMilliken.ConditionedForestExample
