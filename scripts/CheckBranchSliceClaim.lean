import BoringMilliken.BranchSliceForest
import BoringMilliken.DefaultStrongTransfer

/-! Integration checks for the completed branch claim and its bookkeeping. -/
namespace BoringMilliken.BranchSliceClaimExample
open LevelEvolution

/-- The established one-dimensional dense theorem supplies the full branch
claim for any two-tree forest, arbitrary ordered safety and three colours.
This is not the complete two-dimensional Halpern--Läuchli theorem. -/
example (T : Forest 2) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → Fin 3) :
    let E := O.toLevelEvolution B
    let a := O.firstRootIndex
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : Fin 3),
      ∀ point : E.BranchPoint a,
        m < point.height →
        T.Ancestor (O.enum m ((O.boringProductRootEquiv B m base).1 a))
          (O.enum point.height point.node) →
        ∃ (h : Nat) (F : O.EndpointMap point.height h) (hF : F.Boring B) (hf : ∀ b, F.active b),
          (∀ b : Fin (O.width point.height), b < point.node →
            F.endpoint b = some ((E.tail point.height).defaultPath b h)) ∧
          (∀ y : O.BoringProductTuple B point.height,
            (∀ i : Fin 2, (base.1 i).1 ≤ (y.1 i).1) →
            (O.boringProductRootEquiv B point.height y).1 a = point.node →
            colour (point.height + h)
              (O.boringProductImage B point.height h y (F.paths B)
                (OrderedForest.EndpointMap.fullPaths_boring O B F hf hF)) = c) := by
  exact O.branchProductClaim_of_productDense B O.firstRootIndex O.firstRootIndex_first
    productDense_one colour

/-- A level can be empty, while every tuple-colour pair on a later level
still has a scheduled stage no earlier than its level. -/
example (x : Fin 3) (c : Fin 2) :
    ∃ j, GradedTaskQueue.slot (fun n => Fin n × Fin 2) j = some ⟨3, x, c⟩ ∧ 3 ≤ j :=
  GradedTaskQueue.every_task (fun n => Fin n × Fin 2) ⟨3, x, c⟩

/-- Fusion handles strict gaps between protected levels, rather than only
successive one-step approximations. -/
example (E : LevelEvolution) (D : E.ParentEdges) (a : Fin (E.width 0)) :
    ∃ Q : E.PathFamily, (∀ h, Q.Boring (fun _ => True) h) ∧
      ∀ n, Q.node a (2 * n + 1) = E.defaultPath a (2 * n + 1) := by
  let P := E.defaultPathFamily
  let points : Nat → E.BranchPoint a := fun n =>
    BranchPoint.ofPath P (2 * n + 1) (E.defaultPathFamily_boring (fun x => x = a) (2 * n + 1))
  have hstep : ∀ n, (points n).StrictExtends (points (n + 1)) := by
    intro n
    refine ⟨?_, P, rfl, rfl⟩
    change 2 * n + 1 < 2 * (n + 1) + 1
    omega
  obtain ⟨Q, hQ, hpoints⟩ := BranchPoint.exists_limit D points hstep
  exact ⟨Q, hQ, fun n => hpoints n⟩

end BoringMilliken.BranchSliceClaimExample
