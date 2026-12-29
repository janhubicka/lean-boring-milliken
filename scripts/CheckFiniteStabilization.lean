import BoringMilliken.StabilizationSchedule
import BoringMilliken.DenseImpliesStrong

/-! Regression: the actual finite iteration and schedule instantiate in
dimension two, with the proved one-dimensional strong-product theorem for
every finite vector colour type. -/
namespace BoringMilliken.FiniteStabilizationCheck
open StabilizationState

private theorem vectorStrong_one : VectorStrong 1 Bool := by
  intro ι _
  classical
  exact productStrong_one

example (X : StabilizationState 1 Bool) (n : Nat)
    (hprev : ∀ m < n, ∀ x : X.Tuple m, X.Stable m x) :
    ∃ (Y : StabilizationState 1 Bool) (C : ProtectedChain n X Y),
      (∀ m ≤ n, ∀ y : Y.Tuple m, Y.Stable m y) ∧ C.length ≤ X.unstableCount n :=
  X.exists_finite_stabilization_through n vectorStrong_one hprev

example (X : StabilizationState 1 Bool) (n m : Nat) (hm : m ≤ n) :
    ∀ x : (X.stabilizationSchedule vectorStrong_one (n + 1)).state.Tuple m,
      (X.stabilizationSchedule vectorStrong_one (n + 1)).state.Stable m x :=
  X.stabilizationSchedule_stable vectorStrong_one n m hm

end BoringMilliken.FiniteStabilizationCheck
