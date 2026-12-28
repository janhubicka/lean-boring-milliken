import BoringMilliken.FreeConeProductCompletion

/-! Integration check: completing a selected boring product yields an actual
boring strong product while preserving every initially protected level. -/
namespace BoringMilliken.FreeConeProductCompletionCheck
open Milliken.GeneralTree

example {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
    (F : (O.toLevelEvolution B).FreeConeSelection) (M : F.ForestModel q)
    (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
    (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (N : Nat) (hprotect : ∀ k < N, levels k = k) :
    ∃ R : ∀ i, StrongSubtree (T i), ∃ hR : ∀ i, (R i).levels = levels,
      O.BoringStrongProduct B R levels hR hlevels ∧
      ∀ i, r N (R i) = r N (identityStrongSubtree (T i)) := by
  refine ⟨O.freeConeCompletedProduct B F M S levels hs hlevels hS,
    O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS,
    O.freeConeCompletedProduct_boring B F M S levels hs hlevels hS, ?_⟩
  exact O.freeConeCompletedProduct_protects_initial B F M S levels hs hlevels hS N hprotect

example : ProtectedInitialLevels.levels 3 (fun k => k + 2) 0 = 0 ∧
    ProtectedInitialLevels.levels 3 (fun k => k + 2) 2 = 2 ∧
    ProtectedInitialLevels.levels 3 (fun k => k + 2) 3 = 5 := by decide

example : StrictMono (ProtectedInitialLevels.levels 3 (fun k => k + 2)) := by
  apply ProtectedInitialLevels.levels_strictMono
  intro a b h
  exact Nat.add_lt_add_right h 2

end BoringMilliken.FreeConeProductCompletionCheck
