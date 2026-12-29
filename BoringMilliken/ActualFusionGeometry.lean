import BoringMilliken.ActualStabilizationSchedule

/-! # Frozen levels of an actual nested sequence of boring refinements -/
namespace BoringMilliken
open Milliken.GeneralTree

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- A refinement protecting the first levels keeps every original
node on those selected levels, not just their number. -/
theorem compose_sourceLevel_fixed (m : Nat) (hlevels : ∀ k ≤ m, Q.levels k = k)
    (i : Fin (d+1)) :
    ((R.compose Q).trees i).sourceLevel m = (R.trees i).sourceLevel m := by
  let S := R.trees i
  let T : StrongSubtree (StrongComposition.Compressed S) := Q.trees i
  have hf : T.sourceLevel m = {x : StrongComposition.Compressed S |
      (StrongComposition.Compressed S).level x = m} :=
    ProtectedInitialLevels.sourceLevel_eq_full T m
      (fun k hk => (congrFun (Q.levels_eq i) k).trans (hlevels k hk)) m (Nat.le_refl m)
  change (StrongComposition.compose S T).sourceLevel m = S.sourceLevel m
  rw [StrongComposition.compose_sourceLevel, hf]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨StrongComposition.value_mem S x,
      (StrongComposition.value_level S x).trans (congrArg S.levels hx)⟩
  · intro hz
    let x : StrongComposition.Compressed S := ⟨m, ⟨z, hz.1, hz.2⟩⟩
    refine ⟨x, ?_, rfl⟩
    exact Milliken.GeneralTree.CompressedSourceSelection.compressedAmbient_level_eq_index S sourceIdentity x

end Refinement

variable [Fintype κ] (X)

/-- The entire original selected level freezes once its frontier is
processed. -/
theorem actualSchedule_sourceLevel_fixed (hstrong : VectorStrong d κ) (n m : Nat) (hm : m ≤ n)
    (i : Fin (d+1)) :
    ((X.actualSchedule hstrong (n+1)).refinement.trees i).sourceLevel m =
      ((X.actualSchedule hstrong n).refinement.trees i).sourceLevel m :=
  (X.actualSchedule hstrong n).refinement.compose_sourceLevel_fixed _
    m (fun k hk => (X.actualSchedule hstrong n).nextRefinement_levels hstrong k (hk.trans hm)) i

/-- Every later stage has exactly the frozen level number. -/
theorem actualSchedule_level_frozen (hstrong : VectorStrong d κ) (m n : Nat) (hm : m ≤ n) :
    (X.actualSchedule hstrong n).refinement.levels m =
      (X.actualSchedule hstrong m).refinement.levels m := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hm ih => exact (X.actualSchedule_level_fixed hstrong n m hm).trans ih

/-- Every later stage has exactly the frozen carrier level. -/
theorem actualSchedule_sourceLevel_frozen (hstrong : VectorStrong d κ) (m n : Nat) (hm : m ≤ n)
    (i : Fin (d+1)) :
    ((X.actualSchedule hstrong n).refinement.trees i).sourceLevel m =
      ((X.actualSchedule hstrong m).refinement.trees i).sourceLevel m := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hm ih => exact (X.actualSchedule_sourceLevel_fixed hstrong n m hm i).trans ih

/-- The diagonal of original selected levels is strictly increasing. -/
theorem actualSchedule_diagonal_strictMono (hstrong : VectorStrong d κ) :
    StrictMono (fun n => (X.actualSchedule hstrong n).refinement.levels n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [← X.actualSchedule_level_fixed hstrong n n (Nat.le_refl n)]
  exact (X.actualSchedule hstrong (n+1)).refinement.strictMono (Nat.lt_succ_self n)

end StabilizationState
end BoringMilliken
