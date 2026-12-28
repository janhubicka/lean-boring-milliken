import BoringMilliken.BranchConditionedPaths

/-! # Fusion of coherent finite boring branch paths

A sequence of longer boring root paths, each preserving the preceding
prefix, determines one infinite path. Its singleton prescriptions are
completed jointly to a full boring path family. -/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution) (a : Fin (E.width 0))

/-- Finite boring paths with strictly increasing protected heights. -/
structure BranchApproximation where
  height : Nat → Nat
  growth : ∀ n, height n < height (n + 1)
  path : Nat → E.PathFamily
  boring : ∀ n, (path n).Boring (fun x => x = a) (height n)
  agree : ∀ n k, k ≤ height n → (path (n + 1)).node a k = (path n).node a k

namespace BranchApproximation
variable {E a} (A : E.BranchApproximation a)

theorem height_strict : StrictMono A.height := strictMono_nat_of_lt_succ A.growth

theorem index_le_height (n : Nat) : n ≤ A.height n := by
  induction n with
  | zero => omega
  | succ n ih =>
      have hg := A.growth n
      omega

/-- Once a level has been protected, every later approximation agrees there. -/
theorem path_stable {i j : Nat} (hij : i ≤ j) (k : Nat) (hk : k ≤ A.height i) :
    (A.path j).node a k = (A.path i).node a k := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
      have hh : k ≤ A.height j := hk.trans (A.height_strict.monotone hij)
      exact (A.agree j k hh).trans ih

/-- Use the next approximation's branch prescription at each level. -/
noncomputable def limitMaps : E.Maps :=
  fun k => (A.path (k + 1)).induced (fun x => x = a) k

theorem limitMaps_boring (k : Nat) : (E.safety k).boring (A.limitMaps k) := by
  exact A.boring (k + 1) k (by have hh := A.index_le_height (k + 1); omega)

/-- Complete the limit branch at every node of every level. -/
noncomputable def limitPaths : E.PathFamily := E.completedPaths A.limitMaps

theorem limitPaths_boring (h : Nat) : A.limitPaths.Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths A.limitMaps).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (A.limitMaps_boring k)) _

/-- The diagonal node at level k is on the completed limit branch. -/
theorem limitPaths_diagonal (k : Nat) :
    A.limitPaths.node a k = (A.path (k + 1)).node a k := by
  let p : ∀ k, Fin (E.width k) := fun k => (A.path (k + 1)).node a k
  have hp : E.PrescribedPath A.limitMaps k p := by
    intro j hj
    refine ⟨(A.path (j + 1)).child a j,
      (A.path (j + 1)).induced_selected (fun x => x = a) a rfl j, ?_⟩
    exact ((A.path (j + 1)).step a j).symm.trans
      (A.agree (j + 1) (j + 1) (A.index_le_height (j + 1))).symm
  have he := E.walk_agrees A.limitMaps k p hp k (le_refl k)
  have hs : p 0 = a := (A.path 1).start a
  rw [hs] at he
  exact he

/-- The limit branch preserves every protected finite prefix, not merely its
endpoint. -/
theorem limitPaths_agree (n k : Nat) (hk : k ≤ A.height n) :
    A.limitPaths.node a k = (A.path n).node a k := by
  have hd := A.limitPaths_diagonal k
  rcases Nat.le_total n (k + 1) with hn | hn
  · exact hd.trans (A.path_stable hn k hk)
  · exact hd.trans ((A.path_stable hn k (by have hh := A.index_le_height (k + 1); omega)).symm)

end BranchApproximation
end LevelEvolution
end BoringMilliken
