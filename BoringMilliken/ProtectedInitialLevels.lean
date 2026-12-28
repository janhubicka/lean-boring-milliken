import BoringMilliken.FreeConeStrongCompletion
import Milliken.GeneralTree.Identity

/-! # Protecting the initial levels of an ambient forest

If the first selected levels of a strong subtree are the original levels,
strongness forces every node there to be retained. This makes equality of
the corresponding finite approximations a consequence of the level choices.
It applies to the completed-free-gap construction but does not choose the
free gap data or establish the full tree-specific refinement.
-/
namespace BoringMilliken
namespace ProtectedInitialLevels
open Milliken
open Milliken.GeneralTree

/-- Keep the first `n` ambient levels and then use the shifted tail levels. -/
def levels (n : Nat) (tail : Nat → Nat) (k : Nat) : Nat :=
  if k < n then k else n + tail (k - n)

@[simp] theorem levels_before (n : Nat) (tail : Nat → Nat) {k : Nat} (hk : k < n) :
    levels n tail k = k := by simp [levels, hk]

@[simp] theorem levels_tail (n : Nat) (tail : Nat → Nat) (k : Nat) :
    levels n tail (n + k) = n + tail k := by
  have h : ¬ n + k < n := by omega
  simp [levels, h]

/-- A strictly increasing tail gives a strictly increasing protected level
sequence, even when its first retained tail level is later than `n`. -/
theorem levels_strictMono (n : Nat) (tail : Nat → Nat) (htail : StrictMono tail) :
    StrictMono (levels n tail) := by
  intro i j hij
  by_cases hi : i < n
  · by_cases hj : j < n
    · simpa [levels, hi, hj] using hij
    · simp only [levels, hi, hj, ite_true, ite_false]
      omega
  · have hj : ¬ j < n := by omega
    simp only [levels, hi, hj, ite_false]
    have hsub : i - n < j - n := by omega
    have hh := htail hsub
    omega

/-- If all selected levels through `N` are unchanged, they contain every
ambient node, not merely a subset with the same level numbers. -/
theorem sourceLevel_eq_full {U : AmbientTree} (S : StrongSubtree U)
    (N : Nat) (hlevels : ∀ k ≤ N, S.levels k = k) :
    ∀ k ≤ N, S.sourceLevel k = {z : U | U.level z = k} := by
  intro k
  induction k with
  | zero =>
      intro hk
      ext z
      constructor
      · intro hz
        exact hz.2.trans (hlevels 0 hk)
      · intro hz
        have hs : U.level S.root = 0 := S.root_level.trans (hlevels 0 hk)
        have hroot : S.root = (⊥ : U) := by
          apply (U.eq_of_le_of_level_eq (bot_le : (⊥ : U) ≤ S.root) ?_).symm
          exact U.level_root.trans hs.symm
        have hz' : z = (⊥ : U) := by
          apply (U.eq_of_le_of_level_eq (bot_le : (⊥ : U) ≤ z) ?_).symm
          exact U.level_root.trans hz.symm
        rw [hz', ← hroot]
        exact ⟨S.root_mem, S.root_level⟩
  | succ k ih =>
      intro hk
      ext z
      constructor
      · intro hz
        exact hz.2.trans (hlevels (k + 1) hk)
      · intro hz
        change U.level z = k + 1 at hz
        have hzne : z ≠ (⊥ : U) := by
          intro he
          rw [he, U.level_root] at hz
          omega
        have hcov : Order.pred z ⋖ z := Order.pred_covBy_of_not_isMin
          ((not_isMin_iff_ne_bot).mpr hzne)
        have hp : U.level (Order.pred z) = k := by
          have hh := U.level_covBy hcov
          omega
        have hpmem : Order.pred z ∈ S.sourceLevel k := by
          rw [ih (by omega)]
          exact hp
        obtain ⟨w, hw, _⟩ := S.successor_unique k (Order.pred z) hpmem.1 hpmem.2 z hcov
        have he : z = w := by
          apply U.eq_of_le_of_level_eq hw.2.2
          rw [hz, hw.2.1, hlevels (k + 1) hk]
        rw [he]
        exact ⟨hw.1, hw.2.1⟩

/-- Keeping all selected levels strictly below `N` fixes the entire finite
initial carrier, including every ambient node on those levels. -/
theorem initialPart_eq_identity {U : AmbientTree} (S : StrongSubtree U)
    (N : Nat) (hlevels : ∀ k < N, S.levels k = k) :
    S.initialPart N = (identityStrongSubtree U).initialPart N := by
  ext z
  constructor
  · rintro ⟨hz, k, hk, hlevel⟩
    refine ⟨Set.mem_univ _, k, hk, ?_⟩
    change U.level z = k
    rw [← hlevels k hk]
    exact hlevel
  · rintro ⟨_, k, hk, hlevel⟩
    change U.level z = k at hlevel
    have hsource : S.sourceLevel k = {z : U | U.level z = k} := by
      apply sourceLevel_eq_full S k
      intro j hj
      exact hlevels j (by omega)
      exact le_refl k
    have hz : z ∈ S.sourceLevel k := by rw [hsource]; exact hlevel
    exact ⟨hz.1, k, hk, hz.2⟩

/-- The finite strong-tree approximation is exactly the original prefix. -/
theorem approximation_eq_identity {U : AmbientTree} (S : StrongSubtree U)
    (N : Nat) (hlevels : ∀ k < N, S.levels k = k) :
    r N S = r N (identityStrongSubtree U) := by
  apply FiniteApprox.ext_carrier
  exact initialPart_eq_identity S N hlevels

end ProtectedInitialLevels

namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (levels : Nat → Nat) (hlevels : StrictMono levels)
  (root : O.BoringProductTuple B (levels 0))
  (F : (O.toLevelEvolution B).FreeConeSelection)
  (P : ∀ n, (F.unconditionedEvolution.tail (levels n + 1)).PathFamily)
  (A : ∀ n, Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0) → Prop)

/-- If the completed-product levels fix a finite prefix, each coordinate's
actual finite strong-tree approximation is exactly the ambient one. -/
theorem freeCompletedStrongProduct_protects_initial (N : Nat)
    (hprotect : ∀ k < N, levels k = k) :
    ∀ i, r N (O.freeCompletedStrongProduct B levels hlevels root F P A i) =
      r N (identityStrongSubtree (T i)) := by
  intro i
  apply ProtectedInitialLevels.approximation_eq_identity
  intro k hk
  rw [O.freeCompletedStrongProduct_levels B levels hlevels root F P A i]
  exact hprotect k hk

end OrderedForest
end BoringMilliken
