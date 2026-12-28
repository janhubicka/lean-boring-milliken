import BoringMilliken.ProtectedGapGeometry
import BoringMilliken.DefaultStrongProduct

/-! # Grafting jointly boring tail paths above a protected prefix

Given a boring root tuple and full boring path families in the original
tail above level `n`, splice their gaps after all levels below `n`. This
constructs an actual boring strong product retaining that finite prefix.
Its identification with a cone product is proved in `AllLevelGraftExact`.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (tail : Nat → Nat) (htail : StrictMono tail)
  (root : ((O.toLevelEvolution B).tail n).BoringRootTuple (tail 0))

private theorem pathCast_boring (E : LevelEvolution) {s t : Nat} (he : s = t)
    (Q : (E.tail t).PathFamily) (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    ((congrArg (fun u => (E.tail u).PathFamily) he.symm) ▸ Q).Boring (fun _ => True) h := by
  cases he
  exact hQ

private theorem pathCast_node (E : LevelEvolution) {s t : Nat} (he : s = t)
    (Q : (E.tail t).PathFamily) (a : Fin (E.width s)) (b : Fin (E.width t))
    (hab : HEq a b) (k : Nat) :
    HEq (((congrArg (fun u => (E.tail u).PathFamily) he.symm) ▸ Q).node a k) (Q.node b k) := by
  cases he
  cases hab
  rfl

private theorem rootCast_val_heq (E : LevelEvolution) {s t : Nat} (he : s = t)
    (x : E.BoringRootTuple s) : HEq ((he ▸ x).1) x.1 := by
  cases he
  rfl

/-- Choose full boring paths representing the prescribed tail-root tuple. -/
noncomputable def protectedRootPaths : ((O.toLevelEvolution B).tail n).PathFamily :=
  Classical.choose root.2

theorem protectedRootPaths_boring :
    (O.protectedRootPaths B n tail root).Boring (fun _ => True) (tail 0) :=
  (Classical.choose_spec root.2).2

theorem protectedRootPaths_endpoint (a : Fin (O.width n)) :
    (O.protectedRootPaths B n tail root).node a (tail 0) = root.1 a :=
  (Classical.choose_spec root.2).1 a

/-- Before a nonempty prefix the root is the original root. With an empty
prefix use the prescribed tail-root tuple. -/
noncomputable def protectedGraftRoot : O.BoringProductTuple B (ProtectedInitialLevels.levels n tail 0) := by
  by_cases hn : n = 0
  · subst n
    have he : ProtectedInitialLevels.levels 0 tail 0 = tail 0 := by simp [ProtectedInitialLevels.levels]
    exact (O.boringProductTailEquiv B (ProtectedInitialLevels.levels 0 tail 0)).symm (he.symm ▸ root)
  · exact O.defaultStrongProductRoot B (ProtectedInitialLevels.levels n tail)

/-- With an empty protected prefix, the graft starts at precisely the
prescribed original root tuple. -/
theorem protectedGraftRoot_zero_tuple
    (x : ((O.toLevelEvolution B).tail 0).BoringRootTuple (tail 0)) :
    HEq ((O.boringProductTailEquiv B (ProtectedInitialLevels.levels 0 tail 0)
      (O.protectedGraftRoot B 0 tail x)).1) x.1 := by
  have he : ProtectedInitialLevels.levels 0 tail 0 = tail 0 := by simp [ProtectedInitialLevels.levels]
  change HEq (((O.boringProductTailEquiv B (ProtectedInitialLevels.levels 0 tail 0))
    ((O.boringProductTailEquiv B (ProtectedInitialLevels.levels 0 tail 0)).symm (he.symm ▸ x))).1) x.1
  rw [Equiv.apply_symm_apply]
  exact rootCast_val_heq ((O.toLevelEvolution B).tail 0) he.symm x

variable (P : ∀ j, ((O.toLevelEvolution B).tail (n + (tail j + 1))).PathFamily)

/-- Use identity gaps below the protected frontier, the chosen root paths
at the frontier, and the prescribed full paths above it. -/
noncomputable def protectedGraftPaths (m : Nat) :
    ((O.toLevelEvolution B).tail (ProtectedInitialLevels.levels n tail m + 1)).PathFamily := by
  let E := O.toLevelEvolution B
  by_cases hlt : m + 1 < n
  · exact (E.tail (ProtectedInitialLevels.levels n tail m + 1)).defaultPathFamily
  · by_cases heq : m + 1 = n
    · have hsource := ProtectedInitialLevels.cross_source n tail m heq
      exact (congrArg (fun s => (E.tail s).PathFamily) hsource.symm) ▸ O.protectedRootPaths B n tail root
    · have hm : n ≤ m := by omega
      have hsource := ProtectedInitialLevels.tail_source n tail m hm
      exact (congrArg (fun s => (E.tail s).PathFamily) hsource.symm) ▸ P (m - n)

/-- At the protected frontier, the graft follows the prescribed root paths. -/
theorem protectedGraftPaths_cross_node (m : Nat) (heq : m + 1 = n)
    (a : Fin (O.width (ProtectedInitialLevels.levels n tail m + 1)))
    (b : Fin (O.width n)) (hab : HEq a b) (k : Nat) :
    HEq ((O.protectedGraftPaths B n tail root P m).node a k)
      ((O.protectedRootPaths B n tail root).node b k) := by
  have hlt : ¬ m + 1 < n := by omega
  simp only [protectedGraftPaths, dite_eq_right hlt, dite_eq_left heq]
  exact pathCast_node (O.toLevelEvolution B) (ProtectedInitialLevels.cross_source n tail m heq)
    (O.protectedRootPaths B n tail root) a b hab k

/-- Beyond the protected frontier, the graft follows the prescribed tail
path at every intermediate level. -/
theorem protectedGraftPaths_tail_node (m : Nat) (hm : n ≤ m)
    (a : Fin (O.width (ProtectedInitialLevels.levels n tail m + 1)))
    (b : Fin (O.width (n + (tail (m - n) + 1)))) (hab : HEq a b) (k : Nat) :
    HEq ((O.protectedGraftPaths B n tail root P m).node a k) ((P (m - n)).node b k) := by
  have hlt : ¬ m + 1 < n := by omega
  have heq : ¬ m + 1 = n := by omega
  simp only [protectedGraftPaths, dite_eq_right hlt, dite_eq_right heq]
  exact pathCast_node (O.toLevelEvolution B) (ProtectedInitialLevels.tail_source n tail m hm)
    (P (m - n)) a b hab k

/-- The grafted gaps are all jointly boring when the tail gaps are. -/
theorem protectedGraftPaths_boring
    (hP : ∀ j, (P j).Boring (fun _ => True) (strongGap tail j)) (m : Nat) :
    (O.protectedGraftPaths B n tail root P m).Boring (fun _ => True)
      (strongGap (ProtectedInitialLevels.levels n tail) m) := by
  by_cases hlt : m + 1 < n
  · simp only [protectedGraftPaths, dite_eq_left hlt]
    exact ((O.toLevelEvolution B).tail (ProtectedInitialLevels.levels n tail m + 1)).defaultPathFamily_boring
      (fun _ => True) _
  · by_cases heq : m + 1 = n
    · simp only [protectedGraftPaths, dite_eq_right hlt, dite_eq_left heq]
      have he := ProtectedInitialLevels.cross_source n tail m heq
      have hb := pathCast_boring (O.toLevelEvolution B) he (O.protectedRootPaths B n tail root) (tail 0)
        (O.protectedRootPaths_boring B n tail root)
      simpa only [ProtectedInitialLevels.gap_cross n tail m heq] using hb
    · simp only [protectedGraftPaths, dite_eq_right hlt, dite_eq_right heq]
      have hm : n ≤ m := by omega
      have he := ProtectedInitialLevels.tail_source n tail m hm
      have hb := pathCast_boring (O.toLevelEvolution B) he (P (m - n)) (strongGap tail (m - n)) (hP (m - n))
      simpa only [ProtectedInitialLevels.gap_tail n tail m hm] using hb

/-- The grafted paths construct an actual synchronized ambient strong product. -/
noncomputable def protectedPathGraft : ∀ i, StrongSubtree (T i) :=
  O.selectedForestPaths B (ProtectedInitialLevels.levels n tail)
    (ProtectedInitialLevels.levels_strictMono n tail htail) (O.protectedGraftRoot B n tail root)
    (O.protectedGraftPaths B n tail root P)

theorem protectedPathGraft_levels :
    ∀ i, (O.protectedPathGraft B n tail htail root P i).levels = ProtectedInitialLevels.levels n tail :=
  O.selectedForestPaths_levels B (ProtectedInitialLevels.levels n tail)
    (ProtectedInitialLevels.levels_strictMono n tail htail) (O.protectedGraftRoot B n tail root)
    (O.protectedGraftPaths B n tail root P)

/-- The graft is jointly boring without an independence assumption. -/
theorem protectedPathGraft_boring
    (hP : ∀ j, (P j).Boring (fun _ => True) (strongGap tail j)) :
    O.BoringStrongProduct B (O.protectedPathGraft B n tail htail root P)
      (ProtectedInitialLevels.levels n tail) (O.protectedPathGraft_levels B n tail htail root P)
      (ProtectedInitialLevels.levels_strictMono n tail htail) := by
  exact O.selectedForestPaths_boring B (ProtectedInitialLevels.levels n tail)
    (ProtectedInitialLevels.levels_strictMono n tail htail) (O.protectedGraftRoot B n tail root)
    (O.protectedGraftPaths B n tail root P) (O.protectedGraftPaths_boring B n tail root P hP)

/-- All original nodes below the grafting level are retained. -/
theorem protectedPathGraft_prefix :
    ∀ i, r n (O.protectedPathGraft B n tail htail root P i) = r n (identityStrongSubtree (T i)) := by
  intro i
  apply ProtectedInitialLevels.approximation_eq_identity
  intro k hk
  rw [O.protectedPathGraft_levels B n tail htail root P i]
  exact ProtectedInitialLevels.levels_before n tail hk

end OrderedForest
end BoringMilliken
