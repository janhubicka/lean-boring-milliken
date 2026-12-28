import BoringMilliken.SelectedForestLevels
import Milliken.GeneralTree.ConeStrong
import Milliken.GeneralTree.Identity

/-! # Actual cones over a synchronized product tuple

The full cones above a level product form actual pruned, finitely branching
ambient trees. Their kth level is exactly the original kth-later level
above the chosen roots. This supplies the geometric cone factors needed by
the stabilization construction, independently of any Ramsey theorem.
-/
namespace BoringMilliken
namespace Forest
open Milliken
open Milliken.GeneralTree

variable {d : Nat} (T : Forest d)

/-- The full cone in each original coordinate, viewed as a strong subtree
of the original tree on every level from the chosen root onward. -/
noncomputable def fullConeStrong (n : Nat) (base : T.ProductLevel n) :
    ∀ i, StrongSubtree (T i) := fun i =>
  (identityStrongSubtree (T i)).coneStrong n (base i).1 (by
    change (base i).1 ∈ Set.univ ∧ (T i).level (base i).1 = n
    exact ⟨Set.mem_univ _, (base i).2⟩)

@[simp] theorem fullConeStrong_levels (n : Nat) (base : T.ProductLevel n) (i : Fin d) :
    (T.fullConeStrong n base i).levels = fun k => n + k := rfl

@[simp] theorem fullConeStrong_root (n : Nat) (base : T.ProductLevel n) (i : Fin d) :
    (T.fullConeStrong n base i).root = (base i).1 := rfl

/-- The actual ordered-independent forest of full rooted cones. -/
noncomputable def coneForest (n : Nat) (base : T.ProductLevel n) : Forest d :=
  T.selectedStrongForest (T.fullConeStrong n base)

/-- The original ambient nodes on level `n+k` lying above the cone root in
their respective coordinate. -/
abbrev ConeLevel (n : Nat) (base : T.ProductLevel n) (k : Nat) :=
  {z : T.Level (n + k) // (base z.1).1 ≤ z.2.1}

/-- A level of the actual cone forest is precisely its original descendants. -/
noncomputable def coneLevelEquiv (n : Nat) (base : T.ProductLevel n) (k : Nat) :
    (T.coneForest n base).Level k ≃ T.ConeLevel n base k where
  toFun x := by
    let es := T.selectedStrongLevelEquiv (T.fullConeStrong n base) (fun k => n + k)
      (T.fullConeStrong_levels n base) k
    let y := es x
    exact ⟨y.1, y.2.2⟩
  invFun x := by
    let es := T.selectedStrongLevelEquiv (T.fullConeStrong n base) (fun k => n + k)
      (T.fullConeStrong_levels n base) k
    exact es.symm ⟨x.1, ⟨Set.mem_univ _, x.2⟩⟩
  left_inv x := by
    let es := T.selectedStrongLevelEquiv (T.fullConeStrong n base) (fun k => n + k)
      (T.fullConeStrong_levels n base) k
    change es.symm ⟨(es x).1, ⟨Set.mem_univ _, (es x).2.2⟩⟩ = x
    have he : (⟨(es x).1, ⟨Set.mem_univ _, (es x).2.2⟩⟩ : T.SelectedLevel
        (T.fullConeStrong n base) (fun k => n + k) k) = es x := by
      apply Subtype.ext
      rfl
    rw [he]
    exact es.symm_apply_apply x
  right_inv x := by
    let es := T.selectedStrongLevelEquiv (T.fullConeStrong n base) (fun k => n + k)
      (T.fullConeStrong_levels n base) k
    apply Subtype.ext
    change (es (es.symm ⟨x.1, ⟨Set.mem_univ _, x.2⟩⟩)).1 = x.1
    exact congrArg Subtype.val (es.apply_symm_apply _)

/-- The cone forest has exactly the original ancestor relation. -/
theorem coneLevelEquiv_ancestor_iff (n : Nat) (base : T.ProductLevel n)
    {k l : Nat} (x : (T.coneForest n base).Level k) (y : (T.coneForest n base).Level l) :
    (T.coneForest n base).Ancestor x y ↔
      T.Ancestor ((T.coneLevelEquiv n base k x).1) ((T.coneLevelEquiv n base l y).1) := by
  exact T.selectedStrongLevelEquiv_ancestor_iff (T.fullConeStrong n base)
    (fun k => n + k) (T.fullConeStrong_levels n base) x y

/-- Every cone forest coordinate has the specified original root. -/
theorem coneForest_root_value (n : Nat) (base : T.ProductLevel n) (i : Fin d) :
    (Milliken.GeneralTree.CompressedSourceSelection.nodeValue (T.fullConeStrong n base i) sourceIdentity
      (⊥ : T.coneForest n base i)) = (base i).1 := rfl



/-- In a single coordinate, the selected cone level is exactly the original
level above its specified root. -/
noncomputable def coneTreeLevelEquiv (n : Nat) (base : T.ProductLevel n) (i : Fin d) (k : Nat) :
    {z : T.coneForest n base i // (T.coneForest n base i).level z = k} ≃
      {z : T i // (T i).level z = n + k ∧ (base i).1 ≤ z} where
  toFun x := by
    let es := CompressedSourceBridge.levelEquiv (T.fullConeStrong n base i) sourceIdentity k
    let y := es x
    exact ⟨y.1, y.2.2, y.2.1.2⟩
  invFun x := by
    let es := CompressedSourceBridge.levelEquiv (T.fullConeStrong n base i) sourceIdentity k
    exact es.symm ⟨x.1, ⟨⟨Set.mem_univ _, x.2.2⟩, x.2.1⟩⟩
  left_inv x := by
    let es := CompressedSourceBridge.levelEquiv (T.fullConeStrong n base i) sourceIdentity k
    change es.symm ⟨(es x).1, ⟨⟨Set.mem_univ _, (es x).2.1.2⟩, (es x).2.2⟩⟩ = x
    have he : (⟨(es x).1, ⟨⟨Set.mem_univ _, (es x).2.1.2⟩, (es x).2.2⟩⟩ :
        Milliken.GeneralTree.CompressedSourceSelection.NodeAt (T.fullConeStrong n base i) sourceIdentity k) = es x := by
      apply Subtype.ext
      rfl
    rw [he]
    exact es.symm_apply_apply x
  right_inv x := by
    let es := CompressedSourceBridge.levelEquiv (T.fullConeStrong n base i) sourceIdentity k
    apply Subtype.ext
    change (es (es.symm ⟨x.1, ⟨⟨Set.mem_univ _, x.2.2⟩, x.2.1⟩⟩)).1 = x.1
    exact congrArg Subtype.val (es.apply_symm_apply _)

/-- Actual synchronized cone products correspond to original level products
which extend the chosen base coordinate by coordinate. -/
noncomputable def coneProductLevelEquiv (n : Nat) (base : T.ProductLevel n) (k : Nat) :
    (T.coneForest n base).ProductLevel k ≃
      {v : T.ProductLevel (n + k) // ∀ i, (base i).1 ≤ (v i).1} where
  toFun v := ⟨fun i => ⟨(T.coneTreeLevelEquiv n base i k (v i)).1,
      (T.coneTreeLevelEquiv n base i k (v i)).2.1⟩,
    fun i => (T.coneTreeLevelEquiv n base i k (v i)).2.2⟩
  invFun v i := (T.coneTreeLevelEquiv n base i k).symm ⟨(v.1 i).1, (v.1 i).2, v.2 i⟩
  left_inv v := by
    funext i
    let es := T.coneTreeLevelEquiv n base i k
    change es.symm ⟨(es (v i)).1, (es (v i)).2⟩ = v i
    exact es.symm_apply_apply (v i)
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change (T.coneTreeLevelEquiv n base i k
      ((T.coneTreeLevelEquiv n base i k).symm ⟨(v.1 i).1, (v.1 i).2, v.2 i⟩)).1 = (v.1 i).1
    exact congrArg Subtype.val ((T.coneTreeLevelEquiv n base i k).apply_symm_apply _)

end Forest
end BoringMilliken
