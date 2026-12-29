import BoringMilliken.ConeForestGeometry
import BoringMilliken.DensityConeLaw

/-! # Exact random-walk transport to full rooted cones -/

open scoped BigOperators
namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j) (i : Fin d)

/-- The absolute-level node underlying a node in the full cone. -/
noncomputable def coneNodeMap (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    NodeLevel (T i) (j+k) :=
  ⟨(T.coneTreeLevelEquiv j x i k u).val, (T.coneTreeLevelEquiv j x i k u).property.1⟩

theorem coneNodeMap_above (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    (x i).val ≤ (coneNodeMap T j x i k u).val :=
  (T.coneTreeLevelEquiv j x i k u).property.2

theorem coneNodeMap_injective (k : ℕ) : Function.Injective (coneNodeMap T j x i k) := by
  intro u v h
  apply (T.coneTreeLevelEquiv j x i k).injective
  apply Subtype.ext
  exact congrArg (fun z : NodeLevel (T i) (j+k) => z.val) h

/-- Cone levels are exactly the original descendants, without multiplicities. -/
noncomputable def coneNodeEquiv (k : ℕ) :
    NodeLevel (T.coneForest j x i) k ≃
      {z : NodeLevel (T i) (j+k) // (x i).val ≤ z.val} where
  toFun u := ⟨coneNodeMap T j x i k u, coneNodeMap_above T j x i k u⟩
  invFun z := (T.coneTreeLevelEquiv j x i k).symm ⟨z.val.val,z.val.property,z.property⟩
  left_inv u := by
    apply (T.coneTreeLevelEquiv j x i k).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    let y : {u : T i // (T i).level u = j+k ∧ (x i).val ≤ u} :=
      ⟨z.val.val,z.val.property,z.property⟩
    exact congrArg (fun u : {u : T i // (T i).level u = j+k ∧ (x i).val ≤ u} => u.val)
      ((T.coneTreeLevelEquiv j x i k).apply_symm_apply y)

theorem coneNodeMap_le_iff {k l : ℕ} (u : NodeLevel (T.coneForest j x i) k)
    (v : NodeLevel (T.coneForest j x i) l) :
    u.val ≤ v.val ↔ (coneNodeMap T j x i k u).val ≤ (coneNodeMap T j x i l v).val := by
  exact CompressedSourceSelection.node_le_iff (T.fullConeStrong j x i) sourceIdentity u.val v.val

/-- The cone predecessor maps to the absolute predecessor. -/
theorem coneNodeMap_parent (k : ℕ) (v : NodeLevel (T.coneForest j x i) (k+1)) :
    coneNodeMap T j x i k (treeParent (T.coneForest j x i) k v) =
      treeParent (T i) (j+k) (coneNodeMap T j x i (k+1) v) := by
  have ha := (coneNodeMap_le_iff T j x i _ _).mp
    (treeParent_covBy (T.coneForest j x i) k v).le
  exact ((tree_ancestor_iff (T i) (Nat.le_succ (j+k)) _ _).2 ha).symm.trans (by
    rw [ancestor_step (treeParent (T i)) (Nat.le_refl (j+k)), ancestor_self])

/-- Every absolute immediate successor of a cone node belongs to the cone.
Consequently the child fibre of that node is identical before and after
re-rooting. -/
noncomputable def coneChildEquiv (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    {v : NodeLevel (T.coneForest j x i) (k+1) //
      treeParent (T.coneForest j x i) k v = u} ≃
    {v : NodeLevel (T i) (j+k+1) // treeParent (T i) (j+k) v = coneNodeMap T j x i k u} := by
  let f (v : {v : NodeLevel (T.coneForest j x i) (k+1) //
      treeParent (T.coneForest j x i) k v = u}) :
      {v : NodeLevel (T i) (j+k+1) // treeParent (T i) (j+k) v = coneNodeMap T j x i k u} :=
    ⟨coneNodeMap T j x i (k+1) v.val, by
      rw [← coneNodeMap_parent, v.property]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    apply Subtype.ext
    exact coneNodeMap_injective T j x i (k+1) (congrArg Subtype.val he)
  · intro v
    have hu : (coneNodeMap T j x i k u).val ≤ v.val.val := by
      have h := (treeParent_covBy (T i) (j+k) v.val).le
      simpa only [v.property] using h
    let w : {z : NodeLevel (T i) (j+(k+1)) // (x i).val ≤ z.val} :=
      ⟨v.val,(coneNodeMap_above T j x i k u).trans hu⟩
    let z := (coneNodeEquiv T j x i (k+1)).symm w
    have hz : coneNodeMap T j x i (k+1) z = v.val :=
      congrArg (fun z : {z : NodeLevel (T i) (j+(k+1)) // (x i).val ≤ z.val} => z.val)
        ((coneNodeEquiv T j x i (k+1)).apply_symm_apply w)
    have hpar : treeParent (T.coneForest j x i) k z = u := by
      apply coneNodeMap_injective T j x i k
      rw [coneNodeMap_parent, hz, v.property]
    exact ⟨⟨z,hpar⟩,Subtype.ext hz⟩

theorem cone_children_card (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    (children (treeParent (T.coneForest j x i)) k u).card =
      (children (treeParent (T i)) (j+k) (coneNodeMap T j x i k u)).card := by
  classical
  calc
    _ = Fintype.card {v : NodeLevel (T.coneForest j x i) (k+1) //
        treeParent (T.coneForest j x i) k v = u} :=
      (Fintype.card_of_subtype _ (by intro a; simp [children])).symm
    _ = Fintype.card {v : NodeLevel (T i) (j+k+1) //
        treeParent (T i) (j+k) v = coneNodeMap T j x i k u} :=
      Fintype.card_congr (coneChildEquiv T j x i k u)
    _ = _ := Fintype.card_of_subtype _ (by intro a; simp [children])

/-- The root of the re-rooted tree is the specified ambient node. -/
theorem coneNodeMap_zero (u : NodeLevel (T.coneForest j x i) 0) :
    coneNodeMap T j x i 0 u = x i := by
  apply Subtype.ext
  exact ((T i).eq_of_le_of_level_eq (coneNodeMap_above T j x i 0 u)
    (by rw [(x i).property, (coneNodeMap T j x i 0 u).property, Nat.add_zero])).symm

/-- The walk in the full cone is the original conditional continuation law.
This identity uses the exact child-bijection, not constant branching. -/
theorem cone_treeWeight (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    treeWeight (T.coneForest j x i) k u =
      treeWeight (T i) (j+k) (coneNodeMap T j x i k u) / treeWeight (T i) j (x i) := by
  induction k with
  | zero =>
    rw [coneNodeMap_zero]
    exact (div_self (walkWeight_pos (treeParent (T i)) (treeParent_surjective (T i))
      (fun _ => 1) (by intro; norm_num) j (x i)).ne').symm
  | succ k ih =>
    change walkWeight (treeParent (T.coneForest j x i)) (fun _ => 1) (k+1) u = _
    rw [walkWeight]
    change treeWeight (T.coneForest j x i) k _ / _ = _
    rw [ih, cone_children_card, coneNodeMap_parent]
    change _ = (walkWeight (treeParent (T i)) (fun _ => 1) (j+k+1) _) / _
    rw [walkWeight]
    change treeWeight _ _ _ / _ / _ = treeWeight _ _ _ / _ / _
    ring

theorem cone_treeWeight_eq_coneWeight (k : ℕ) (u : NodeLevel (T.coneForest j x i) k) :
    treeWeight (T.coneForest j x i) k u =
      coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_add_right j k)
        (x i) (coneNodeMap T j x i k u) := by
  rw [cone_treeWeight]
  have ha := (tree_ancestor_iff (T i) (Nat.le_add_right j k) (x i) _).2
    (coneNodeMap_above T j x i k u)
  simp [coneWeight, ha, treeWeight]

end BoringMilliken.Density
