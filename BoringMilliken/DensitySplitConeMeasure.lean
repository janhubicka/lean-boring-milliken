import BoringMilliken.DensitySplitConeForest

/-! # Exact density identity for the split cone forest -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- The synchronized walk density is the independent product event. -/
theorem forest_walkDensity_eq_independent {d : ℕ} (T : Forest d)
    (n : ℕ) (D : Finset (T.ProductLevel n)) :
    walkDensity (productParent T) (fun _ => 1) n D =
      independentProbability (fun i => treeWeight (T i) n) (fun z => z ∈ D) := by
  classical
  unfold walkDensity independentProbability independentExpectation
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  apply Finset.sum_congr (by ext z; simp)
  intro z hz
  exact product_walkWeight_eq_prod T n z

variable {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- In the manuscript's notation, `dens D'_k = H_(j+1+k)(x)`.
The statement uses the actual cone forest, not a model whose measure is
assumed to coincide with the original extension-map probability. -/
theorem splitDenseEvent_density (k : ℕ) (D : Finset (T.ProductLevel (j+1+k))) :
    walkDensity (productParent (splitConeForest T j x)) (fun _ => 1) k
      (splitDenseEvent T j x k D) =
      forestExtensionProbability T (Nat.le_add_right (j+1) k) x D := by
  classical
  let e := splitEnum T j x
  let X (a : SplitChild T j x) := NodeLevel (T a.1) (j+1+k)
  let C := splitConeForest T j x
  let v (q : Fin (Fintype.card (SplitChild T j x))) := treeWeight (C q) k
  let w (a : SplitChild T j x) := coneWeight (treeParent (T a.1)) (fun _ => 1)
    (Nat.le_add_right (j+1) k) a.2.val
  let g (q : Fin (Fintype.card (SplitChild T j x))) :
      NodeLevel (C q) k ↪ X (e q) :=
    ⟨coneNodeMap (splitAmbient T j x) (j+1) (splitBase T j x) q k,
      coneNodeMap_injective (splitAmbient T j x) (j+1) (splitBase T j x) q k⟩
  let E (r : ∀ a, X a) : Prop :=
    gridGood (fun y => y ∈ D) (Equiv.piCurry (fun i (_ : ForestChild T j x i) =>
      NodeLevel (T i) (j+1+k)) r)
  have hw (q : Fin (Fintype.card (SplitChild T j x))) (y : NodeLevel (C q) k) :
      w (e q) (g q y) = v q y :=
    (cone_treeWeight_eq_coneWeight (splitAmbient T j x) (j+1) (splitBase T j x) q k y).symm
  have hz (q : Fin (Fintype.card (SplitChild T j x))) (y : X (e q))
      (hy : y ∉ Set.range (g q)) : w (e q) y = 0 := by
    have hn : ancestor (treeParent (T (e q).1)) (j+1) (Nat.le_add_right (j+1) k) y ≠
        (e q).2.val := by
      intro he
      have ha := (tree_ancestor_iff (T (e q).1) (Nat.le_add_right (j+1) k) _ y).1 he
      let z := (coneNodeEquiv (splitAmbient T j x) (j+1) (splitBase T j x) q k).symm ⟨y,ha⟩
      apply hy
      refine ⟨z,?_⟩
      have hh := (coneNodeEquiv (splitAmbient T j x) (j+1) (splitBase T j x) q k).apply_symm_apply
        ⟨y,ha⟩
      exact congrArg (fun z : {z : X (e q) // (e q).2.val.val ≤ z.val} => z.val) hh
    simp [w, coneWeight, hn]
  calc
    _ = independentProbability v (fun z => z ∈ splitDenseEvent T j x k D) :=
      forest_walkDensity_eq_independent C k _
    _ = independentProbability v
        (fun z => E (Equiv.piCongrLeft X e (fun q => g q (z q)))) := by
      congr 1
      funext z
      exact propext (mem_splitDenseEvent T j x k D z)
    _ = independentProbability (fun q => w (e q)) (fun z => E (Equiv.piCongrLeft X e z)) :=
      independentProbability_supported_map v (fun q => w (e q)) g hw hz
        (fun z => E (Equiv.piCongrLeft X e z))
    _ = independentProbability w E := independentProbability_reindex e w E
    _ = _ := by
      unfold forestExtensionProbability
      exact (gridProbability_sigma
        (fun i (a : ForestChild T j x i) =>
          coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_add_right (j+1) k) a.val)
          (fun y => y ∈ D)).symm

end BoringMilliken.Density
