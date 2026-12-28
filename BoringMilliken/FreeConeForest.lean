import BoringMilliken.FreeConeParents
import BoringMilliken.RelabelEvolution
import BoringMilliken.RootSetDefaultVector
import BoringMilliken.SelectedForestSafety

/-! # Realizing a free-cone evolution as an actual forest

The realization interface records actual nodes and ancestry, not an
independence condition. Its order, child identification, safety system, and
boring tuple equivalence are then constructed uniformly.
-/
namespace BoringMilliken
namespace LevelEvolution.FreeConeSelection

variable {E : LevelEvolution} (F : E.FreeConeSelection)

private theorem cast_boring_rootTuple_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (k : Nat) (x : E₁.BoringRootTuple k) :
    HEq ((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple k) h)) x).1 x.1 := by
  cases h
  rfl

/-- A forest whose levels and edges realize a free-cone selection. -/
structure ForestModel (d : Nat) where
  forest : Forest d
  enum : ∀ k, Fin (F.width k) ≃ forest.Level k
  target_ancestor : ∀ k i v,
    forest.Ancestor (enum k i) (enum (k + 1) (F.unconditionedEvolution.target k i v))
  target_injective : ∀ k i, Function.Injective (F.unconditionedEvolution.target k i)

namespace ForestModel
variable {F} {d : Nat} (M : F.ForestModel d)

/-- The predecessor in the free evolution is the actual forest parent. -/
theorem parent_iff (k : Nat) (i : Fin (F.width k)) (j : Fin (F.width (k + 1))) :
    M.forest.Ancestor (M.enum k i) (M.enum (k + 1) j) ↔
      F.parentEdges.parent k j = i := by
  let D := F.parentEdges
  have ha : M.forest.Ancestor (M.enum k (D.parent k j)) (M.enum (k + 1) j) := by
    have h := M.target_ancestor k (D.parent k j) (D.child k j)
    have he : F.unconditionedEvolution.target k (D.parent k j) (D.child k j) = j := D.target_eq k j
    exact congrArg (M.enum (k + 1)) he ▸ h
  constructor
  · intro h
    exact ((M.enum k).injective (M.forest.ancestor_unique _ _ _ h ha)).symm
  · intro h
    rw [← h]
    exact ha

/-- The realized forest inherits the common free-cone order. -/
noncomputable def ordered : OrderedForest M.forest where
  width := F.width
  enum := M.enum
  coherent := by
    intro k x y hxy a b
    let D := F.parentEdges
    let ja := (M.enum (k + 1)).symm (M.forest.nextNode (M.enum k x) a)
    let jb := (M.enum (k + 1)).symm (M.forest.nextNode (M.enum k y) b)
    have ha : D.parent k ja = x := by
      apply (M.parent_iff k x ja).1
      rw [(M.enum (k + 1)).apply_symm_apply]
      exact M.forest.ancestor_next _ a
    have hb : D.parent k jb = y := by
      apply (M.parent_iff k y jb).1
      rw [(M.enum (k + 1)).apply_symm_apply]
      exact M.forest.ancestor_next _ b
    have hp : D.parent k ja < D.parent k jb := by rw [ha, hb]; exact hxy
    have h := F.unconditionedEvolution.target_order k (D.parent k ja) (D.parent k jb)
      hp (D.child k ja) (D.child k jb)
    change ja < jb
    have hea : F.unconditionedEvolution.target k (D.parent k ja) (D.child k ja) = ja := D.target_eq k ja
    have heb : F.unconditionedEvolution.target k (D.parent k jb) (D.child k jb) = jb := D.target_eq k jb
    exact lt_of_le_of_lt (le_of_eq hea.symm) (lt_of_lt_of_le h (le_of_eq heb))

/-- Endpoints immediately below a specified free parent. -/
abbrev ChildEndpoints (_M : F.ForestModel d) (k : Nat) (i : Fin (F.width k)) :=
  {j : Fin (F.width (k + 1)) // F.parentEdges.parent k j = i}

noncomputable def freeChildEndpoint (k : Nat) (i : Fin (F.width k))
    (v : F.unconditionedEvolution.child k i) : M.ChildEndpoints k i :=
  ⟨F.unconditionedEvolution.target k i v, F.parentEdges.parent_target k i v⟩

noncomputable def actualChildEndpoint (k : Nat) (i : Fin (F.width k))
    (v : M.ordered.Child k i) : M.ChildEndpoints k i := by
  let j := (M.enum (k + 1)).symm (M.forest.nextNode (M.enum k i) v)
  refine ⟨j, ?_⟩
  apply (M.parent_iff k i j).1
  rw [(M.enum (k + 1)).apply_symm_apply]
  exact M.forest.ancestor_next _ v

noncomputable def freeChildEndpointEquiv (k : Nat) (i : Fin (F.width k)) :
    F.unconditionedEvolution.child k i ≃ M.ChildEndpoints k i := by
  apply Equiv.ofBijective (M.freeChildEndpoint k i)
  constructor
  · intro a b hab
    apply M.target_injective k i
    exact congrArg Subtype.val hab
  · rintro ⟨j, hj⟩
    let G := F.unconditionedEvolution
    let D := F.parentEdges
    let v : G.child k i := hj ▸ D.child k j
    have hp : (⟨i, v⟩ : Σ x : Fin (G.width k), G.child k x) =
        ⟨D.parent k j, D.child k j⟩ := by
      apply Sigma.ext hj.symm
      exact eqRec_heq hj _
    have he : G.target k i v = j :=
      (congrArg (fun p : Σ x : Fin (G.width k), G.child k x => G.target k p.1 p.2) hp).trans
        (D.target_eq k j)
    exact ⟨v, Subtype.ext he⟩

noncomputable def actualChildEndpointEquiv (k : Nat) (i : Fin (F.width k)) :
    M.ordered.Child k i ≃ M.ChildEndpoints k i := by
  apply Equiv.ofBijective (M.actualChildEndpoint k i)
  constructor
  · intro a b hab
    apply M.forest.nextNode_injective (M.enum k i)
    apply (M.enum (k + 1)).symm.injective
    exact congrArg Subtype.val hab
  · rintro ⟨j, hj⟩
    have hanc : M.forest.Ancestor (M.enum k i) (M.enum (k + 1) j) :=
      (M.parent_iff k i j).2 hj
    obtain ⟨v, hv⟩ := M.forest.exists_child_of_ancestor (M.enum k i) (M.enum (k + 1) j) hanc
    refine ⟨v, ?_⟩
    apply Subtype.ext
    change (M.enum (k + 1)).symm (M.forest.nextNode (M.enum k i) v) = j
    rw [hv]
    exact (M.enum (k + 1)).symm_apply_apply j

/-- The free edge labels are precisely the actual immediate children. -/
noncomputable def childEquiv (k : Nat) (i : Fin (F.width k)) :
    F.unconditionedEvolution.child k i ≃ M.ordered.Child k i :=
  (M.freeChildEndpointEquiv k i).trans (M.actualChildEndpointEquiv k i).symm

/-- Transport the free-cone safety system to the actual forest. -/
noncomputable def boringSystem : M.ordered.BoringSystem :=
  fun k => (F.unconditionedEvolution.safety k).transport (M.childEquiv k)

theorem ordered_target (k : Nat) (i : Fin (F.width k)) (v : M.ordered.Child k i) :
    (M.ordered.toLevelEvolution M.boringSystem).target k i v =
      F.unconditionedEvolution.target k i ((M.childEquiv k i).symm v) := by
  let e := M.childEquiv k i
  let A := M.actualChildEndpointEquiv k i
  let G := M.freeChildEndpointEquiv k i
  have he : A (e (e.symm v)) = A v := congrArg A (e.apply_symm_apply v)
  have he' : G (e.symm v) = A v := by
    change A (A.symm (G (e.symm v))) = A v at he
    exact (A.apply_symm_apply _).symm.trans he
  exact (congrArg Subtype.val he').symm

/-- Actual edges and their safety are exactly a relabelling of free edges. -/
theorem evolution_eq_relabel :
    M.ordered.toLevelEvolution M.boringSystem =
      F.unconditionedEvolution.relabel (fun k i => M.ordered.Child k i)
        (fun k i => M.childEquiv k i) := by
  have ht : (fun k i v => (M.ordered.toLevelEvolution M.boringSystem).target k i v) =
      (fun k i v => F.unconditionedEvolution.target k i ((M.childEquiv k i).symm v)) := by
    funext k i v
    exact M.ordered_target k i v
  change LevelEvolution.mk _ _ _ _ _ = LevelEvolution.mk _ _ _ _ _
  congr 1

/-- Boring root tuples agree in the realization and the common evolution. -/
noncomputable def boringRootTupleEquiv (k : Nat) :
    (M.ordered.toLevelEvolution M.boringSystem).BoringRootTuple k ≃
      F.unconditionedEvolution.BoringRootTuple k :=
  (Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple k)
    M.evolution_eq_relabel)).trans
      (RootTuple.relabelEquiv F.unconditionedEvolution
        (fun k i => M.ordered.Child k i) (fun k i => M.childEquiv k i) k).symm

/-- The tuple identification preserves every ordered endpoint index. -/
theorem boringRootTupleEquiv_val (k : Nat)
    (x : (M.ordered.toLevelEvolution M.boringSystem).BoringRootTuple k) :
    (M.boringRootTupleEquiv k x).1 = x.1 := by
  apply eq_of_heq
  exact cast_boring_rootTuple_heq M.evolution_eq_relabel k x

/-- The same identification, starting with actual forest product tuples. -/
noncomputable def boringProductEquiv (k : Nat) :
    M.ordered.BoringProductTuple M.boringSystem k ≃
      F.unconditionedEvolution.BoringRootTuple k :=
  (M.ordered.boringProductRootEquiv M.boringSystem k).trans (M.boringRootTupleEquiv k)

/-- At each component the identified free endpoint is the index of the
corresponding actual product node. -/
theorem boringProductEquiv_component (k : Nat)
    (v : M.ordered.BoringProductTuple M.boringSystem k) (i : Fin d) :
    HEq ((M.boringProductEquiv k v).1 (M.ordered.rootIndexEquiv.symm i))
      ((M.enum (0 + k)).symm ⟨i, v.1 i⟩) := by
  have hv := M.boringRootTupleEquiv_val k (M.ordered.boringProductRootEquiv M.boringSystem k v)
  change (M.boringProductEquiv k v).1 = (M.ordered.boringProductRootEquiv M.boringSystem k v).1 at hv
  rw [hv]
  exact M.ordered.boringProductRootEquiv_component M.boringSystem k v i

end ForestModel
end LevelEvolution.FreeConeSelection
end BoringMilliken
