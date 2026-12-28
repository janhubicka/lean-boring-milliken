import BoringMilliken.SelectedForestOrder
import BoringMilliken.RelabelEvolution

/-! # The selected forest's children and boring system

An actual child in the selected forest and an edge of the selected level
evolution have the same endpoint. The original ordered safety transports
across this bijection; no independent choice hypothesis is used.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)

/-- The selected next-level endpoints with a specified parent. -/
abbrev selectedChildEndpoints (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :=
  {j : Fin ((O.strongEvolution B S levels hs hlevels).width (n + 1)) //
    (O.strongEvolutionParentEdges B S levels hs hlevels).parent n j = i}

/-- An induced edge names its unique selected endpoint. -/
noncomputable def evolutionChildEndpoint (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n))
    (v : (O.strongEvolution B S levels hs hlevels).child n i) :
    O.selectedChildEndpoints B S levels hs hlevels n i :=
  ⟨(O.strongEvolution B S levels hs hlevels).target n i v,
    (O.strongEvolutionParentEdges B S levels hs hlevels).parent_target n i v⟩

/-- Actual selected-forest children name the same parent-indexed endpoints. -/
noncomputable def selectedForestChildEndpoint (n : Nat)
    (i : Fin ((O.selectedStrongOrdered B S levels hs hlevels).width n))
    (v : (O.selectedStrongOrdered B S levels hs hlevels).Child n i) :
    O.selectedChildEndpoints B S levels hs hlevels n i := by
  let C := T.selectedStrongForest S
  let en := O.selectedStrongEnum S levels hs
  let j := (en (n + 1)).symm (C.nextNode (en n i) v)
  refine ⟨j, ?_⟩
  apply (O.selectedStrongEnum_parent_iff B S levels hs hlevels n i j).1
  change C.Ancestor (en n i) (en (n + 1) j)
  rw [(en (n + 1)).apply_symm_apply]
  exact C.ancestor_next _ v

/-- The induced child labels are equivalent to their parent-indexed endpoints. -/
noncomputable def evolutionChildEndpointEquiv (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :
    (O.strongEvolution B S levels hs hlevels).child n i ≃
      O.selectedChildEndpoints B S levels hs hlevels n i := by
  apply Equiv.ofBijective (O.evolutionChildEndpoint B S levels hs hlevels n i)
  constructor
  · intro a b hab
    apply O.strongEvolution_target_child_injective B S levels hs hlevels n i
    exact congrArg Subtype.val hab
  · rintro ⟨j, hj⟩
    let E := O.strongEvolution B S levels hs hlevels
    let D := O.strongEvolutionParentEdges B S levels hs hlevels
    let v : E.child n i := hj ▸ D.child n j
    have hp : (⟨i, v⟩ : Σ x : Fin (E.width n), E.child n x) =
        ⟨D.parent n j, D.child n j⟩ := by
      apply Sigma.ext hj.symm
      exact eqRec_heq hj _
    have he : E.target n i v = j :=
      (congrArg (fun p : Σ x : Fin (E.width n), E.child n x => E.target n p.1 p.2) hp).trans
        (D.target_eq n j)
    exact ⟨v, Subtype.ext he⟩

/-- Actual forest children are equivalent to the same parent-indexed endpoints. -/
noncomputable def selectedForestChildEndpointEquiv (n : Nat)
    (i : Fin ((O.selectedStrongOrdered B S levels hs hlevels).width n)) :
    (O.selectedStrongOrdered B S levels hs hlevels).Child n i ≃
      O.selectedChildEndpoints B S levels hs hlevels n i := by
  let C := T.selectedStrongForest S
  let en := O.selectedStrongEnum S levels hs
  apply Equiv.ofBijective (O.selectedForestChildEndpoint B S levels hs hlevels n i)
  constructor
  · intro a b hab
    apply C.nextNode_injective (en n i)
    apply (en (n + 1)).symm.injective
    exact congrArg Subtype.val hab
  · rintro ⟨j, hj⟩
    have hanc : C.Ancestor (en n i) (en (n + 1) j) :=
      (O.selectedStrongEnum_parent_iff B S levels hs hlevels n i j).2 hj
    obtain ⟨v, hv⟩ := C.exists_child_of_ancestor (en n i) (en (n + 1) j) hanc
    refine ⟨v, ?_⟩
    apply Subtype.ext
    change (en (n + 1)).symm (C.nextNode (en n i) v) = j
    rw [hv]
    exact (en (n + 1)).symm_apply_apply j

/-- Relabel the selected evolution's child edges by actual selected-forest
children, preserving the selected endpoint. -/
noncomputable def selectedForestChildEquiv (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :
    (O.strongEvolution B S levels hs hlevels).child n i ≃
      (O.selectedStrongOrdered B S levels hs hlevels).Child n i :=
  (O.evolutionChildEndpointEquiv B S levels hs hlevels n i).trans
    (O.selectedForestChildEndpointEquiv B S levels hs hlevels n i).symm

/-- Transport the selected evolution's ordered safety to the genuine forest. -/
noncomputable def selectedStrongBoringSystem :
    (O.selectedStrongOrdered B S levels hs hlevels).BoringSystem :=
  fun n => ((O.strongEvolution B S levels hs hlevels).safety n).transport
    (O.selectedForestChildEquiv B S levels hs hlevels n)

/-- The two immediate target maps agree through the child equivalence. -/
theorem selectedStrongOrdered_target (n : Nat)
    (i : Fin ((O.selectedStrongOrdered B S levels hs hlevels).width n))
    (v : (O.selectedStrongOrdered B S levels hs hlevels).Child n i) :
    ((O.selectedStrongOrdered B S levels hs hlevels).toLevelEvolution
      (O.selectedStrongBoringSystem B S levels hs hlevels)).target n i v =
      (O.strongEvolution B S levels hs hlevels).target n i
        ((O.selectedForestChildEquiv B S levels hs hlevels n i).symm v) := by
  let e := O.selectedForestChildEquiv B S levels hs hlevels n i
  let A := O.selectedForestChildEndpointEquiv B S levels hs hlevels n i
  let G := O.evolutionChildEndpointEquiv B S levels hs hlevels n i
  have he : A (e (e.symm v)) = A v := congrArg A (e.apply_symm_apply v)
  have he' : G (e.symm v) = A v := by
    change A (A.symm (G (e.symm v))) = A v at he
    exact (A.apply_symm_apply _).symm.trans he
  exact (congrArg Subtype.val he').symm

/-- The actual selected forest is the selected evolution with only its
edge labels changed. -/
theorem selectedStrongEvolution_eq_relabel :
    (O.selectedStrongOrdered B S levels hs hlevels).toLevelEvolution
      (O.selectedStrongBoringSystem B S levels hs hlevels) =
    (O.strongEvolution B S levels hs hlevels).relabel
      (fun n i => (O.selectedStrongOrdered B S levels hs hlevels).Child n i)
      (fun n i => O.selectedForestChildEquiv B S levels hs hlevels n i) := by
  let R := O.selectedStrongOrdered B S levels hs hlevels
  let E := O.strongEvolution B S levels hs hlevels
  have ht : (fun n i v => (R.toLevelEvolution (O.selectedStrongBoringSystem B S levels hs hlevels)).target n i v) =
      (fun n i v => E.target n i ((O.selectedForestChildEquiv B S levels hs hlevels n i).symm v)) := by
    funext n i v
    exact O.selectedStrongOrdered_target B S levels hs hlevels n i v
  change LevelEvolution.mk _ _ _ _ _ = LevelEvolution.mk _ _ _ _ _
  congr 1

end OrderedForest
end BoringMilliken
