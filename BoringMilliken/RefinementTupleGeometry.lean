import BoringMilliken.FiniteStabilizationGeometry

/-! # The tuple pullback reads precisely the projected geometric nodes -/
namespace BoringMilliken
open Milliken.GeneralTree
open LevelEvolution

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)

private theorem cast_boringTuple_val {E F : LevelEvolution} (h : E = F)
    (m : Nat) (x : E.BoringRootTuple m) :
    HEq ((Equiv.cast (congrArg (fun G : LevelEvolution => G.BoringRootTuple m) h) x).1) x.1 := by
  cases h
  rfl

/-- Relabelling the edges of the selected forest does not change any tuple index. -/
theorem selectedForestBoringTupleEquiv_val (m : Nat)
    (x : (O.strongEvolution B S levels hs hl).BoringRootTuple m) :
    (O.selectedForestBoringTupleEquiv B S levels hs hl m x).1 = x.1 := by
  let E := O.strongEvolution B S levels hs hl
  let R := O.selectedStrongOrdered B S levels hs hl
  let e := fun k i => O.selectedForestChildEquiv B S levels hs hl k i
  let C := fun k i => R.Child k i
  let h := O.selectedStrongEvolution_eq_relabel B S levels hs hl
  change (Equiv.cast (congrArg (fun G : LevelEvolution => G.BoringRootTuple m) h.symm)
    (RootTuple.relabelEquiv E C e m x)).1 = x.1
  exact eq_of_heq (cast_boringTuple_val h.symm m (RootTuple.relabelEquiv E C e m x))

/-- The selected-to-original root equivalence agrees with tree coordinates. -/
theorem selected_rootIndex_coord (a : Fin ((O.selectedStrongOrdered B S levels hs hl).width 0)) :
    (O.selectedStrongOrdered B S levels hs hl).rootIndexEquiv a =
      O.rootIndexEquiv (O.strongRootToAmbient S levels hs B hl a) := by
  rw [O.strongRootToAmbient_coord S levels hs B hl a]
  have h := O.selectedStrongEnum_ambient S levels hs 0 a
  exact congrArg (fun z : T.Level (levels 0) => z.1) h

end OrderedForest

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement)

/-- The ambient tuple map evaluates at exactly the projected selected node,
not just at a node with the same root or colour. -/
theorem ambientTuple_node (m : Nat) (x : R.target.Tuple m)
    (a : Fin (R.target.ordered.width 0)) :
    X.ordered.enum (R.levels m) ((R.ambientTuple m x).1 (R.roots a)) =
      ((X.forest.selectedStrongLevelEquiv R.trees R.levels R.levels_eq m)
        (R.target.ordered.enum m (x.1 a))).1 := by
  let y := (R.selectedTupleEquiv m).symm x
  have he : y.1 = x.1 := by
    have h := X.ordered.selectedForestBoringTupleEquiv_val X.boring R.trees R.levels
      R.levels_eq R.strictMono m y
    change (R.selectedTupleEquiv m y).1 = y.1 at h
    rw [(R.selectedTupleEquiv m).apply_symm_apply x] at h
    exact h.symm
  change X.ordered.enum (R.levels m)
    (X.ordered.strongRootTupleToAmbient X.boring R.trees R.levels R.levels_eq
      R.strictMono m y.1 (R.roots a)) = _
  have h := X.ordered.strongRootTupleToAmbient_apply X.boring R.trees R.levels R.levels_eq
    R.strictMono m y.1 a
  change _ = (X.ordered.selectedSublevel R.trees R.levels m).index (y.1 a) at h
  have h' := congrArg (X.ordered.enum (R.levels m)) h
  refine h'.trans ?_
  have he' : y.1 a = x.1 a := congrFun he a
  rw [he']
  exact (X.ordered.selectedStrongEnum_ambient R.trees R.levels R.levels_eq m (x.1 a)).symm

end Refinement
end StabilizationState
end BoringMilliken

namespace BoringMilliken
open Milliken.GeneralTree
open LevelEvolution

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)

/-- Reading a strong product's ambient root tuple yields the actual root
in each tree coordinate. -/
theorem strongAmbientRootTuple_node (a : Fin (O.width 0)) :
    O.enum (levels 0) (O.strongAmbientRootTuple B S levels hs hl a) =
      ⟨O.rootIndexEquiv a, ⟨(S (O.rootIndexEquiv a)).root,
        ((S (O.rootIndexEquiv a)).root_level).trans (congrFun (hs (O.rootIndexEquiv a)) 0)⟩⟩ := by
  let roots := O.strongRootToAmbient S levels hs B hl
  let j := roots.symm a
  have hc := O.strongRootToAmbient_coord S levels hs B hl j
  change O.rootIndexEquiv (roots j) = O.strongRootCoord S levels j at hc
  rw [roots.apply_symm_apply a] at hc
  have hj := O.selectedRoot_index_eq S levels hs j
  rw [← hc] at hj
  change O.enum (levels 0) ((O.selectedSublevel S levels 0).index j) = _
  rw [hj]
  exact (O.enum (levels 0)).apply_symm_apply _

end OrderedForest

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- Coordinatewise geometric composite of two actual refinements. -/
noncomputable def composeTrees (i : Fin (d + 1)) : StrongSubtree (X.forest i) :=
  StrongComposition.compose (R.trees i) (Q.trees i)

theorem composeTrees_levels (i : Fin (d + 1)) :
    (R.composeTrees Q i).levels = R.levels ∘ Q.levels := by
  change (R.trees i).levels ∘ (Q.trees i).levels = _
  rw [R.levels_eq i, Q.levels_eq i]

/-- Root boringness survives geometric composition. The remaining
boringness obligation is the joint boundary map at every new gap. -/
theorem composeTrees_root_boring :
    (X.ordered.strongAmbientRootTuple X.boring (R.composeTrees Q)
      (R.levels ∘ Q.levels) (R.composeTrees_levels Q)
      (R.strictMono.comp Q.strictMono)).Boring := by
  let O := X.ordered
  let A := R.target.ordered
  let C := R.composeTrees Q
  let hl := R.strictMono.comp Q.strictMono
  let x : R.target.Tuple (Q.levels 0) :=
    ⟨A.strongAmbientRootTuple R.target.boring Q.trees Q.levels Q.levels_eq Q.strictMono,
      Q.isBoring.ambient_root_boring⟩
  let y := R.ambientTuple (Q.levels 0) x
  have he : O.strongAmbientRootTuple X.boring C (R.levels ∘ Q.levels)
      (R.composeTrees_levels Q) hl = y.1 := by
    funext a
    apply (O.enum (R.levels (Q.levels 0))).injective
    let b := R.roots.symm a
    have hab : R.roots b = a := R.roots.apply_symm_apply a
    have h := R.ambientTuple_node (Q.levels 0) x b
    change O.enum (R.levels (Q.levels 0)) (y.1 (R.roots b)) = _ at h
    rw [hab] at h
    rw [h]
    have hroot := O.strongAmbientRootTuple_node X.boring C (R.levels ∘ Q.levels)
      (R.composeTrees_levels Q) hl a
    change O.enum (R.levels (Q.levels 0)) _ = _ at hroot
    rw [hroot]
    have hq := A.strongAmbientRootTuple_node R.target.boring Q.trees Q.levels Q.levels_eq Q.strictMono b
    change A.enum (Q.levels 0) (x.1 b) = _ at hq
    rw [hq]
    have hc := O.selected_rootIndex_coord X.boring R.trees R.levels R.levels_eq R.strictMono b
    change A.rootIndexEquiv b = O.rootIndexEquiv (R.roots b) at hc
    rw [hab] at hc
    -- Both underlying nodes are the projection of the same root.
    have hi : (O.rootIndexEquiv a) = A.rootIndexEquiv b := hc.symm
    apply Sigma.ext hi
    -- Eliminate the coordinate equality before comparing the dependent nodes.
    generalize hia : O.rootIndexEquiv a = i at hi ⊢
    generalize hib : A.rootIndexEquiv b = j at hi ⊢
    cases hi
    apply heq_of_eq
    apply Subtype.ext
    rfl
  rw [he]
  exact y.2

end Refinement
end StabilizationState
end BoringMilliken
