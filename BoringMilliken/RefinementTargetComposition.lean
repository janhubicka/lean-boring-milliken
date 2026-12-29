import BoringMilliken.RefinementSafetyComposition

/-! # Edge targets of a geometric composite

The canonical index and child identifications for composed safety also
preserve the actual targets. This uses the uniqueness of a selected
descendant in each original immediate-child cone.
-/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

private theorem nextNode_cast (m : Nat) (a b : Fin (X.ordered.width m))
    (h : a = b) (v : X.ordered.Child m b) :
    X.forest.nextNode (X.ordered.enum m a)
      (Equiv.cast (congrArg (X.ordered.Child m) h.symm) v) =
      X.forest.nextNode (X.ordered.enum m b) v := by
  cases h
  rfl

/-- The child identification in the safety comparison preserves its
actual next-level target, after the canonical ordered index cast. -/
theorem compositeTarget_eq (n : Nat)
    (i : Fin ((R.compose Q).selectedEvolution.width n))
    (v : (R.compose Q).selectedEvolution.child n i) :
    R.compositeIndex Q (n + 1) ((R.compose Q).selectedEvolution.target n i v) =
      Q.selectedEvolution.target n (R.compositeIndex Q n i) (R.compositeChildEquiv Q n i v) := by
  let O := X.ordered
  let A := R.target.ordered
  let C := R.compose Q
  let m := Q.levels n
  let e := O.selectedSublevel R.trees R.levels m
  let f := A.selectedSublevel Q.trees Q.levels n
  let c := R.compositeSublevel Q n
  let e' := O.selectedSublevel R.trees R.levels (Q.levels (n + 1))
  let f' := A.selectedSublevel Q.trees Q.levels (n + 1)
  let c' := R.compositeSublevel Q (n + 1)
  let i' := R.compositeIndex Q n i
  let a := f.index i'
  have hi : e.index a = c.index i := R.compositeIndex_spec Q n i
  let v₀ := Equiv.cast (congrArg (O.Child (R.levels m)) hi.symm) v
  let w := R.iteratedChildEquiv Q n i' v₀
  let b := R.selectedEvolution.target m a v₀
  let z := Q.selectedEvolution.target n i' w
  let q := C.selectedEvolution.target n i v
  have ht := O.selectedStrongOrdered_target X.boring R.trees R.levels R.levels_eq R.strictMono m a w
  change R.target.evolution.target m a w =
    R.selectedEvolution.target m a ((R.iteratedChildEquiv Q n i').symm w) at ht
  have ht' : R.target.evolution.target m a w = b := by
    rw [ht]
    change R.selectedEvolution.target m a ((R.iteratedChildEquiv Q n i').symm
      (R.iteratedChildEquiv Q n i' v₀)) = b
    exact congrArg (R.selectedEvolution.target m a) ((R.iteratedChildEquiv Q n i').symm_apply_apply v₀)
  have hnode : R.target.forest.nextNode (A.enum m a) w = A.enum (m + 1) b := by
    have h := A.target_node R.target.boring m a w
    change A.enum (m + 1) (R.target.evolution.target m a w) = _ at h
    rw [ht'] at h
    exact h.symm
  have hQA := A.strongEvolution_child_ancestor R.target.boring Q.trees Q.levels Q.levels_eq
    Q.strictMono n i' w
  change R.target.forest.Ancestor (R.target.forest.nextNode (A.enum m a) w)
    (A.enum (Q.levels (n + 1)) (f'.index z)) at hQA
  rw [hnode] at hQA
  have hproj := (O.selectedStrongEnum_ancestor_iff R.trees R.levels R.levels_eq
    b (f'.index z)).1 hQA
  have hchild := O.strongEvolution_child_ancestor X.boring R.trees R.levels R.levels_eq R.strictMono m a v₀
  have hanc := X.forest.ancestor_trans hchild hproj
  have hn := nextNode_cast (X := X) (R.levels m) (e.index a) (c.index i) hi v
  change X.forest.nextNode (O.enum (R.levels m) (e.index a)) v₀ =
    X.forest.nextNode (O.enum (R.levels m) (c.index i)) v at hn
  change X.forest.Ancestor (X.forest.nextNode (O.enum (R.levels m) (e.index a)) v₀)
    (O.enum (R.levels (Q.levels (n + 1))) (e'.index (f'.index z))) at hanc
  rw [hn] at hanc
  have hq := O.strongEvolution_child_ancestor X.boring C.trees C.levels C.levels_eq C.strictMono n i v
  have hm := (X.ordered.composeStrong_mem_iff X.boring R.trees R.levels R.levels_eq
    R.strictMono Q.trees (Q.levels (n + 1)) (f'.index z)).2
    (A.selectedSublevel_mem Q.trees Q.levels (n + 1) z)
  have he := OrderedForest.selected_descendant_unique C.trees C.levels C.levels_eq n (C.levels (n + 1)) rfl
    (O.enum (C.levels n) (c.index i)) (O.selectedSublevel_mem C.trees C.levels n i) v
    (O.enum (C.levels (n + 1)) (c'.index q))
    (O.enum (C.levels (n + 1)) (e'.index (f'.index z))) hq hanc
    (O.selectedSublevel_mem C.trees C.levels (n + 1) q) hm
  have he' := (O.enum (C.levels (n + 1))).injective he
  change c'.index q = (R.iteratedSublevel Q (n + 1)).index z at he'
  have hc := R.compositeIndex_spec Q (n + 1) q
  exact (R.iteratedSublevel Q (n + 1)).injective (hc.trans he')

end Refinement
end StabilizationState
end BoringMilliken
