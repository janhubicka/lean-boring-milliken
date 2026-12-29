import BoringMilliken.RefinementIndexComposition

/-! # Exact safety under actual refinement composition

The first selected evolution uses the ambient first-edge labels. The
first actual selected forest relabels those edges by its actual children.
After selecting a second time, undo exactly that relabelling. The result
is the safety system of the actual geometric composite, including the
specified safe child on every prescription.
-/
namespace BoringMilliken
namespace OrderedSafety
variable {n m k : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

private theorem eq_of_boring_safe' {C : Fin n → Type u} (A B : OrderedSafety C)
    (hb : A.boring = B.boring) (hs : A.safe = B.safe) : A = B := by
  cases A
  cases B
  cases hb
  cases hs
  rfl

/-- Transporting to new child labels and immediately back leaves the
entire safety structure unchanged. -/
theorem transport_symm_transport (B : OrderedSafety C) (φ : ∀ i, C i ≃ D i) :
    (B.transport φ).transport (fun i => (φ i).symm) = B := by
  let A := (B.transport φ).transport (fun i => (φ i).symm)
  have he (f : Prescription C) :
      Prescription.mapChildren (fun i => (φ i).symm)
        (Prescription.mapChildren (fun i => φ i) f) = f :=
    Prescription.mapChildren_symm_map φ f
  have hb : A.boring = B.boring := by
    funext f
    exact congrArg B.boring (he f)
  have hs : A.safe = B.safe := by
    funext i f
    change (φ i).symm (φ i (B.safe i _)) = B.safe i f
    simp only [Equiv.symm_apply_apply, Equiv.symm_symm]
    exact congrArg (B.safe i) (he f)
  exact eq_of_boring_safe' A B hb hs

/-- Restricting safety to the same actual ordered range gives the same
structure across the canonical change of finite width. -/
theorem select_range_heq (B : OrderedSafety C) (e : OrderedSublevel m n)
    (a : OrderedSublevel k n) (h : Set.range e.index = Set.range a.index) :
    HEq (B.select e) (B.select a) := by
  have hw := e.range_card_eq a h
  subst k
  have he := eq_of_heq (e.heq_of_range_eq a h)
  cases he
  rfl

end OrderedSafety

namespace StabilizationState
universe w
variable {d : Nat} {κ : Type w} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- The child equivalence used in the intermediate actual forest,
restricted to the second selected sublevel. -/
noncomputable abbrev iteratedChildEquiv (n : Nat)
    (i : Fin (Q.selectedEvolution.width n)) :=
  X.ordered.selectedForestChildEquiv X.boring R.trees R.levels R.levels_eq
    R.strictMono (Q.levels n)
    ((R.target.ordered.selectedSublevel Q.trees Q.levels n).index i)

/-- The safety on the second selected evolution is literally one
selection along the composed index map and one relabelling of its
children. This is equality of structures, not only of boring predicates. -/
theorem iteratedSafety_eq (n : Nat) :
    Q.selectedEvolution.safety n =
      ((X.boring (R.levels (Q.levels n))).select (R.iteratedSublevel Q n)).transport
        (R.iteratedChildEquiv Q n) := by
  let e := X.ordered.selectedSublevel R.trees R.levels (Q.levels n)
  let a : OrderedSublevel (R.target.ordered.selectedNodes Q.trees Q.levels n).card
      (X.ordered.selectedNodes R.trees R.levels (Q.levels n)).card :=
    R.target.ordered.selectedSublevel Q.trees Q.levels n
  let φ := X.ordered.selectedForestChildEquiv X.boring R.trees R.levels R.levels_eq
    R.strictMono (Q.levels n)
  let B := X.boring (R.levels (Q.levels n))
  change ((B.select e).transport φ).select a =
    (B.select (e.compose a)).transport (fun i => φ (a.index i))
  exact (OrderedSafety.select_transport (B.select e) φ a).trans
    (congrArg (fun F => F.transport (fun i => φ (a.index i))) (OrderedSafety.select_compose B e a))

/-- Undo the intermediate child relabelling. The result agrees with the
geometric composite safety, after the canonical equality of widths and
node enumerations. In particular this retains the exact safe choices. -/
theorem compositeSafety_heq (n : Nat) :
    HEq ((Q.selectedEvolution.safety n).transport (fun i => (R.iteratedChildEquiv Q n i).symm))
      ((R.compose Q).selectedEvolution.safety n) := by
  rw [R.iteratedSafety_eq Q n]
  have h := OrderedSafety.transport_symm_transport
    ((X.boring (R.levels (Q.levels n))).select (R.iteratedSublevel Q n)) (R.iteratedChildEquiv Q n)
  refine (heq_of_eq h).trans ?_
  change HEq ((X.boring (R.levels (Q.levels n))).select (R.iteratedSublevel Q n))
    ((X.boring (R.levels (Q.levels n))).select (R.compositeSublevel Q n))
  exact (OrderedSafety.select_range_heq _ _ _ (R.compositeSublevel_range Q n)).symm

/-- Match a composite edge with the edge of the iterated selected
evolution by the unique actual intermediate child corresponding to the
same original immediate-child cone. -/
noncomputable def compositeChildEquiv (n : Nat)
    (i : Fin ((R.compose Q).selectedEvolution.width n)) :
    (R.compose Q).selectedEvolution.child n i ≃
      Q.selectedEvolution.child n (R.compositeIndex Q n i) :=
  (Equiv.cast (congrArg (X.ordered.Child (R.levels (Q.levels n)))
    (R.compositeIndex_spec Q n i).symm)).trans
      (R.iteratedChildEquiv Q n (R.compositeIndex Q n i))

end Refinement
end StabilizationState
end BoringMilliken
