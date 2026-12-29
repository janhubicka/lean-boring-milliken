import BoringMilliken.SublevelConditioning

/-! # Associativity of ordered safety on selected sublevels

Selecting nodes twice is the same as selecting their composite ordered
sublevel, both for admissible prescriptions and for the specified safe
choices. In particular, this is a statement about the entire safety
structure, not merely about the predicate of boringness.
-/
namespace BoringMilliken

namespace OrderedSublevel
variable {k m n : Nat}

/-- Composition of two ordered selections. -/
abbrev compose (e : OrderedSublevel m n) (a : OrderedSublevel k m) :
    OrderedSublevel k n where
  index i := e.index (a.index i)
  injective := fun _ _ h => a.injective (e.injective h)
  lt_iff i j := (e.lt_iff (a.index i) (a.index j)).trans (a.lt_iff i j)

@[simp] theorem compose_index (e : OrderedSublevel m n) (a : OrderedSublevel k m)
    (i : Fin k) : (e.compose a).index i = e.index (a.index i) := rfl

end OrderedSublevel

namespace Prescription
variable {k m n : Nat} {C : Fin n → Type u}

/-- Extending twice by missing values agrees exactly with extending along
the composite selection. This includes all originally unselected nodes. -/
theorem liftSublevel_compose (e : OrderedSublevel m n) (a : OrderedSublevel k m)
    (f : Prescription (fun i => C ((e.compose a).index i))) :
    (f.liftSublevel a).liftSublevel e = f.liftSublevel (e.compose a) := by
  funext x
  by_cases hx : ∃ j, e.index j = x
  · obtain ⟨j, rfl⟩ := hx
    by_cases hj : ∃ i, a.index i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [liftSublevel_selected, liftSublevel_selected]
      exact (liftSublevel_selected (e.compose a) f i).symm
    · have hnj : ∀ i, a.index i ≠ j := not_exists.mp hj
      have hnc : ∀ i, (e.compose a).index i ≠ e.index j :=
        fun i h => hnj i (e.injective h)
      rw [liftSublevel_selected, @liftSublevel_unselected k m (fun j => C (e.index j)) a f j hnj,
        liftSublevel_unselected (e.compose a) f _ hnc]
  · have hnx : ∀ j, e.index j ≠ x := not_exists.mp hx
    have hnc : ∀ i, (e.compose a).index i ≠ x := fun i => hnx (a.index i)
    rw [liftSublevel_unselected e _ x hnx, liftSublevel_unselected (e.compose a) f x hnc]

end Prescription

namespace OrderedSafety
variable {k m n : Nat} {C : Fin n → Type u}

/-- Empty conditioning is just ordered restriction, with original
prescriptions at omitted nodes absent rather than fixed. -/
noncomputable def select (B : OrderedSafety C) (e : OrderedSublevel m n) :
    OrderedSafety (fun i => C (e.index i)) :=
  B.conditionedSublevel e Prescription.empty B.boring_empty (by intro i; rfl)

@[simp] theorem select_boring (B : OrderedSafety C) (e : OrderedSublevel m n)
    (f : Prescription (fun i => C (e.index i))) :
    (B.select e).boring f ↔ B.boring (f.liftSublevel e) := by
  change B.boring (Prescription.empty.overlay (f.liftSublevel e)) ↔ _
  rfl

@[simp] theorem select_safe (B : OrderedSafety C) (e : OrderedSublevel m n)
    (i : Fin m) (f : Prescription (fun j => C (e.index j))) :
    (B.select e).safe i f = B.safe (e.index i) (f.liftSublevel e) := by
  change B.safe (e.index i)
    ((Prescription.empty.before (e.index i)).overlay (f.liftSublevel e)) = _
  apply congrArg (B.safe (e.index i))
  funext x
  simp [Prescription.before, Prescription.restrict, Prescription.empty, Prescription.overlay]

private theorem eq_of_boring_safe {D : Fin k → Type u} (A B : OrderedSafety D)
    (hbor : A.boring = B.boring) (hsafe : A.safe = B.safe) : A = B := by
  cases A
  cases B
  cases hbor
  cases hsafe
  rfl

/-- Selection is associative as a safety structure, including the actual
safe child chosen for every input prescription, admissible or not. -/
theorem select_compose (B : OrderedSafety C) (e : OrderedSublevel m n)
    (a : OrderedSublevel k m) :
    (B.select e).select a = B.select (e.compose a) := by
  apply eq_of_boring_safe
  · funext f
    apply propext
    exact ((select_boring (B.select e) a f).trans (select_boring B e (f.liftSublevel a))).trans
      ((Iff.of_eq (congrArg B.boring (Prescription.liftSublevel_compose e a f))).trans
      (select_boring B (e.compose a) f).symm)
  · funext i f
    rw [select_safe, select_safe, select_safe, Prescription.liftSublevel_compose]

end OrderedSafety
end BoringMilliken
