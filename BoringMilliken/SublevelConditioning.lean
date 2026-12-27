import BoringMilliken.SuffixConditioning

/-! # Conditioning on an ordered selection of level nodes

The nodes left free need not form a final interval.  An order-preserving
injection selects them, and a fixed boring prescription may use any of the
other nodes.  The induced system again satisfies ordered safety; at a selected
node its safe choice sees the fixed and free prescriptions only to its left.
This is a finite-level statement, not an infinite-branch construction.
-/

namespace BoringMilliken

/-- A selection of level nodes, in their original left-to-right order. -/
structure OrderedSublevel (m n : Nat) where
  index : Fin m → Fin n
  injective : Function.Injective index
  lt_iff : ∀ i j, index i < index j ↔ i < j

namespace Prescription

variable {m n : Nat} {Child : Fin n → Type u}

/-- Extend a prescription by leaving every unselected node unassigned. -/
noncomputable def liftSublevel (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) : Prescription Child := by
  classical
  exact fun x => if h : ∃ i, e.index i = x then
    (Classical.choose_spec h) ▸ f (Classical.choose h)
  else none

@[simp] theorem liftSublevel_selected (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) (i : Fin m) :
    f.liftSublevel e (e.index i) = f i := by
  classical
  unfold liftSublevel
  split
  next h =>
    have transport (j : Fin m) (p : e.index j = e.index i) :
        Eq.ndrec (motive := fun x => Option (Child x)) (f j) p = f i := by
      have he : j = i := e.injective p
      subst j
      rfl
    exact transport _ _
  next h => exact False.elim (h ⟨i, rfl⟩)

@[simp] theorem liftSublevel_unselected (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) (x : Fin n)
    (hx : ∀ i, e.index i ≠ x) : f.liftSublevel e x = none := by
  classical
  simp [liftSublevel, not_exists.mpr hx]

/-- Extend a mask by `false` off the selected nodes. -/
noncomputable def liftSublevelMask (e : OrderedSublevel m n) (keep : Fin m → Bool) :
    Fin n → Bool := by
  classical
  exact fun x => if h : ∃ i, e.index i = x then keep (Classical.choose h) else false

@[simp] theorem liftSublevelMask_selected (e : OrderedSublevel m n)
    (keep : Fin m → Bool) (i : Fin m) :
    liftSublevelMask e keep (e.index i) = keep i := by
  classical
  unfold liftSublevelMask
  split
  next h => rw [e.injective (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i, rfl⟩)

@[simp] theorem liftSublevel_restrict (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) (keep : Fin m → Bool) :
    (f.restrict keep).liftSublevel e = (f.liftSublevel e).restrict (liftSublevelMask e keep) := by
  funext x
  by_cases hx : ∃ i, e.index i = x
  · obtain ⟨i, rfl⟩ := hx
    simp [restrict]
  · have hx' : ∀ i, e.index i ≠ x := not_exists.mp hx
    simp [restrict, liftSublevel_unselected _ _ _ hx']

@[simp] theorem liftSublevel_before (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) (i : Fin m) :
    (f.before i).liftSublevel e = (f.liftSublevel e).before (e.index i) := by
  funext x
  by_cases hx : ∃ j, e.index j = x
  · obtain ⟨j, rfl⟩ := hx
    simp [before, restrict, e.lt_iff]
  · have hx' : ∀ j, e.index j ≠ x := not_exists.mp hx
    simp [before, restrict, liftSublevel_unselected _ _ _ hx']

@[simp] theorem liftSublevel_insert (e : OrderedSublevel m n)
    (f : Prescription (fun i => Child (e.index i))) (i : Fin m)
    (v : Child (e.index i)) :
    (f.insert i v).liftSublevel e = (f.liftSublevel e).insert (e.index i) v := by
  funext x
  by_cases hx : ∃ j, e.index j = x
  · obtain ⟨j, rfl⟩ := hx
    by_cases h : i = j
    · subst j; simp
    · have h' : e.index i ≠ e.index j := fun he => h (e.injective he)
      simp [insert_ne _ _ _ _ h, insert_ne _ _ _ _ h']
  · have hx' : ∀ j, e.index j ≠ x := not_exists.mp hx
    simp [liftSublevel_unselected _ _ _ hx', insert_ne _ _ _ _ (hx' i)]

@[simp] theorem liftSublevel_empty (e : OrderedSublevel m n) :
    (Prescription.empty : Prescription (fun i => Child (e.index i))).liftSublevel e =
      Prescription.empty := by
  funext x
  by_cases hx : ∃ i, e.index i = x
  · obtain ⟨i, rfl⟩ := hx; simp [Prescription.empty]
  · have hx' : ∀ i, e.index i ≠ x := not_exists.mp hx
    simp [Prescription.empty, liftSublevel_unselected _ _ _ hx']

end Prescription

namespace OrderedSafety

variable {m n : Nat} {Child : Fin n → Type u}

/-- Fix a boring prescription outside an arbitrary ordered sublevel. -/
noncomputable def conditionedSublevel (B : OrderedSafety Child) (e : OrderedSublevel m n)
    (q : Prescription Child) (hq : B.boring q)
    (hdisjoint : ∀ i, q (e.index i) = none) :
    OrderedSafety (fun i => Child (e.index i)) where
  boring := fun f => B.boring (q.overlay (f.liftSublevel e))
  nonempty := by
    refine ⟨Prescription.empty, ?_⟩
    simp only [Prescription.liftSublevel_empty]
    have he : q.overlay Prescription.empty = q := by
      funext x
      cases hx : q x <;> simp [Prescription.overlay, Prescription.empty, hx]
    rw [he]
    exact hq
  hereditary := by
    intro f hf keep
    rw [Prescription.liftSublevel_restrict]
    exact B.conditioned_restrict q (f.liftSublevel e) hf _
  safe := fun i a => B.safe (e.index i) ((q.before (e.index i)).overlay (a.liftSublevel e))
  safety := by
    intro f hf i hi
    rw [Prescription.liftSublevel_insert, Prescription.liftSublevel_before]
    exact B.conditioned_insert q (f.liftSublevel e) hf (e.index i) (hdisjoint i) (by simpa using hi)

@[simp] theorem conditionedSublevel_boring (B : OrderedSafety Child) (e : OrderedSublevel m n)
    (q : Prescription Child) (hq : B.boring q) (hdisjoint : ∀ i, q (e.index i) = none)
    (f : Prescription (fun i => Child (e.index i))) :
    (B.conditionedSublevel e q hq hdisjoint).boring f ↔
      B.boring (q.overlay (f.liftSublevel e)) := Iff.rfl

end OrderedSafety
end BoringMilliken
