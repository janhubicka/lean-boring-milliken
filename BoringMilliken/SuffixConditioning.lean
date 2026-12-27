import BoringMilliken.ConditionedCompletion

/-! # Restriction and conditioning on a final interval of nodes

A fixed prescription occupies nodes outside an ordered final interval.
The resulting system on that interval satisfies the original ordered-safety
axioms. This models conditioning on a node of an earlier tree while retaining
all later trees in the product. It does not construct an infinite branch.
-/

namespace BoringMilliken
namespace Prescription

variable {p m : Nat} {Child : Fin (p + m) → Type u}

/-- Embed a prescription on a final interval, leaving the preceding nodes
unassigned. -/
def liftSuffix (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) :
    Prescription Child :=
  Fin.addCases (fun _ => none) f

@[simp] theorem liftSuffix_left
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) (i : Fin p) :
    f.liftSuffix (Fin.castAdd m i) = none := by simp [liftSuffix]

@[simp] theorem liftSuffix_right
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) (i : Fin m) :
    f.liftSuffix (Fin.natAdd p i) = f i := by simp [liftSuffix]

/-- A mask on the final interval, extended by `false` before it. -/
def liftSuffixMask (keep : Fin m → Bool) : Fin (p + m) → Bool :=
  Fin.addCases (fun _ => false) keep

@[simp] theorem liftSuffix_restrict
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) (keep : Fin m → Bool) :
    (f.restrict keep).liftSuffix = f.liftSuffix.restrict (liftSuffixMask (p := p) keep) := by
  funext z
  refine Fin.addCases (fun i => ?_) (fun i => ?_) z
  · simp [restrict, liftSuffixMask]
  · simp [restrict, liftSuffixMask]

@[simp] theorem liftSuffix_before
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) (i : Fin m) :
    (f.before i).liftSuffix = f.liftSuffix.before (Fin.natAdd p i) := by
  funext z
  refine Fin.addCases (fun j => ?_) (fun j => ?_) z
  · simp [before, restrict]
  · have h : (Fin.natAdd p j < Fin.natAdd p i) ↔ j < i := by
      change p + j.val < p + i.val ↔ j.val < i.val
      omega
    simp [before, restrict, h]

@[simp] theorem liftSuffix_insert
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i)))
    (i : Fin m) (v : Child (Fin.natAdd p i)) :
    (f.insert i v).liftSuffix = f.liftSuffix.insert (Fin.natAdd p i) v := by
  funext z
  refine Fin.addCases (fun j => ?_) (fun j => ?_) z
  · have h : Fin.natAdd p i ≠ Fin.castAdd m j := by
      intro he
      have hv := congrArg Fin.val he
      have hj := j.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [Prescription.insert_ne _ _ _ _ h]
  · by_cases h : i = j
    · subst j; simp
    · have h' : Fin.natAdd p i ≠ Fin.natAdd p j := by
        intro he
        apply h
        apply Fin.ext
        have hv := congrArg Fin.val he
        simp only [Fin.val_natAdd] at hv
        omega
      simp [Prescription.insert_ne _ _ _ _ h, Prescription.insert_ne _ _ _ _ h']

@[simp] theorem liftSuffix_empty :
    (Prescription.empty : Prescription (fun i : Fin m => Child (Fin.natAdd p i))).liftSuffix =
      Prescription.empty := by
  funext z
  refine Fin.addCases (fun i => ?_) (fun i => ?_) z <;> simp [Prescription.empty]

@[simp] theorem overlay_empty (q : Prescription Child) :
    q.overlay Prescription.empty = q := by
  funext x
  cases h : q x <;> simp [Prescription.overlay, Prescription.empty, h]

end Prescription

namespace OrderedSafety

variable {p m : Nat} {Child : Fin (p + m) → Type u}

/-- A boring fixed prescription on the earlier nodes determines an ordered
boring system on all later nodes. The safe choice sees the fixed prefix and
the earlier part of the free prescription, without imposing independence. -/
def conditionedSuffix (B : OrderedSafety Child) (q : Prescription Child)
    (hq : B.boring q) (hdisjoint : ∀ i : Fin m, q (Fin.natAdd p i) = none) :
    OrderedSafety (fun i : Fin m => Child (Fin.natAdd p i)) where
  boring := fun f => B.boring (q.overlay f.liftSuffix)
  nonempty := by
    refine ⟨Prescription.empty, ?_⟩
    simpa using hq
  hereditary := by
    intro f hf keep
    rw [Prescription.liftSuffix_restrict]
    exact B.conditioned_restrict q f.liftSuffix hf _
  safe := fun i a => B.safe (Fin.natAdd p i) ((q.before (Fin.natAdd p i)).overlay a.liftSuffix)
  safety := by
    intro f hf i hi
    rw [Prescription.liftSuffix_insert, Prescription.liftSuffix_before]
    exact B.conditioned_insert q f.liftSuffix hf (Fin.natAdd p i) (hdisjoint i) (by simpa using hi)

/-- The conditioned system has exactly the desired induced boring maps. -/
@[simp] theorem conditionedSuffix_boring (B : OrderedSafety Child) (q : Prescription Child)
    (hq : B.boring q) (hdisjoint : ∀ i : Fin m, q (Fin.natAdd p i) = none)
    (f : Prescription (fun i : Fin m => Child (Fin.natAdd p i))) :
    (B.conditionedSuffix q hq hdisjoint).boring f ↔ B.boring (q.overlay f.liftSuffix) := Iff.rfl

end OrderedSafety
end BoringMilliken
