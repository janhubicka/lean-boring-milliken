import BoringMilliken.OrderedSafety
import Mathlib.Data.Fin.Basic

/-! # Monotone binary choices on a linearly enumerated partial order

If the enumeration extends the strict partial order, prescriptions of
monotone bits satisfy ordered safety. This construction is independent of
the particular trees and is also useful for other level structures.
-/

namespace BoringMilliken

namespace MonotoneBits

variable {n : Nat} (R : Fin n → Fin n → Prop)

/-- Prescriptions preserving all the prescribed comparisons in the level. -/
def Boring (f : Prescription (fun _ : Fin n => Fin 2)) : Prop :=
  ∀ x y a b, R x y → f x = some a → f y = some b → a ≤ b

/-- Select 1 exactly when it is forced by an earlier comparable point. -/
noncomputable def safe (x : Fin n) (f : Prescription (fun _ : Fin n => Fin 2)) :
    Fin 2 := by
  classical
  exact if ∃ y, R y x ∧ f y = some 1 then 1 else 0

/-- The order on the enumeration need only extend the strict relation.
The newly inserted bit respects *all* assigned points, not just those
before it. -/
theorem insert_safe (transitive : ∀ {x y z}, R x y → R y z → R x z)
    (earlier : ∀ {x y}, R x y → x ≠ y → x < y)
    (f : Prescription (fun _ : Fin n => Fin 2)) (hf : Boring R f)
    (x : Fin n) (hx : f x = none) :
    Boring R (f.insert x (safe R x (f.before x))) := by
  classical
  intro y z a b hyz ha hb
  by_cases hxy : x = y
  · subst y
    have ha' : safe R x (f.before x) = a := by
      simpa only [Prescription.insert_self, Option.some.injEq] using ha
    by_cases hxz : x = z
    · subst z
      have hb' : safe R x (f.before x) = b := by
        simpa only [Prescription.insert_self, Option.some.injEq] using hb
      rw [← ha', ← hb']
      exact Fin.le_refl _
    · rw [Prescription.insert_ne _ _ _ _ hxz] at hb
      rw [← ha']
      unfold safe
      split
      · rename_i h
        obtain ⟨v, hv, hfv⟩ := h
        have hfv' : f v = some 1 := by
          by_cases h : v < x
          · simpa [Prescription.before, Prescription.restrict, h] using hfv
          · simp [Prescription.before, Prescription.restrict, h] at hfv
        exact hf v z 1 b (transitive hv hyz) hfv' hb
      · exact Fin.zero_le _
  · rw [Prescription.insert_ne _ _ _ _ hxy] at ha
    by_cases hxz : x = z
    · subst z
      have hb' : safe R x (f.before x) = b := by
        simpa only [Prescription.insert_self, Option.some.injEq] using hb
      rw [← hb']
      unfold safe
      split
      · change a.val ≤ 1
        exact Nat.le_of_lt_succ a.isLt
      · rename_i h
        have hya : y < x := earlier hyz (Ne.symm hxy)
        have ha0 : a = 0 := by
          by_contra hn
          have ha1 : a = 1 := by
            apply Fin.ext
            have := a.isLt
            have hne : a.val ≠ 0 := fun h0 => hn (Fin.ext h0)
            omega
          apply h
          refine ⟨y, hyz, ?_⟩
          simpa [Prescription.before, Prescription.restrict, hya, ha1] using ha
        simp [ha0]
    · rw [Prescription.insert_ne _ _ _ _ hxz] at hb
      exact hf y z a b hyz ha hb

/-- A reusable ordered-safe system on a finite enumerated partial order. -/
noncomputable def system
    (transitive : ∀ {x y z}, R x y → R y z → R x z)
    (earlier : ∀ {x y}, R x y → x ≠ y → x < y) :
    OrderedSafety (fun _ : Fin n => Fin 2) where
  boring := Boring R
  nonempty := ⟨Prescription.empty, by
    intro x y a b h ha
    simp [Prescription.empty] at ha⟩
  hereditary := by
    intro f hf keep x y a b h ha hb
    apply hf x y a b h
    · by_cases hk : keep x = true
      · simpa [Prescription.restrict, hk] using ha
      · simp [Prescription.restrict, hk] at ha
    · by_cases hk : keep y = true
      · simpa [Prescription.restrict, hk] using hb
      · simp [Prescription.restrict, hk] at hb
  safe := safe R
  safety := fun f hf x hx => insert_safe R transitive earlier f hf x hx

theorem full_boring_iff (b : Fin n → Fin 2) :
    Boring R (fun x => some (b x)) ↔ ∀ x y, R x y → b x ≤ b y := by
  constructor
  · intro h x y hr
    exact h x y _ _ hr rfl rfl
  · intro h x y a b hr ha hb
    simp only [Option.some.injEq] at ha hb
    subst a; subst b
    exact h x y hr

end MonotoneBits

end BoringMilliken
