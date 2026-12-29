import BoringMilliken.PosetCodingPrefix

/-! # The unique selection of coding words

Define the lift by an explicit finite-prefix recursion; its choices are
independent of all current and future placeholders.
-/
namespace BoringMilliken.PosetWords
open BinaryNode OrderedForest

/-- A coding tree of infinite height, with exactly one word per level.
A finite coding tree can be extended by arbitrary words afterwards. -/
structure CodingTree where
  coding : Nat → Word
  length_eq : ∀ k, (coding k).length = k

namespace DenseCoding
variable (C : DenseCoding) (g : C.CompressedScheme)

noncomputable def defaultWords : C.BlockWords g where
  word k := List.replicate (C.boundary (g.levels k)) L
  length_eq _ := List.length_replicate

namespace BlockWords
variable {C g} (w : C.BlockWords g)

noncomputable def update (k : Nat) (u : Word) (hu : u.length = C.boundary (g.levels k)) :
    C.BlockWords g where
  word j := if j = k then u else w.word j
  length_eq j := by
    by_cases h : j = k
    · subst j
      exact (congrArg List.length (ite_eq_left (show k = k from rfl))).trans hu
    · simpa only [ite_eq_right h] using w.length_eq j

theorem update_self (k : Nat) (u : Word) (hu : u.length = C.boundary (g.levels k)) :
    (w.update k u hu).word k = u := ite_eq_left rfl

theorem update_other (k j : Nat) (u : Word) (hu : u.length = C.boundary (g.levels k))
    (h : j ≠ k) : (w.update k u hu).word j = w.word j := ite_eq_right h

/-- The selected word at step k before its final suffix. -/
noncomputable def nextWord (D : CodingTree) (k : Nat) : Word :=
  (w.preScheme k).image (D.coding k)

theorem nextWord_length (D : CodingTree) (k : Nat) :
    (w.nextWord D k).length = C.boundary (g.levels k) := by
  calc
    (w.nextWord D k).length = (w.preScheme k).levels (D.coding k).length :=
      (w.preScheme k).image_length _
    _ = C.retained (g.levels k) := by rw [D.length_eq]; exact w.preScheme_levels k
    _ = C.boundary (g.levels k) := congrFun C.retained_eq _

theorem nextWord_eq_of_prefix (D : CodingTree) (v : C.BlockWords g) (k : Nat)
    (h : ∀ j < k, w.word j = v.word j) :
    w.nextWord D k = v.nextWord D k :=
  w.preScheme_image_eq v k _ (D.length_eq k) h

/-- Coding preservation is equivalent to the local choice condition. -/
theorem coding_iff_nextWord (D : CodingTree) (k : Nat) :
    w.lift.image (D.coding k) = C.coding (w.split k) ↔ w.word k = w.nextWord D k := by
  rw [w.lift_image_suffix k _ (D.length_eq k), show C.coding (w.split k) =
      w.word k ++ C.suffix (w.word k) from C.target_eq_append _]
  constructor
  · intro h
    exact (List.append_cancel_right h).symm
  · intro h
    exact congrArg (fun u => u ++ C.suffix (w.word k)) h.symm

end BlockWords

variable (D : CodingTree)

/-- At stage k only the first k choices have been fixed. -/
noncomputable def stages : Nat → C.BlockWords g
  | 0 => C.defaultWords g
  | k+1 =>
    let w := stages k
    w.update k (w.nextWord D k) (w.nextWord_length D k)

theorem stages_step (k : Nat) :
    (C.stages g D (k+1)).word k = (C.stages g D k).nextWord D k :=
  BlockWords.update_self _ _ _ ((C.stages g D k).nextWord_length D k)

theorem stages_stable_step (j k : Nat) (h : j < k) :
    (C.stages g D (k+1)).word j = (C.stages g D k).word j :=
  BlockWords.update_other _ _ _ _ ((C.stages g D k).nextWord_length D k) (by omega)

theorem stages_stable (j k : Nat) (h : j+1 ≤ k) :
    (C.stages g D k).word j = (C.stages g D (j+1)).word j := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (C.stages_stable_step g D j k (by omega)).trans ih

/-- The unique infinite family of choices, read from finite stages. -/
noncomputable def selectedWords : C.BlockWords g where
  word k := (C.stages g D (k+1)).word k
  length_eq k := (C.stages g D (k+1)).length_eq k

theorem selectedWords_next (k : Nat) :
    (C.selectedWords g D).word k = (C.selectedWords g D).nextWord D k := by
  exact (C.stages_step g D k).trans
    ((C.stages g D k).nextWord_eq_of_prefix D (C.selectedWords g D) k
      (fun j hj => C.stages_stable g D j k (by omega)))

/-- The recursive lifting of a compressed scheme maps all coding nodes
to actual distinguished coding nodes, on their selected split levels. -/
noncomputable def codingLift : BinaryScheme := (C.selectedWords g D).lift

theorem codingLift_coding (k : Nat) :
    (C.codingLift g D).image (D.coding k) = C.coding ((C.codingLift g D).levels k) := by
  rw [codingLift, BlockWords.lift_levels]
  exact ((C.selectedWords g D).coding_iff_nextWord D k).2 (C.selectedWords_next g D k)

/-- There is exactly one family of block words that gives a coding lift. -/
theorem selectedWords_unique (w : C.BlockWords g)
    (hw : ∀ k, w.lift.image (D.coding k) = C.coding (w.split k)) :
    w = C.selectedWords g D := by
  have he (k : Nat) : w.word k = (C.selectedWords g D).word k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      exact ((w.coding_iff_nextWord D k).1 (hw k)).trans
        ((w.nextWord_eq_of_prefix D (C.selectedWords g D) k ih).trans
          (C.selectedWords_next g D k).symm)
  have aux (w v : C.BlockWords g) (h : w.word = v.word) : w = v := by
    cases w
    cases v
    cases h
    rfl
  exact aux _ _ (funext he)

end DenseCoding
end BoringMilliken.PosetWords
