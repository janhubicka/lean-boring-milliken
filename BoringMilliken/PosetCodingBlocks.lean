import BoringMilliken.PosetWords
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-! # Blocks for dense poset coding nodes

Density here is density in the prefix order, not a probability.
Each block contains an extension of every ternary word at its first
level. This is the finite covering step of the coding-tree application;
the transport of extension schemes through the blocks is separate.
-/

namespace BoringMilliken.PosetWords

structure DenseCoding where
  coding : Nat → Word
  length_eq : ∀ i, (coding i).length = i
  dense : ∀ w : Word, ∃ i, w <+: coding i

namespace DenseCoding

variable (C : DenseCoding)

noncomputable def target (w : Word) : Nat := by
  classical
  exact Nat.find (C.dense w)

theorem target_prefix (w : Word) : w <+: C.coding (C.target w) := by
  classical
  exact Nat.find_spec (C.dense w)

theorem target_ge_length (w : Word) : w.length ≤ C.target w := by
  simpa only [C.length_eq] using (C.target_prefix w).length_le

/-- The next block boundary is strictly past every selected coding node
and strictly past the current boundary. -/
noncomputable def next (a : Nat) : Nat := by
  classical
  exact max (a+1) ((Finset.univ : Finset (Fin a → Letter)).sup
    (fun v => C.target (List.ofFn v)) + 1)

theorem next_gt (a : Nat) : a < C.next a := by
  unfold next
  exact lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _)

theorem target_lt_next (w : Word) {a : Nat} (h : w.length = a) :
    C.target w < C.next a := by
  classical
  subst a
  let v : Fin w.length → Letter := w.get
  have he : List.ofFn v = w := List.ofFn_get w
  have hs : C.target (List.ofFn v) ≤
      (Finset.univ : Finset (Fin w.length → Letter)).sup
        (fun v => C.target (List.ofFn v)) :=
    Finset.le_sup (f := fun v : Fin w.length → Letter => C.target (List.ofFn v)) (Finset.mem_univ v)
  rw [he] at hs
  unfold next
  exact lt_of_le_of_lt hs (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))

noncomputable def boundary : Nat → Nat
  | 0 => 0
  | i+1 => C.next (boundary i)

@[simp] theorem boundary_zero : C.boundary 0 = 0 := rfl

theorem boundary_step (i : Nat) : C.boundary i < C.boundary (i+1) :=
  C.next_gt _

theorem boundary_strictMono : StrictMono C.boundary :=
  strictMono_nat_of_lt_succ C.boundary_step

/-- The precise block selection at the start of the manuscript's coding
tree proof. The same target function is defined on all words, with no
scheme-dependent choices. -/
theorem block_cover (i : Nat) (w : Word) (hw : w.length = C.boundary i) :
    C.boundary i ≤ C.target w ∧ C.target w < C.boundary (i+1) ∧
      w <+: C.coding (C.target w) := by
  refine ⟨?_, C.target_lt_next w hw, C.target_prefix w⟩
  rw [← hw]
  exact C.target_ge_length w

end DenseCoding
end BoringMilliken.PosetWords
