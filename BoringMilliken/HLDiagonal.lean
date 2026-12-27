import BoringMilliken.LeftStabilization
import Mathlib.Data.Finset.Max

/-! # Finite-level diagonalization for SD to DS

Every finite level may carry different objects and different failure bounds.
Choose retained levels so that the next one exceeds all failure bounds seen
so far. Separately, a finite family of colours with downward-closed witness
levels has a single colour witnessing every level if there are witnesses
cofinally often. These are the combinatorial bookkeeping steps of SD to DS;
the actual transport of homogeneous maps through a thinned forest remains
to be connected.
-/

namespace BoringMilliken
namespace HLDiagonal

universe u v

variable (Node : Nat → Type u) [∀ n, Fintype (Node n)]
  (bound : ∀ n, Node n → Nat)

/-- The largest failure bound among all objects up to a finite level. -/
noncomputable def boundUpTo (m : Nat) : Nat := by
  classical
  exact (Finset.range (m + 1)).sup (fun n => (Finset.univ : Finset (Node n)).sup (bound n))

theorem bound_le_upTo {m n : Nat} (hn : n ≤ m) (x : Node n) :
    bound n x ≤ boundUpTo Node bound m := by
  classical
  have h1 : bound n x ≤ (Finset.univ : Finset (Node n)).sup (bound n) :=
    Finset.le_sup (Finset.mem_univ x)
  have h2 : (Finset.univ : Finset (Node n)).sup (bound n) ≤ boundUpTo Node bound m := by
    unfold boundUpTo
    exact Finset.le_sup (f := fun j => (Finset.univ : Finset (Node j)).sup (bound j))
      (Finset.mem_range.mpr (by omega))
  exact h1.trans h2

/-- An increasing schedule that outruns all earlier failure bounds. -/
noncomputable def schedule : Nat → Nat
  | 0 => 0
  | k + 1 => max (schedule k + 1) (boundUpTo Node bound (schedule k))

theorem schedule_strict : StrictMono (schedule Node bound) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change schedule Node bound k < max (schedule Node bound k + 1) (boundUpTo Node bound (schedule Node bound k))
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

/-- At the next retained level, every previously encountered bound is met. -/
theorem schedule_dominates (k n : Nat) (hn : n ≤ schedule Node bound k) (x : Node n) :
    bound n x ≤ schedule Node bound (k + 1) := by
  exact (bound_le_upTo Node bound hn x).trans (Nat.le_max_right _ _)

/-- Finitely many colours and downward inheritance turn cofinal witnesses
into witnesses of one fixed colour at every level. -/
theorem cofinal_one_colour {κ : Type v} [Fintype κ] (H : Nat → κ → Prop)
    (hdown : ∀ n m c, n ≤ m → H m c → H n c)
    (hcof : ∀ n, ∃ m, n ≤ m ∧ ∃ c, H m c) : ∃ c, ∀ n, H n c := by
  classical
  by_contra hn
  have hbad : ∀ c, ∃ n, ¬ H n c := by
    intro c
    by_contra hc
    apply hn
    refine ⟨c, ?_⟩
    intro n
    by_contra h
    exact hc ⟨n, h⟩
  choose b hb using hbad
  let m := (Finset.univ : Finset κ).sup b
  obtain ⟨N, hN, c, hc⟩ := hcof m
  have hbc : b c ≤ m := Finset.le_sup (Finset.mem_univ c)
  exact hb c (hdown (b c) N c (hbc.trans hN) hc)

end HLDiagonal
end BoringMilliken
