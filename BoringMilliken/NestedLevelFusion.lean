import BoringMilliken.DefaultSuccessors
import BoringMilliken.LongMaps
import Mathlib.Data.Set.Finite.Lattice

/-! # Nested finite-vector stabilization

Successively refine an infinite set of candidate levels so that every
finite-valued vector stays constant on all later selected levels. The vector
chosen at a stage may depend on the previously selected level.
-/

namespace BoringMilliken
namespace NestedLevelFusion

/-- Every finite-valued function is constant on an infinite subset of any
given infinite set. -/
theorem infinite_fiber_within {β : Type u} [Finite β] (A : Set Nat)
    (hA : A.Infinite) (f : Nat → β) :
    ∃ c, {n | n ∈ A ∧ f n = c}.Infinite := by
  classical
  let : Infinite A := hA.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun a : A => f a.1)
  have hi : {a : A | f a.1 = c}.Infinite := Set.infinite_coe_iff.mp hc
  have hci : Set.InjOn (fun a : A => a.1) {a : A | f a.1 = c} := by
    intro a ha b hb hab
    exact Subtype.ext hab
  refine ⟨c, (hi.image hci).mono ?_⟩
  rintro n ⟨a, ha, rfl⟩
  exact ⟨a.2, ha⟩

variable {β : Nat → Type u} [∀ n, Finite (β n)] (V : (n : Nat) → Nat → β n)

/-- Refine an infinite reservoir past the current level, then retain one
infinite fiber and choose its next level. -/
theorem exists_refinement (s : Nat) (A : Set Nat) (hA : A.Infinite) :
    ∃ (next : Nat) (B : Set Nat),
      s < next ∧ next ∈ A ∧ B.Infinite ∧ B ⊆ A ∧
      ∀ k ∈ B, next < k ∧ V s k = V s next := by
  classical
  let A' := A \ {n | n ≤ s}
  have hA' : A'.Infinite := hA.sdiff (Set.finite_le_nat s)
  obtain ⟨c, hc⟩ := infinite_fiber_within A' hA' (V s)
  obtain ⟨next, hnext⟩ := hc.nonempty
  let B := {n | n ∈ A' ∧ V s n = c} \ {n | n ≤ next}
  have hB : B.Infinite := hc.sdiff (Set.finite_le_nat next)
  refine ⟨next, B, ?_, hnext.1.1, hB, ?_, ?_⟩
  · exact Nat.lt_of_not_ge hnext.1.2
  · intro k hk
    exact hk.1.1.1
  · intro k hk
    exact ⟨Nat.lt_of_not_ge hk.2, hk.1.2.trans hnext.2.symm⟩

/-- A currently selected level and an infinite reservoir for later stages. -/
structure State where
  level : Nat
  future : Set Nat
  infinite_future : future.Infinite

noncomputable def nextState (S : State) : State := by
  classical
  let p := Classical.choose (exists_refinement V S.level S.future S.infinite_future)
  let B := Classical.choose (Classical.choose_spec (exists_refinement V S.level S.future S.infinite_future))
  exact ⟨p, B, (Classical.choose_spec (Classical.choose_spec
    (exists_refinement V S.level S.future S.infinite_future))).2.2.1⟩

theorem nextState_spec (S : State) :
    S.level < (nextState V S).level ∧ (nextState V S).level ∈ S.future ∧
      (nextState V S).future ⊆ S.future ∧
      ∀ k ∈ (nextState V S).future,
        (nextState V S).level < k ∧ V S.level k = V S.level (nextState V S).level := by
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_refinement V S.level S.future S.infinite_future))
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

noncomputable def sequence (S : State) : Nat → State
  | 0 => S
  | n + 1 => nextState V (sequence S n)

theorem sequence_future_subset (S : State) {n k : Nat} (hnk : n ≤ k) :
    (sequence V S k).future ⊆ (sequence V S n).future := by
  induction k, hnk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hnk ih =>
      exact Set.Subset.trans (nextState_spec V (sequence V S k)).2.2.1 ih

/-- Starting with any infinite reservoir, choose increasing levels so that
the vector chosen at each stage is unchanged at every later selected level. -/
theorem exists_nested_levels (s : Nat) (A : Set Nat) (hA : A.Infinite) :
    ∃ levels : Nat → Nat, levels 0 = s ∧ StrictMono levels ∧
      (∀ n, levels (n + 1) ∈ A) ∧
      ∀ n k, n < k → V (levels n) (levels (k + 1)) = V (levels n) (levels (n + 1)) := by
  let S : State := ⟨s, A, hA⟩
  let levels := fun n => (sequence V S n).level
  refine ⟨levels, rfl, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    exact (nextState_spec V (sequence V S n)).1
  · intro n
    have hn := (nextState_spec V (sequence V S n)).2.1
    exact sequence_future_subset V S (Nat.zero_le n) hn
  · intro n k hnk
    have hk : levels (k + 1) ∈ (sequence V S (n + 1)).future := by
      have hmem := (nextState_spec V (sequence V S k)).2.1
      exact sequence_future_subset V S (show n + 1 ≤ k by omega) hmem
    exact ((nextState_spec V (sequence V S n)).2.2.2 _ hk).2

end NestedLevelFusion

namespace LevelEvolution

variable (E : LevelEvolution)

/-- Following a default path in two segments is the same as following it
once for the combined length. -/
theorem defaultPath_add (x : Fin (E.width 0)) (h j : Nat) :
    E.defaultPath x (h + j) = (E.tail h).defaultPath (E.defaultPath x h) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change E.defaultPath x (h + j + 1) =
        (E.tail h).defaultPath (E.defaultPath x h) (j + 1)
      have hr := (E.tail h).defaultPath_step
        (show Fin ((E.tail h).width 0) from E.defaultPath x h) j
      change (E.tail h).defaultPath (E.defaultPath x h) (j + 1) =
        E.target (h + j) ((E.tail h).defaultPath (E.defaultPath x h) j)
          ((E.safety (h + j)).defaultChild ((E.tail h).defaultPath (E.defaultPath x h) j)) at hr
      rw [E.defaultPath_step, ih, ← hr]

/-- The vector of colours of all default-path endpoints at a fixed offset. -/
noncomputable def defaultLevelVector {κ : Type u} (colour : ∀ n, Fin (E.width n) → κ)
    (s h : Nat) : Fin (E.width s) → κ :=
  fun a => colour (s + h) ((E.tail s).defaultPath a h)

/-- Equality of two default-path vectors makes each selected endpoint keep
its colour while following defaults from the earlier to the later level. -/
theorem defaultVector_preserves_color {κ : Type u} (colour : ∀ n, Fin (E.width n) → κ)
    (s h j : Nat)
    (heq : E.defaultLevelVector colour s h = E.defaultLevelVector colour s (h + j))
    (a : Fin (E.width s)) :
    colour (s + h) ((E.tail s).defaultPath a h) =
      colour (s + (h + j)) (((E.tail s).tail h).defaultPath
        ((E.tail s).defaultPath a h) j) := by
  have hc := congrFun heq a
  change colour (s + h) ((E.tail s).defaultPath a h) =
    colour (s + (h + j)) ((E.tail s).defaultPath a (h + j)) at hc
  rw [(E.tail s).defaultPath_add a h j] at hc
  exact hc

/-- Choose retained levels so that the original roots have one constant
default-path colour vector, and, for every selected level, the vector of
default paths from the whole following ambient level is constant at all
later retained levels. This is the numerical fusion behind the default
strong-subtree construction; it does not yet construct that subtree. -/
theorem exists_default_vector_levels {κ : Type u} [Fintype κ]
    (colour : ∀ n, Fin (E.width n) → κ) :
    ∃ (levels : Nat → Nat) (rootVector : Fin (E.width 0) → κ),
      StrictMono levels ∧
      (∀ n, E.defaultLevelVector colour 0 (levels n) = rootVector) ∧
      ∀ n k, n ≤ k →
        E.defaultLevelVector colour (levels n + 1) (levels (k + 1) - (levels n + 1)) =
          E.defaultLevelVector colour (levels n + 1) (levels (n + 1) - (levels n + 1)) := by
  classical
  let R := E.defaultLevelVector colour 0
  obtain ⟨v, hv⟩ := NestedLevelFusion.infinite_fiber_within Set.univ Set.infinite_univ R
  let A : Set Nat := {n | R n = v}
  have hA : A.Infinite := by simpa only [Set.mem_univ, true_and] using hv
  obtain ⟨s, hs⟩ := hA.nonempty
  let β := fun n => Fin (E.width (n + 1)) → κ
  let V : (n : Nat) → Nat → β n := fun n t =>
    E.defaultLevelVector colour (n + 1) (t - (n + 1))
  obtain ⟨levels, hzero, hstrict, hmem, hvec⟩ :=
    NestedLevelFusion.exists_nested_levels V s A hA
  refine ⟨levels, v, hstrict, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simpa [R, hzero, A] using hs
    | succ n => exact hmem n
  · intro n k hnk
    by_cases h : n = k
    · subst k; rfl
    · exact hvec n k (by omega)

end LevelEvolution
end BoringMilliken
