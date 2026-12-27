import RamseySpace.Fusion
import Mathlib.Data.Finset.Basic

/-! # Fusing finite hereditary requirements

If each of finitely many requirements can be met while protecting the same
finite approximation, meet them successively and take a protected fusion
limit. Decisions are required to persist under refinement. This uses only
the existing approximation-system and fusion-completeness interfaces, not
the Ramsey-space pigeonhole axiom or a Halpern--Läuchli theorem.

Applications must still establish the local refinement step and identify the
requirements appearing at each stage with those needed in the final object.
-/

namespace BoringMilliken

universe u v w

variable {S : RamseySpace.ApproximationSystem.{u, v}} {ι : Type w}

/-- A finite collection of refinable, hereditary requirements at each
protected stage. -/
structure RequirementPlan (S : RamseySpace.ApproximationSystem.{u, v}) (ι : Type w) where
  holds : ι → S.Point → Prop
  requirements : Nat → S.Point → Finset ι
  hereditary : ∀ i {A B}, S.le A B → holds i B → holds i A
  refine_one : ∀ d Y i, i ∈ requirements d Y → ∀ Z,
    Z ∈ S.levelNeighborhood d Y →
      ∃ W, W ∈ S.levelNeighborhood d Z ∧ holds i W

namespace RequirementPlan

variable (P : RequirementPlan S ι)

/-- Meet a finite collection while preserving the same approximation. -/
theorem finiteStage (d : Nat) (Y : S.Point) (t : Finset ι)
    (hlocal : ∀ i, i ∈ t → ∀ Z, Z ∈ S.levelNeighborhood d Y →
      ∃ W, W ∈ S.levelNeighborhood d Z ∧ P.holds i W) :
    ∃ W, W ∈ S.levelNeighborhood d Y ∧ ∀ i, i ∈ t → P.holds i W := by
  classical
  have aux : ∀ t : Finset ι,
      (∀ i, i ∈ t → ∀ Z, Z ∈ S.levelNeighborhood d Y →
        ∃ W, W ∈ S.levelNeighborhood d Z ∧ P.holds i W) →
      ∃ W, W ∈ S.levelNeighborhood d Y ∧ ∀ i, i ∈ t → P.holds i W := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨Y, S.self_mem_levelNeighborhood d Y, by simp⟩
    | @insert i t hi ih =>
        intro h
        obtain ⟨Z, hZY, hZ⟩ := ih (by
          intro j hj Z hZY
          exact h j (Finset.mem_insert_of_mem hj) Z hZY)
        obtain ⟨W, hWZ, hW⟩ := h i (by simp) Z hZY
        refine ⟨W, S.levelNeighborhood_mono hZY hWZ, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hW
        · exact P.hereditary j hWZ.1 (hZ j hj)
  exact aux t hlocal

theorem exists_step (d : Nat) (Y : S.Point) :
    ∃ W, W ∈ S.levelNeighborhood d Y ∧
      ∀ i, i ∈ P.requirements d Y → P.holds i W :=
  P.finiteStage d Y (P.requirements d Y) (P.refine_one d Y)

noncomputable def step (d : Nat) (Y : S.Point) : S.Point :=
  Classical.choose (P.exists_step d Y)

theorem step_mem (d : Nat) (Y : S.Point) : P.step d Y ∈ S.levelNeighborhood d Y :=
  (Classical.choose_spec (P.exists_step d Y)).1

theorem step_holds (d : Nat) (Y : S.Point) (i : ι) (hi : i ∈ P.requirements d Y) :
    P.holds i (P.step d Y) := (Classical.choose_spec (P.exists_step d Y)).2 i hi

noncomputable def sequence (P : RequirementPlan S ι) (d : Nat) (Y : S.Point) : Nat → S.Point
  | 0 => Y
  | k + 1 => P.step (d + k) (P.sequence d Y k)

theorem sequence_isFusion (d : Nat) (Y : S.Point) : S.IsFusionFrom d (P.sequence d Y) := by
  intro k
  simpa [sequence] using P.step_mem (d + k) (P.sequence d Y k)

/-- The fusion limit satisfies all requirements scheduled at all stages. -/
theorem fuse (C : RamseySpace.FusionComplete S) (d : Nat) (Y : S.Point) :
    ∃ X, X ∈ S.levelNeighborhood d Y ∧
      ∀ k i, i ∈ P.requirements (d + k) (P.sequence d Y k) → P.holds i X := by
  obtain ⟨X, hX⟩ := C.exists_limit (P.sequence_isFusion d Y)
  refine ⟨X, ?_, ?_⟩
  · simpa [sequence] using hX 0
  · intro k i hi
    apply P.hereditary i (hX (k + 1)).1
    simpa [sequence] using P.step_holds (d + k) (P.sequence d Y k) i hi

end RequirementPlan
end BoringMilliken
