import BoringMilliken.StrongProductComposition
import BoringMilliken.FiniteStabilization
import BoringMilliken.ProtectedInitialLevels

/-! # Realize a whole finite stabilization chain in its original forest

The geometric composition is unconditional. The actual tuple map and
the induced safety of the composite must still be compared, before
upgrading this geometric strong product to a boring one.
-/
namespace BoringMilliken
open Milliken.GeneralTree

namespace StabilizationState
universe u
variable {d n : Nat} {κ : Type u} {X Y : StabilizationState d κ}

namespace ProtectedChain

/-- Compose the actual coordinate strong trees throughout the finite chain. -/
noncomputable def ambientTrees : {A D : StabilizationState d κ} →
    ProtectedChain n A D → ∀ i, StrongSubtree (A.forest i)
  | _, _, .nil A, i => identityStrongSubtree (A.forest i)
  | _, _, .cons P C, i =>
    StrongComposition.compose (P.refinement.trees i) (ambientTrees C i)

/-- The selected levels of the composite are the previously defined
composed ambient level numbers. -/
theorem ambientTrees_levels (C : ProtectedChain n X Y) (i : Fin (d + 1)) :
    (C.ambientTrees i).levels = C.ambientLevels := by
  induction C with
  | nil => rfl
  | cons P C ih =>
    funext k
    change (P.refinement.trees i).levels ((C.ambientTrees i).levels k) =
      P.refinement.levels (C.ambientLevels k)
    rw [P.refinement.levels_eq i, ih]

/-- Every node of the last state is an actual original ambient node, via
the successive projections of compressed trees. -/
noncomputable def ambientNode : {A D : StabilizationState d κ} →
    ProtectedChain n A D → ∀ i, D.forest i → A.forest i
  | _, _, .nil _, _, x => x
  | _, _, .cons P C, i, x =>
    StrongComposition.value (P.refinement.trees i) (ambientNode C i x)

/-- The projection remembers ancestry exactly. -/
theorem ambientNode_le_iff (C : ProtectedChain n X Y) (i : Fin (d + 1))
    (x y : Y.forest i) :
    C.ambientNode i x ≤ C.ambientNode i y ↔ x ≤ y := by
  induction C with
  | nil => rfl
  | cons P C ih =>
    exact (StrongComposition.value_le_iff (P.refinement.trees i)
      (C.ambientNode i x) (C.ambientNode i y)).trans (ih x y)

/-- Distinct actual selected nodes remain distinct in the original forest. -/
theorem ambientNode_injective (C : ProtectedChain n X Y) (i : Fin (d + 1)) :
    Function.Injective (C.ambientNode i) := by
  intro x y h
  exact le_antisymm ((C.ambientNode_le_iff i x y).1 (le_of_eq h))
    ((C.ambientNode_le_iff i y x).1 (le_of_eq h.symm))

/-- The selected node's rank agrees with the composed level sequence. -/
theorem ambientNode_level (C : ProtectedChain n X Y) (i : Fin (d + 1))
    (x : Y.forest i) :
    (X.forest i).level (C.ambientNode i x) =
      C.ambientLevels ((Y.forest i).level x) := by
  induction C with
  | nil => rfl
  | @cons A D P C ih =>
    change (_ : Nat) = P.refinement.levels (C.ambientLevels ((D.forest i).level x))
    rw [← P.refinement.levels_eq i]
    exact (StrongComposition.value_level (P.refinement.trees i) (C.ambientNode i x)).trans
      (congrArg (P.refinement.trees i).levels (ih x))

/-- The last state's node range is the entire composite strong carrier. -/
theorem ambientNode_range (C : ProtectedChain n X Y) (i : Fin (d + 1)) :
    Set.range (C.ambientNode i) = (C.ambientTrees i).carrier := by
  induction C with
  | nil => exact Set.range_id
  | cons P C ih =>
    change Set.range (StrongComposition.value (P.refinement.trees i) ∘ C.ambientNode i) =
      StrongComposition.value (P.refinement.trees i) '' (C.ambientTrees i).carrier
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C.ambientNode i x, ih ▸ ⟨x, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Set.range (C.ambientNode i) := ih.symm ▸ hy
      obtain ⟨x, rfl⟩ := hy'
      exact ⟨x, rfl⟩

/-- The last state's entire level has precisely the corresponding source
level as its image, without omissions or repeated nodes. -/
theorem ambientNode_sourceLevel (C : ProtectedChain n X Y) (i : Fin (d + 1)) (m : Nat) :
    C.ambientNode i '' {x : Y.forest i | (Y.forest i).level x = m} =
      (C.ambientTrees i).sourceLevel m := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← C.ambientNode_range i]; exact ⟨x, rfl⟩
    · rw [C.ambientTrees_levels i, C.ambientNode_level i x, hx]
  · rintro ⟨hz, hl⟩
    rw [← C.ambientNode_range i] at hz
    obtain ⟨x, rfl⟩ := hz
    refine ⟨x, ?_, rfl⟩
    apply C.ambientLevels_strictMono.injective
    rw [← C.ambientNode_level i x, ← C.ambientTrees_levels i]
    exact hl

/-- On a protected level the composite contains the entire original
ambient level, not just the same number of levels or tuples. -/
theorem ambientTrees_protected (C : ProtectedChain n X Y) (i : Fin (d + 1)) :
    (C.ambientTrees i).initialPart n = (identityStrongSubtree (X.forest i)).initialPart n := by
  apply ProtectedInitialLevels.initialPart_eq_identity
  rw [C.ambientTrees_levels i]
  exact C.ambientLevels_fixed

end ProtectedChain
end StabilizationState
end BoringMilliken
