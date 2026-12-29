import BoringMilliken.DensityConeTransport

/-! # A single rooted cone as an actual ambient tree

This wrapper exposes the ordinary ungraded node inclusion, its exact
range, height shift, and covering relations for the gluing construction.
-/

namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

/-- The full cone of a single ambient node. -/
noncomputable def rootedCone (U : AmbientTree) {j : ℕ} (x : NodeLevel U j) : AmbientTree :=
  (show Forest 1 from fun _ => U).coneForest j (fun _ => x) 0

/-- Inclusion of the re-rooted cone into the original tree. -/
noncomputable def rootedConeMap (U : AmbientTree) {j : ℕ} (x : NodeLevel U j) :
    rootedCone U x ↪ U :=
  ⟨CompressedSourceSelection.nodeValue
    ((show Forest 1 from fun _ => U).fullConeStrong j (fun _ => x) 0) sourceIdentity,
    CompressedSourceSelection.nodeValue_injective _ _⟩

theorem rootedConeMap_level (U : AmbientTree) {j : ℕ} (x : NodeLevel U j)
    (z : rootedCone U x) :
    U.level (rootedConeMap U x z) = j + (rootedCone U x).level z :=
  (coneNodeMap (show Forest 1 from fun _ => U) j (fun _ => x) 0 _ ⟨z,rfl⟩).property

theorem rootedConeMap_above (U : AmbientTree) {j : ℕ} (x : NodeLevel U j)
    (z : rootedCone U x) : x.val ≤ rootedConeMap U x z :=
  coneNodeMap_above (show Forest 1 from fun _ => U) j (fun _ => x) 0 _ ⟨z,rfl⟩

theorem rootedConeMap_le_iff (U : AmbientTree) {j : ℕ} (x : NodeLevel U j)
    (z w : rootedCone U x) : rootedConeMap U x z ≤ rootedConeMap U x w ↔ z ≤ w :=
  (CompressedSourceSelection.node_le_iff _ _ z w).symm

/-- The re-rooted cone contains every original descendant and no other nodes. -/
theorem rootedConeMap_range (U : AmbientTree) {j : ℕ} (x : NodeLevel U j) (z : U) :
    z ∈ Set.range (rootedConeMap U x) ↔ x.val ≤ z := by
  constructor
  · rintro ⟨v,rfl⟩
    exact rootedConeMap_above U x v
  · intro hz
    have hj := U.level_mono hz
    rw [x.property] at hj
    let k := U.level z - j
    let v : NodeLevel U (j+k) := ⟨z,by dsimp [k]; omega⟩
    let e := coneNodeEquiv (show Forest 1 from fun _ => U) j (fun _ => x) 0 k
    let u := e.symm ⟨v,hz⟩
    refine ⟨u.val,?_⟩
    have h := e.apply_symm_apply ⟨v,hz⟩
    exact congrArg (fun z : {z : NodeLevel U (j+k) // x.val ≤ z.val} => z.val.val) h

/-- Re-rooting above a node preserves the original immediate successors. -/
theorem rootedConeMap_covBy_iff (U : AmbientTree) {j : ℕ} (x : NodeLevel U j)
    (z w : rootedCone U x) : rootedConeMap U x z ⋖ rootedConeMap U x w ↔ z ⋖ w := by
  let C := rootedCone U x
  let g := rootedConeMap U x
  constructor
  · intro h
    have hle : z ≤ w := (rootedConeMap_le_iff U x z w).mp h.le
    have hne : z ≠ w := fun he => h.ne (congrArg g he)
    have hl := U.level_covBy h
    rw [rootedConeMap_level,rootedConeMap_level] at hl
    refine ⟨lt_of_le_of_ne hle hne,?_⟩
    intro v hvz hvw
    have h1 := C.level_lt hvz
    have h2 := C.level_lt hvw
    dsimp [C] at h1 h2
    omega
  · intro h
    have hl := C.level_covBy h
    have hle := (rootedConeMap_le_iff U x z w).mpr h.le
    refine ⟨lt_of_le_of_ne hle (fun he => h.ne (g.injective he)),?_⟩
    intro v hvz hvw
    have h1 := U.level_lt hvz
    have h2 := U.level_lt hvw
    rw [rootedConeMap_level] at h1 h2
    dsimp [C] at hl
    omega

end BoringMilliken.Density
