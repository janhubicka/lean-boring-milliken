import BoringMilliken.EndpointPaths

namespace BoringMilliken.BinaryEndpointExample

open LevelEvolution

def binary : LevelEvolution where
  width := fun k => 2 ^ k
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := fun _ =>
    { boring := fun _ => True
      nonempty := ⟨Prescription.empty, trivial⟩
      hereditary := by intro f hf keep; trivial
      safe := fun _ _ => false
      safety := by intro f hf x hx; trivial }

def decoder : binary.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 2 ^ (k + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 2 ^ k
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [binary, h]
      omega
    · simp [binary, h]
      omega

example : (decoder.endpointPaths 3 (fun _ => some (5 : Fin 8))).node (0 : Fin 1) 3 = (5 : Fin 8) := by
  apply decoder.endpointPaths_spec 3 (fun _ => some (5 : Fin 8)) (0 : Fin 1) (5 : Fin 8) rfl
  apply Fin.ext
  have h := (decoder.root 3 (5 : Fin 8)).isLt
  change (decoder.root 3 (5 : Fin 8)).val = 0
  change (decoder.root 3 (5 : Fin 8)).val < 1 at h
  omega

end BoringMilliken.BinaryEndpointExample
