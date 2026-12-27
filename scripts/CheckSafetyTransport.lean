import BoringMilliken.SafetyTransport
import BoringMilliken.Examples

/-! Relabel a coupled two-node system by swapping the Boolean children.
The prohibition on two right choices becomes a prohibition on two false
labels; the safe label also changes. No independence is assumed. -/

namespace BoringMilliken.SafetyTransportExample

def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

def flipped : OrderedSafety (fun _ : Fin 2 => Bool) :=
  (Examples.oneRight 2).transport (fun _ => flip)

theorem two_false_forbidden (f : Prescription (fun _ : Fin 2 => Bool))
    (hf : flipped.boring f) (h0 : f 0 = some false) (h1 : f 1 = some false) : False := by
  change (Examples.oneRight 2).boring (Prescription.mapChildren (fun _ => flip.symm) f) at hf
  apply Examples.no_two_rights _ hf (x := 0) (y := 1) (by decide)
  · simp [Prescription.mapChildren, flip, h0]
  · simp [Prescription.mapChildren, flip, h1]

example (x : Fin 2) (f : Prescription (fun _ : Fin 2 => Bool)) : flipped.safe x f = true := rfl

end BoringMilliken.SafetyTransportExample
