import BoringMilliken.BoringHalpernLauchli
import BoringMilliken.DirectSchemeMilliken
import BoringMilliken.ConcreteEllentuck

/-! # Ramsey and Ellentuck theorems

Finite-colour boring Halpern–Läuchli and Milliken theorems, and both topological Ellentuck conclusions.
-/

namespace BoringMilliken.OrderedForest

universe u

/-- Boring Halpern–Läuchli for a given positive-dimensional ordered forest.
Use this form in applications rather than expressing the dimension as a successor. -/
theorem halpernLauchli {d : Nat} {T : Forest d} (O : OrderedForest T)
    (B : O.BoringSystem) (hd : 0 < d) {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    O.ProductStrongConclusion B colour := by
  cases d with
  | zero => omega
  | succ n => exact productStrong_positive n κ T O B colour

end BoringMilliken.OrderedForest
