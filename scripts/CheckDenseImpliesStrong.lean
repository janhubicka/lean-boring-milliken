import BoringMilliken.DenseImpliesStrong

namespace BoringMilliken.DenseStrongExample

/-- A three-colouring of any one-coordinate forest has a monochromatic
boring strong product, without an extra witness hypothesis. -/
example (T : Forest 1) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → Fin 3) :
    O.ProductStrongConclusion B colour :=
  productStrong_one T O B colour

end BoringMilliken.DenseStrongExample
