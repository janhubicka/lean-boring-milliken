import BoringMilliken.IntrinsicStrongDensity
import BoringMilliken.EmptyStrongDensity

/-! # Exact finite-carrier correspondence of intrinsic one-step readouts -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The finite one-step approximation is determined by the unchanged
prefix and the entire new source level. -/
theorem vectorApprox_succ_eq_of_sourceLevel (S R : StrongVectorSubtree T) (n : ℕ)
    (hpre : vectorApprox n S = vectorApprox n R)
    (hnew : ∀ i, (S.coordinate i).sourceLevel n = (R.coordinate i).sourceLevel n) :
    vectorApprox (n+1) S = vectorApprox (n+1) R := by
  apply FiniteVectorApprox.ext_carriers
  intro i
  change (S.coordinate i).initialPart (n+1) = (R.coordinate i).initialPart (n+1)
  have he : (S.coordinate i).initialPart n = (R.coordinate i).initialPart n :=
    congrArg (fun a : FiniteVectorApprox T n => a.carriers i) hpre
  rw [StrongSubtree.initialPart_succ,StrongSubtree.initialPart_succ,he,hnew i]

/-- Equality of the actual finite prefix and new-level cone tuple forces
equality of the entire one-step approximation. In particular no data
from any infinite continuation enters the readout. -/
theorem strongStep_approx_eq (p : ℕ) (Z : ∀ i, Set (T i))
    (S R : StrongVectorSubtree T) (n k : ℕ)
    (hp : vectorApprox (n+1) S = vectorApprox (n+1) R)
    (hs : S.levels (n+1) = p+1+k) (hr : R.levels (n+1) = p+1+k)
    (w : (goodForest ((O.rootSetConeModel B (p+1) (O.boundaryRootSet B p Z)).ordered.singletonEdges
      (O.rootSetConeModel B (p+1) (O.boundaryRootSet B p Z)).boringSystem)).ProductLevel k)
    (hS : ∀ z : Fin (O.width (p+1+k)),
      (O.enum (p+1+k) z).2.1 ∈ (S.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) ↔
        ∃ i, O.rootSetGoodValue B (p+1) (O.boundaryRootSet B p Z) k w i = O.enum (p+1+k) z)
    (hR : ∀ z : Fin (O.width (p+1+k)),
      (O.enum (p+1+k) z).2.1 ∈ (R.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) ↔
        ∃ i, O.rootSetGoodValue B (p+1) (O.boundaryRootSet B p Z) k w i = O.enum (p+1+k) z) :
    vectorApprox (n+2) S = vectorApprox (n+2) R := by
  apply vectorApprox_succ_eq_of_sourceLevel S R (n+1) hp
  intro i
  ext x
  constructor
  · intro hx
    let y : T.Level (p+1+k) := ⟨i,⟨x,hx.2.trans ((congrFun (S.synchronized i) (n+1)).trans hs)⟩⟩
    let z := (O.enum (p+1+k)).symm y
    have he : O.enum (p+1+k) z = y := (O.enum (p+1+k)).apply_symm_apply y
    have hb : (O.enum (p+1+k) z).2.1 ∈ (S.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) := by
      rw [he]
      exact hx
    have hh := (hR z).2 ((hS z).1 hb)
    rwa [he] at hh
  · intro hx
    let y : T.Level (p+1+k) := ⟨i,⟨x,hx.2.trans ((congrFun (R.synchronized i) (n+1)).trans hr)⟩⟩
    let z := (O.enum (p+1+k)).symm y
    have he : O.enum (p+1+k) z = y := (O.enum (p+1+k)).apply_symm_apply y
    have hb : (O.enum (p+1+k) z).2.1 ∈ (R.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) := by
      rw [he]
      exact hx
    have hh := (hS z).2 ((hR z).1 hb)
    rwa [he] at hh

end OrderedForest
end BoringMilliken
