import BoringMilliken.OrderedForests
import BoringMilliken.RamseyTheorems
import BoringMilliken.DensityTheorems
import BoringMilliken.PosetTheorems

open BoringMilliken RamseySpace

universe u

example (n : Nat) (κ : Type u) [Fintype κ] :
    ProductStrongStatement (n+1) κ :=
  productStrong_positive n κ

example {d : Nat} {T : Forest d} (O : OrderedForest T)
    (B : O.BoringSystem) (hd : 0 < d) :
    IsTopologicalRamseySpaceTextbook (S := O.schemeApproximationSystem B) :=
  O.schemeEllentuck B hd

example {d : Nat} {T : Forest d} (O : OrderedForest T)
    (B : O.BoringSystem) (hd : 0 < d) :
    IsEllentuckCharacterization (S := O.strongApproximationSystem B hd) :=
  O.strongEllentuck_characterization B hd

example (k d b : Nat) (ε : ℝ) (hb : 0 < b) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Density.FiniteDensityHL k d b ε :=
  Density.finite_densityHL k d b ε hb hε hε'

#check BoringMilliken.Forest.orderedWithRootOrder
#check BoringMilliken.OrderedForest.halpernLauchli
#check BoringMilliken.OrderedForest.strongMilliken
#check BoringMilliken.OrderedForest.strongApproximationDensity_infinite
#check BoringMilliken.Density.finite_densityHL_explicit
#check BoringMilliken.PosetWords.bigRamsey_universal

-- The scheme API takes a set of actual one-step approximations, not a
-- separate tuple event family nor a proof that its readout lies in the set.
#check OrderedForest.SchemeDensityContext.readoutEquiv
#check OrderedForest.SchemeDensityContext.eventDensity
#check OrderedForest.SchemeDensityContext.finite
#check OrderedForest.SchemeDensityContext.finite_infinite_levels
#check OrderedForest.SchemeDensityContext.infinite
#check OrderedForest.StrongStepBranchingBound
#check OrderedForest.StrongRootBranchingBound
