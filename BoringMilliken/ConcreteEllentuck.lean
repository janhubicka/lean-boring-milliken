import BoringMilliken.SchemeMilliken
import RamseySpace.AbstractEllentuck
import RamseySpace.ApproximationProjection

/-! # The two concrete Ellentuck theorems

Apply the existing abstract theorem to the checked scheme axioms and
metric closedness, and the existing neighborhood projection theorem to
the already established exact image and covering properties.
-/
namespace BoringMilliken
namespace OrderedForest
open RamseySpace
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The concrete scheme space is a topological Ramsey space in
Todorčević's literal basic-neighbourhood formulation. -/
theorem schemeEllentuck (hd : 0<d) :
    IsTopologicalRamseySpaceTextbook (S := O.schemeApproximationSystem B) :=
  (isTopologicalRamseySpace_iff_textbook (O.schemeAbstractRamseySpace B hd)).mp
    (abstractEllentuck (O.schemeAbstractRamseySpace B hd) (O.schemeIsMetricallyClosed B))

/-- The actual projection satisfies the reusable upstream topological
Ramsey-space projection interface. -/
noncomputable def strongNeighborhoodProjection (hd : 0<d) :
    NeighborhoodProjection (O.schemeApproximationSystem B) (O.strongApproximationSystem B hd) where
  point := O.strongProjectionPoint B hd
  approx _ := O.strongProjectionApprox B hd
  commutes := O.strongProjection_commutes B hd
  image_eq := O.strongProjection_image_eq B hd
  cover := O.strongProjection_cover B hd

/-- Boring synchronized infinite strong products form a topological
Ramsey space, via the exact full-scheme projection. -/
theorem strongEllentuck (hd : 0<d) :
    IsTopologicalRamseySpaceTextbook (S := O.strongApproximationSystem B hd) :=
  (O.strongNeighborhoodProjection B hd).topologicalRamseySpace (O.schemeEllentuck B hd)

/-- The full Ellentuck characterization for schemes, including the
converses for arbitrary subsets. -/
theorem schemeEllentuck_characterization (hd : 0<d) :
    IsEllentuckCharacterization (S := O.schemeApproximationSystem B) :=
  isEllentuckCharacterization_of_textbook (O.schemeEllentuck B hd)

/-- The full Ellentuck characterization for boring strong products. -/
theorem strongEllentuck_characterization (hd : 0<d) :
    IsEllentuckCharacterization (S := O.strongApproximationSystem B hd) :=
  isEllentuckCharacterization_of_textbook (O.strongEllentuck B hd)

end OrderedForest
end BoringMilliken
