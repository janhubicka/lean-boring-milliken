import RamseySpace.NeighborhoodProjection

/-! # Re-export of the general projection principle

The application-independent proof now belongs to
`RamseySpace.NeighborhoodProjection`. These exports retain the original
`BoringMilliken` names while using the shared implementation.
The projection of actual boring schemes remains to be constructed.
-/

namespace BoringMilliken
export RamseySpace (RamseyConclusions projection_transfer)
end BoringMilliken
