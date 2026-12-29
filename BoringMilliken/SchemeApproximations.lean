import BoringMilliken.SchemeRangeOrder
import RamseySpace.Finitization

/-! # The approximation system for full schemes

Use the actual finite prefixes with the range-ancestor order. The
approximation axioms are independent of whether the alternate order
has yet been identified with the omitted-map composition. -/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

def schemeApproximationSystem : RamseySpace.ApproximationSystem where
  Point := O.FullScheme B
  Approx := O.FiniteScheme B
  le := FullScheme.RangeSubscheme
  le_refl := FullScheme.rangeSubscheme_refl
  le_trans := FullScheme.rangeSubscheme_trans
  approx n f := f.approx n
  approx_surjective := FullScheme.prefix_surjective
  empty := FiniteScheme.empty
  approx_zero := FullScheme.prefix_zero
  separated := FullScheme.prefix_separated
  coherent he m hm := FullScheme.prefix_coherent he m hm.le

/-- The diagonal reconstruction proves the sequential closedness criterion
for the actual scheme approximations. -/
theorem schemePrefixes_closed (a : ∀ n, (O.schemeApproximationSystem B).Approx n)
    (h : ∀ n, (O.schemeApproximationSystem B).IsInitial (a n) (a (n+1))) :
    ∃ f : (O.schemeApproximationSystem B).Point, ∀ n,
      (O.schemeApproximationSystem B).approx n f = a n := by
  change ∃ f : O.FullScheme B, ∀ n, f.approx n = a n
  apply FullScheme.exists_scheme_of_compatible_prefixes
  intro n
  obtain ⟨_,f,hfn,hfs⟩ := h n
  change f.approx n = a n at hfn
  change f.approx (n+1) = a (n+1) at hfs
  rw [← hfs, ← hfn]
  rfl

end OrderedForest
end BoringMilliken
