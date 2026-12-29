import BoringMilliken.FrozenDefaultPaths
import BoringMilliken.SelectedForestInduction

/-! # The single actual boring fusion has stable default colours -/
namespace BoringMilliken
open LevelEvolution

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- The fusion and each sufficiently late stage have precisely the
same original prefix up to the stage's processed frontier. -/
theorem actualFusion_prefixAgreement (hstrong : VectorStrong d κ) (n : Nat) :
    (X.actualFusionRefinement hstrong).PrefixAgreement (X.actualSchedule hstrong n).refinement n where
  levels := fun m hm => (X.actualSchedule_level_frozen hstrong m n hm).symm
  sourceLevel := fun m hm i => X.actualFusionTrees_sourceLevel_prefix hstrong i m n hm

/-- Every boring tuple of the single actual fusion is stable. For any
of its extensions, compare the whole finite prefix through the extension
level with the stage that has already processed that level. -/
theorem actualFusion_stable (hstrong : VectorStrong d κ) (m : Nat)
    (x : (X.actualFusionRefinement hstrong).target.Tuple m) :
    (X.actualFusionRefinement hstrong).target.Stable m x := by
  let R := X.actualFusionRefinement hstrong
  intro h y hy hd
  let N := m+h
  let Q := X.actualSchedule hstrong N
  let P := X.actualFusion_prefixAgreement hstrong N
  have hm : m ≤ N := Nat.le_add_right m h
  have hs := Q.stable m hm (P.tupleEquiv m hm x)
  have hc := hs h (P.tupleEquiv N (Nat.le_refl N) y)
    ((P.extends_iff m h (Nat.le_refl N) x y).1 hy)
    ((P.firstDefault_iff m h (Nat.le_refl N) x y).1 hd)
  exact (P.tupleEquiv_colour N (Nat.le_refl N) y).trans
    (hc.trans (P.tupleEquiv_colour m hm x).symm)

/-- The unrelabeled selected evolution of the same actual fusion has
default-stable colours in the manuscript's full-map formulation. -/
theorem actualFusion_selectedDefaultStable (hstrong : VectorStrong d κ) :
    (X.actualFusionRefinement hstrong).selectedEvolution.DefaultStableColour
      (X.actualFusionRefinement hstrong).target.first (X.actualFusionRefinement hstrong).selectedColour := by
  let R := X.actualFusionRefinement hstrong
  apply (R.selectedEvolution.defaultStableColour_iff_tuples
    (X.ordered.strongEvolutionParentEdges X.boring R.trees R.levels R.levels_eq R.strictMono)
    R.target.first R.selectedColour).2
  intro m h x
  have hs := X.actualFusion_stable hstrong m (R.selectedTupleEquiv m x)
  exact (R.target_stable_iff m x).1 hs h

end StabilizationState

/-- The outstanding default-stabilization assertion is now a theorem
from the lower-dimensional strong-product theorem for finite vectors. -/
theorem productDefaultStabilization_of_vectorStrong {d : Nat} {κ : Type u} [Fintype κ]
    (hstrong : StabilizationState.VectorStrong d κ) :
    ProductDefaultStabilizationStatement d κ := by
  intro T O B colour
  have hpos : 0 < O.width 0 := by
    let a : Fin (O.width 0) := O.rootIndexEquiv.symm (0 : Fin (d+1))
    exact Nat.zero_lt_of_lt a.isLt
  let a : Fin (O.width 0) := ⟨0, hpos⟩
  let X : StabilizationState d κ := {
    forest := T
    ordered := O
    boring := B
    first := a
    first_min := by
      intro b hb
      change 0 < b.val
      apply Nat.pos_of_ne_zero
      intro he
      apply hb
      exact Fin.ext he
    colour := O.productColourToRoots B colour
  }
  let R := X.actualFusionRefinement hstrong
  exact ⟨R.levels, R.strictMono, R.trees, R.levels_eq, R.isBoring, R.target.first,
    R.target.first_min, X.actualFusion_selectedDefaultStable hstrong⟩

end BoringMilliken
