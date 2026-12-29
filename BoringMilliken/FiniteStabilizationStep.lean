import BoringMilliken.FiniteStabilizationState
import BoringMilliken.ProductFailureSchedule

/-! # Constructing the actual finite stabilization step

Process all full boring tuples with a fixed free prefix together, using the
homogeneous colour vector. The resulting step works in the actual next-state
forest and has exact bijections of its protected tuple levels.
-/
namespace BoringMilliken
namespace StabilizationState
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 3000000

universe u

variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- The finite-vector instances of the lower-dimensional strong theorem
needed in this construction. The index types are finite types in Type 0. -/
def VectorStrong (d : Nat) (κ : Type u) : Prop :=
  ∀ (ι : Type) [Fintype ι], ProductStrongStatement d (ι → κ)

/-- Process the complete aligned family containing the specified tuple.
In particular its image becomes stable. All protected levels and every
previously stable requirement are transported as required. -/
theorem exists_protectedStep (n : Nat) (x : X.Tuple n)
    (hstrong : VectorStrong d κ) :
    ∃ P : X.ProtectedStep n, P.target.Stable n (P.transport n (Nat.le_refl n) x) := by
  let T := X.forest
  let O := X.ordered
  let B := X.boring
  let c := O.rootIndexEquiv X.first
  have ha : O.rootIndexEquiv.symm c = X.first := O.rootIndexEquiv.symm_apply_apply _
  have hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t := by
    rw [ha]
    exact X.first_min
  let orig := (O.boringProductRootEquiv B n).symm x
  have hx : O.boringProductRootEquiv B n orig = x :=
    (O.boringProductRootEquiv B n).apply_symm_apply x
  let base : (T.without c).ProductLevel n := fun j =>
    ⟨(orig.1 (c.succAbove j)).1, by simpa only [Forest.without, T, Nat.zero_add] using (orig.1 (c.succAbove j)).2⟩
  let ι := {p : O.BoringProductTuple B n // ∀ j, (p.1 (c.succAbove j)).1 = (base j).1}
  let : Fintype (O.BoringProductTuple B n) := O.boringProductFintype B n
  let : Fintype ι := Fintype.ofFinite ι
  let i₀ : ι := ⟨orig, fun _ => rfl⟩
  let bases : ι → O.BoringProductTuple B n := Subtype.val
  let colour : (m : Nat) → O.BoringProductTuple B m → κ :=
    fun m v => X.colour m (O.boringProductRootEquiv B m v)
  have hc : O.productColourToRoots B colour = X.colour := by
    funext m v
    change X.colour m (O.boringProductRootEquiv B m ((O.boringProductRootEquiv B m).symm v)) = _
    rw [Equiv.apply_symm_apply]
  obtain ⟨levels, hl, S, hs, hS, hbor, hprefix, hprior, hnew⟩ :=
    O.partialCone_aligned_vector_stabilizes B c n base bases (fun i => i.2) hfirst colour (hstrong ι)
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let R : X.Refinement := ⟨levs, hlevs, G, hG, hbor⟩
  let e : ∀ m, m ≤ n → X.Tuple m ≃ R.selectedEvolution.BoringRootTuple m :=
    fun m hm => if h : m < n then
      O.partialConeRefinementEarlierEquiv B c n base S levels hs hl hS m h
    else by
      have he : m = n := by omega
      subst m
      exact O.partialConeRefinementFrontierEquiv B c n base S levels hs hl hS
  have e_earlier (m : Nat) (hm : m < n) :
      e m hm.le = O.partialConeRefinementEarlierEquiv B c n base S levels hs hl hS m hm := by
    simp only [e, hm, dite_true]
  have e_frontier :
      e n (Nat.le_refl n) = O.partialConeRefinementFrontierEquiv B c n base S levels hs hl hS := by
    simp only [e, lt_irrefl, dite_false]
  let P : X.ProtectedStep n := {
    refinement := R
    levels_fixed := fun m hm => ProtectedInitialLevels.levels_before n levels hm
    transport := fun m hm => (e m hm).trans (R.selectedTupleEquiv m)
    ancestor := by
      intro m hm y a
      change T.Ancestor (O.enum m (y.1 a)) (O.enum (levs m)
        ((O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m
          ((R.selectedTupleEquiv m).symm (R.selectedTupleEquiv m (e m hm y)))).1 a))
      rw [(R.selectedTupleEquiv m).symm_apply_apply]
      by_cases h : m < n
      · rw [e_earlier m h]
        exact O.partialConeRefinementEarlierEquiv_ancestor B c n base S levels hs hl hS m h y a
      · have he : m = n := by omega
        subst m
        rw [e_frontier]
        exact O.partialConeRefinementFrontierEquiv_ancestor B c n base S levels hs hl hS y a
    preserves := by
      intro m hm y hy
      apply (R.target_stable_iff m (e m hm y)).2
      by_cases h : m < n
      · rw [e_earlier m h, O.partialConeRefinementEarlierEquiv_apply]
        have h := hprior.2 m h y (by simpa only [hc, ha, Stable, evolution, O, B] using hy)
        simpa only [hc, ha, Refinement.selectedColour, Refinement.roots, R] using h
      · have he : m = n := by omega
        subst m
        rw [e_frontier, O.partialConeRefinementFrontierEquiv_apply]
        let z := (O.boringProductRootEquiv B n).symm y
        have hz : O.boringProductRootEquiv B n z = y :=
          (O.boringProductRootEquiv B n).apply_symm_apply y
        have h := hprior.1 z (by rw [hz]; simpa only [hc, ha, Stable, evolution, O, B] using hy)
        rw [hz] at h
        simpa only [hc, ha, Refinement.selectedColour, Refinement.roots, R] using h }
  refine ⟨P, (R.target_stable_iff n (e n (Nat.le_refl n) x)).2 ?_⟩
  rw [e_frontier, O.partialConeRefinementFrontierEquiv_apply]
  have hn := hnew i₀
  change (O.strongEvolution B G levs hG hlevs).DefaultStableAt
    (O.strongEvolutionParentEdges B G levs hG hlevs)
    ((O.strongRootToAmbient G levs hG B hlevs).symm (O.rootIndexEquiv.symm c))
    (O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring
      (O.productColourToRoots B colour)) n
    (O.partialConeRefinementBoringTuple B c n base S levels hs hl hS (O.boringProductRootEquiv B n orig)) at hn
  rw [hx, ha, hc] at hn
  exact hn

end StabilizationState
end BoringMilliken
