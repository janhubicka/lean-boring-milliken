import BoringMilliken.PartialConeStableVector
import BoringMilliken.DenseImpliesStrong

/-! Integration: instantiate the stable vector refinement in an arbitrary
two-component forest using the proved one-dimensional strong theorem and
two aligned product prefixes. -/
namespace BoringMilliken.StableVectorRefinementCheck
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1500000

example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (c : Fin 2) (n : Nat) (base : (T.without c).ProductLevel n)
    (bases : Fin 2 → O.BoringProductTuple B n)
    (hbase : ∀ i j, ((bases i).1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → Bool) :
    ∃ (levels : Nat → Nat) (hl : StrictMono levels)
      (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hl) (value : Fin 2 → Bool),
      let E := O.toLevelEvolution B
      let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
      let M := O.partialConeModel B c n base
      let G := O.boringConeRefinement B n F M S levels hs hl hS
      let hg := O.boringConeRefinement_levels B n F M S levels hs hl hS
      (∀ (v : M.ordered.BoringProductTuple M.boringSystem (levels 0)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        let branch := (O.boringProductRootEquiv B n (bases 0)).1 (O.rootIndexEquiv.symm c)
        let z := RootTuple.rootSetPrefixTuple E (O.shiftedEdges B n)
          (O.boringProductRootEquiv B n (bases 0)) (O.partialConeRootIndices c n base)
          branch (O.partialCone_lex_first_left B c n base (bases 0) hfirst) (levels 0)
          (M.boringProductEquiv (levels 0) v)
        colour (n + levels 0) ((O.boringProductRootEquiv B (n + levels 0)).symm z) = value 0) ∧
      O.BoringStrongProduct B G (ProtectedInitialLevels.levels n levels) hg
        (ProtectedInitialLevels.levels_strictMono n levels hl) ∧
      (∀ i, r n (G i) = r n (identityStrongSubtree (T i))) ∧
      O.PartialConePriorStability B c n base S levels hs hl hS (O.productColourToRoots B colour) := by
  obtain ⟨levels, hl, S, hs, hS, value, hcol, hbor, hprefix, hstable⟩ :=
    O.partialCone_aligned_vector_preserving_stability B c n base bases hbase hfirst colour
      (productStrong_one : ProductStrongStatement 1 (Fin 2 → Bool))
  refine ⟨levels, hl, S, hs, hS, value, ?_, hbor, hprefix, hstable⟩
  intro v hv
  exact hcol 0 v hv 0

end BoringMilliken.StableVectorRefinementCheck
