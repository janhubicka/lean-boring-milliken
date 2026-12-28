import BoringMilliken.PartialConeBoundary
import BoringMilliken.DenseImpliesStrong

/-! Integration: two original prefixes sharing one free base, an arbitrary
two-component forest and finite colouring. Use the proved one-dimensional
strong theorem, then check the resulting protected vector refinement. -/
namespace BoringMilliken.PartialConeVectorRefinementCheck
open LevelEvolution
open Milliken.GeneralTree
open OrderedForest
set_option maxHeartbeats 1000000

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
      let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
      let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
      let χ := O.productColourToRoots B colour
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
      (∀ x : E.RootTuple n, (O.boringConeRefinementTuple B n F M S levels hs hl hS x).Boring ↔ x.Boring) ∧
      (∀ i, let t := (O.boringProductRootEquiv B n (bases i)).1 (O.rootIndexEquiv.symm c)
        (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint t =
          some ((E.tail n).defaultPath t (levels 0))) ∧
      (∀ m (_hm : n ≤ m)
        (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
        (b : Fin (O.width (n + (levels (m - n) + 1)))) (_hab : HEq a b),
        (O.enum (n + (levels (m - n) + 1)) b).1 = c →
        O.strongBoundary B G (ProtectedInitialLevels.levels n levels) m a →
        ∃ w, (O.strongBoundaryMap B G (ProtectedInitialLevels.levels n levels) hg m
          (strongGap (ProtectedInitialLevels.levels n levels) m)
          (strongGap_eq (ProtectedInitialLevels.levels n levels) (ProtectedInitialLevels.levels_strictMono n levels hl) m)).endpoint a = some w ∧
          HEq w (((E.tail n).tail (levels (m - n) + 1)).defaultPath b (strongGap levels (m - n)))) ∧
      ∀ i, E.DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) χ n
          (O.boringProductRootEquiv B n (bases i)) →
        E.DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) χ (n + levels 0)
          (RootTuple.image E (O.boringProductRootEquiv B n (bases i)) P hp) := by
  obtain ⟨levels, hl, S, hs, hS, value, hcol, hbor, hprefix, htuple, hdefault, hstable⟩ :=
    O.partialCone_aligned_vector_protected_refinement B c n base bases hbase hfirst colour
      (productStrong_one : ProductStrongStatement 1 (Fin 2 → Bool))
  refine ⟨levels, hl, S, hs, hS, value, ?_, hbor, hprefix, htuple, hdefault, ?_, hstable⟩
  · intro v hv
    exact hcol 0 v hv 0
  · intro m hm a b hab hc ha
    exact O.partialConeRefinement_tail_boundary_default B c n base S levels hs hl hS hfirst m hm a b hab hc ha

end BoringMilliken.PartialConeVectorRefinementCheck
