import BoringMilliken.PartialConeRefinement

/-! # One protected vector refinement

Apply the lower-dimensional strong theorem to aligned product prefixes,
then complete and graft the chosen cone product. The output combines the
homogeneous colour vector with the protected actual strong product, tuple
comparison, default root extension, and ambient stability persistence.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1000000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)

/-- One finite vector-colour refinement at an arbitrary level. The lower
dimensional strong theorem is an explicit hypothesis. -/
theorem partialCone_aligned_vector_protected_refinement {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (bases : ι → O.BoringProductTuple B n)
    (hbase : ∀ i j, ((bases i).1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hl : StrictMono levels)
      (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hl) (value : ι → κ),
      let E := O.toLevelEvolution B
      let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
      let M := O.partialConeModel B c n base
      let G := O.boringConeRefinement B n F M S levels hs hl hS
      let hg := O.boringConeRefinement_levels B n F M S levels hs hl hS
      let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
      let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
      let χ := O.productColourToRoots B colour
      (∀ k (v : M.ordered.BoringProductTuple M.boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) → ∀ i,
        let branch := (O.boringProductRootEquiv B n (bases i)).1 (O.rootIndexEquiv.symm c)
        let z := RootTuple.rootSetPrefixTuple E (O.shiftedEdges B n)
          (O.boringProductRootEquiv B n (bases i)) (O.partialConeRootIndices c n base)
          branch (O.partialCone_lex_first_left B c n base (bases i) hfirst) (levels k)
          (M.boringProductEquiv (levels k) v)
        colour (n + levels k) ((O.boringProductRootEquiv B (n + levels k)).symm z) = value i) ∧
      O.BoringStrongProduct B G (ProtectedInitialLevels.levels n levels) hg
        (ProtectedInitialLevels.levels_strictMono n levels hl) ∧
      (∀ i, r n (G i) = r n (identityStrongSubtree (T i))) ∧
      (∀ x : E.RootTuple n, (O.boringConeRefinementTuple B n F M S levels hs hl hS x).Boring ↔ x.Boring) ∧
      (∀ i, let t := (O.boringProductRootEquiv B n (bases i)).1 (O.rootIndexEquiv.symm c)
        (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint t =
          some ((E.tail n).defaultPath t (levels 0))) ∧
      ∀ i, E.DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) χ n
          (O.boringProductRootEquiv B n (bases i)) →
        E.DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) χ (n + levels 0)
          (RootTuple.image E (O.boringProductRootEquiv B n (bases i)) P hp) := by
  obtain ⟨levels, hl, S, hs, hS, value, hcolour⟩ :=
    O.partialCone_aligned_product_vector_homogeneous B c n base bases hbase hfirst colour hstrong
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  refine ⟨levels, hl, S, hs, hS, value, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v hv i
    exact (hcolour k v hv i).1
  · exact O.boringConeRefinement_boring B n F M S levels hs hl hS
  · exact O.boringConeRefinement_prefix B n F M S levels hs hl hS
  · exact O.boringConeRefinementTuple_boring_iff B n F M S levels hs hl hS
  · intro i
    exact O.partialConeRefinement_root_default B c n base S levels hs hl hS (bases i) hfirst
  · intro i hi
    exact O.partialConeRefinement_preserves_stableAt B c n base S levels hs hl hS
      (O.productColourToRoots B colour) (bases i) hfirst hi

end OrderedForest
end BoringMilliken
