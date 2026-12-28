import BoringMilliken.PartialConePrefixStability
import BoringMilliken.PartialConeVectorRefinement

/-! # A protected vector refinement preserves earlier stability

The lower-dimensional homogeneous vector can be chosen together with the
actual protected graft. Stability already present at or below the protected
level survives in that same refined strong product.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1500000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

/-- Earlier stable tuples survive on their protected levels or, at the
frontier, at the corresponding root images. -/
def PartialConePriorStability {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ) : Prop :=
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let χ := O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring colour
  (∀ orig : O.BoringProductTuple B n,
    (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour n
      (O.boringProductRootEquiv B n orig) →
    E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
      (roots.symm (O.rootIndexEquiv.symm c)) χ n
      (O.partialConeRefinementBoringTuple B c n base S levels hs hl hS
        (O.boringProductRootEquiv B n orig))) ∧
  ∀ m (hm : m < n) (x : (O.toLevelEvolution B).BoringRootTuple m),
    (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour m x →
    E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
      (roots.symm (O.rootIndexEquiv.symm c)) χ m
      (O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x)

/-- The protected graft preserves all earlier stability requirements. -/
theorem partialConeRefinement_preserves_prior_stability {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t) :
    O.PartialConePriorStability B c n base S levels hs hl hS colour := by
  constructor
  · intro orig hx
    exact O.partialConeRefinement_stable_in_refinement B c n base S levels hs hl hS colour orig hfirst hx
  · intro m hm x hx
    exact O.partialConeRefinement_protects_earlier_stability B c n base S levels hs hl hS colour hfirst m hm x hx

omit S levels hs hl hS in
/-- The homogeneous vector and preservation of earlier stability are
realized by one and the same protected strong-product refinement. -/
theorem partialCone_aligned_vector_preserving_stability {ι : Type u} {κ : Type v}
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
      O.PartialConePriorStability B c n base S levels hs hl hS (O.productColourToRoots B colour) := by
  obtain ⟨levels, hl, S, hs, hS, value, hcol, hbor, hprefix, _, _, _⟩ :=
    O.partialCone_aligned_vector_protected_refinement B c n base bases hbase hfirst colour hstrong
  exact ⟨levels, hl, S, hs, hS, value, hcol, hbor, hprefix,
    O.partialConeRefinement_preserves_prior_stability B c n base S levels hs hl hS
      (O.productColourToRoots B colour) hfirst⟩

end OrderedForest
end BoringMilliken
