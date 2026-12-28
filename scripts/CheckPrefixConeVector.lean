import BoringMilliken.PartialConePrefix
import BoringMilliken.Examples

/-! The original product colouring, two different boring prefixes, and the
established one-dimensional strong theorem in an arbitrary two-tree forest.
The first-component order and equality of the free base nodes are the only
geometric alignment inputs. -/
namespace BoringMilliken.PrefixConeVectorCheck
open LevelEvolution Examples

example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (c : Fin 2) (n : Nat) (base : (T.without c).ProductLevel n)
    (bases : Fin 2 → O.BoringProductTuple B n)
    (hbase : ∀ i j, ((bases i).1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : Fin 2 → Bool),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) → ∀ i,
          let M := O.partialConeModel B c n base
          let x := M.boringProductEquiv (levels k) v
          let branch := (O.boringProductRootEquiv B n (bases i)).1 (O.rootIndexEquiv.symm c)
          let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
            (O.boringProductRootEquiv B n (bases i)) (O.partialConeRootIndices c n base)
            branch (O.partialCone_lex_first_left B c n base (bases i) hfirst) (levels k) x
          colour (n + levels k) ((O.boringProductRootEquiv B (n + levels k)).symm z) = value i := by
  obtain ⟨levels, hlevels, S, hs, hS, value, hc⟩ :=
    O.partialCone_aligned_product_vector_homogeneous B c n base bases hbase hfirst colour productStrong_one
  refine ⟨levels, hlevels, S, hs, hS, value, ?_⟩
  intro k v hv i
  have h := hc k v hv
  dsimp only at h
  exact (h i).1

end BoringMilliken.PrefixConeVectorCheck
