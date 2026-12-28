import BoringMilliken.PartialConeVector

/-! Two colours and two default branches in an arbitrary two-tree ordered
forest. The previously proved one-dimensional strong theorem supplies the
only Ramsey input; there is no tuple-equivalence hypothesis. -/
namespace BoringMilliken.PartialConeVectorCheck
open LevelEvolution

example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (c : Fin 2) (n : Nat) (base : (T.without c).ProductLevel n)
    (branches : Fin 2 → Fin (((O.toLevelEvolution B).tail n).width 0))
    (hcomponent : ∀ i, (O.enum n (branches i)).1 = c)
    (hleft : ∀ i r, r ∈ O.partialConeRootIndices c n base → branches i < r)
    (colour : (k : Nat) → ((O.toLevelEvolution B).tail n).BoringRootTuple k → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : Fin 2 → Bool),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) → ∀ i,
        ((O.shiftedEdges B n).rootSetDefaultColourVector
          (O.partialConeRootIndices c n base) branches hleft colour (levels k)
          ((O.partialConeModel B c n base).boringProductEquiv (levels k) v)) i = value i := by
  obtain ⟨levels, hlevels, S, hs, hS, value, hv⟩ :=
    O.partialCone_vector_homogeneous B c n base branches hcomponent hleft colour productStrong_one
  exact ⟨levels, hlevels, S, hs, hS, value, fun k v hmem i => congrFun (hv k v hmem) i⟩

end BoringMilliken.PartialConeVectorCheck
