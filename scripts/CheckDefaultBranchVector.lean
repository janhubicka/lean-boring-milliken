import BoringMilliken.DefaultBranchVector
import BoringMilliken.RootSetDefaultVector

/-! The finite-vector step instantiated with two default branches, two
colours and an arbitrary actual one-tree free forest. The strong theorem
in the free coordinate is the already established one-dimensional theorem. -/
namespace BoringMilliken.DefaultBranchVectorCheck
open LevelEvolution

example {T : Forest 1} (O : OrderedForest T) (B : O.BoringSystem)
    {E : LevelEvolution} (C : Fin 2 → E.BranchConditioning)
    (hdefault : ∀ i k, (C i).child k = (E.safety k).defaultChild ((C i).node k))
    (hG : ∀ i, (C i).unconditionedFreeEvolution = O.toLevelEvolution B)
    (colour : (n : Nat) → E.BoringRootTuple n → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : O.BoringStrongProduct B S levels hs hlevels) (c : Fin 2 → Bool),
      ∀ i n (v : O.BoringProductTuple B (levels n)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        (C i).defaultBranchColour (hdefault i) colour (levels n)
          ((hG i).symm ▸ O.boringProductRootEquiv B (levels n) v) = c i :=
  O.productStrong_defaultBranchColourVector B C hdefault hG colour productStrong_one


/-- The selected-root cone vector also works with the actual one-dimensional
strong theorem, once the concrete free forest's tuples are identified. -/
example {T : Forest 1} (O : OrderedForest T) (B : O.BoringSystem)
    {E : LevelEvolution} (D : E.ParentEdges) (roots : Finset (Fin (E.width 0)))
    (branches : Fin 2 → Fin (E.width 0))
    (hleft : ∀ i r, r ∈ roots → branches i < r)
    (tupleEquiv : ∀ n, (O.toLevelEvolution B).BoringRootTuple n ≃
      (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple n)
    (colour : (n : Nat) → E.BoringRootTuple n → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : O.BoringStrongProduct B S levels hs hlevels) (c : Fin 2 → Bool),
      ∀ n (v : O.BoringProductTuple B (levels n)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        D.rootSetDefaultColourVector roots branches hleft colour (levels n)
          (tupleEquiv (levels n) (O.boringProductRootEquiv B (levels n) v)) = c :=
  O.productStrong_rootSetDefaultVector B D roots branches hleft tupleEquiv colour productStrong_one

end BoringMilliken.DefaultBranchVectorCheck
