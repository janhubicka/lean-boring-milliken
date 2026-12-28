import BoringMilliken.AllLevelCompletion
import BoringMilliken.PartialConeVector
import BoringMilliken.DenseImpliesStrong

/-! Integration: apply the existing one-dimensional strong theorem to the
actual non-omitted cones at any ambient level, then complete that exact
product on the forest of all cones at the same level. -/
namespace BoringMilliken.AllLevelCompletionCheck
open LevelEvolution
open Milliken.GeneralTree

example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (c : Fin 2) (n : Nat) (base : (T.without c).ProductLevel n)
    (colour : (k : Nat) → (O.partialConeModel B c n base).ordered.BoringProductTuple
      (O.partialConeModel B c n base).boringSystem k → Bool) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    ∃ (levels : Nat → Nat) (hl : StrictMono levels)
      (S : ∀ i, StrongSubtree (M.forest i)) (hs : ∀ i, (S i).levels = levels)
      (_hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) (value : Bool)
      (R : ∀ i, StrongSubtree (O.allLevelCones n i)) (hr : ∀ i, (R i).levels = levels),
      (∀ k (v : M.ordered.BoringProductTuple M.boringSystem (levels k)),
        (∀ i, (v.1 i).1 ∈ (S i).carrier) → colour (levels k) v = value) ∧
      (O.allLevelConeModel B n).ordered.BoringStrongProduct (O.allLevelConeModel B n).boringSystem R levels hr hl ∧
      ∀ k (z : Fin (F.width k)),
        let z' := Fin.cast (O.allLevelFreeSelection_width B n F k).symm z
        (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier ↔
        ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z')).2.1 ∈
          (R ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z')).1).carrier := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  obtain ⟨levels, hl, S, hs, hS, value, hv⟩ := productStrong_one M.forest M.ordered M.boringSystem colour
  refine ⟨levels, hl, S, hs, hS, value, O.allLevelCompletedProduct B n F M S levels hs hl hS,
    O.allLevelCompletedProduct_levels B n F M S levels hs hl hS, hv,
    O.allLevelCompletedProduct_boring B n F M S levels hs hl hS, ?_⟩
  exact O.allLevelCompletedProduct_original_carrier_iff B n F M S levels hs hl hS

end BoringMilliken.AllLevelCompletionCheck
