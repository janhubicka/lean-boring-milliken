import BoringMilliken.FreeConeInclusion
import BoringMilliken.DenseImpliesStrong

/-! Integration: the proved one-dimensional strong theorem supplies the
chosen cone product, which is completed without changing its carrier in the
free cones. -/
namespace BoringMilliken.FreeConeInclusionCheck
open Milliken.GeneralTree

example {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
    (F : (O.toLevelEvolution B).FreeConeSelection) (M : F.ForestModel 1)
    (colour : (n : Nat) → M.ordered.BoringProductTuple M.boringSystem n → Bool) :
    ∃ (levels : Nat → Nat) (hl : StrictMono levels)
      (S : ∀ i, StrongSubtree (M.forest i)) (hs : ∀ i, (S i).levels = levels)
      (_hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) (c : Bool)
      (R : ∀ i, StrongSubtree (T i)) (hr : ∀ i, (R i).levels = levels),
      (∀ n (v : M.ordered.BoringProductTuple M.boringSystem (levels n)),
        (∀ i, (v.1 i).1 ∈ (S i).carrier) → colour (levels n) v = c) ∧
      O.BoringStrongProduct B R levels hr hl ∧
      ∀ k (z : Fin (F.width k)),
        (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier ↔
          (O.enum k ((F.index k).index z)).2.1 ∈ (R (O.enum k ((F.index k).index z)).1).carrier := by
  obtain ⟨levels, hl, S, hs, hS, c, hc⟩ := productStrong_one M.forest M.ordered M.boringSystem colour
  refine ⟨levels, hl, S, hs, hS, c, O.freeConeCompletedProduct B F M S levels hs hl hS,
    O.freeConeCompletedProduct_levels B F M S levels hs hl hS, hc,
    O.freeConeCompletedProduct_boring B F M S levels hs hl hS, ?_⟩
  exact O.freeConeCompletedProduct_carrier_iff B F M S levels hs hl hS

end BoringMilliken.FreeConeInclusionCheck
