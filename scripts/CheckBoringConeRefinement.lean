import BoringMilliken.BoringConeRefinement
import BoringMilliken.PartialConeVector
import BoringMilliken.DenseImpliesStrong

/-! Integration: obtain a homogeneous strong product on actual non-omitted
cones, then construct its protected refinement in the original forest. -/
namespace BoringMilliken.BoringConeRefinementCheck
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
      (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) (value : Bool),
      let G := O.boringConeRefinement B n F M S levels hs hl hS
      let hg := O.boringConeRefinement_levels B n F M S levels hs hl hS
      (∀ k (v : M.ordered.BoringProductTuple M.boringSystem (levels k)),
        (∀ i, (v.1 i).1 ∈ (S i).carrier) → colour (levels k) v = value) ∧
      O.BoringStrongProduct B G (ProtectedInitialLevels.levels n levels) hg
        (ProtectedInitialLevels.levels_strictMono n levels hl) ∧
      (∀ i, r n (G i) = r n (identityStrongSubtree (T i))) ∧
      (∀ k (z : Fin (F.width k)),
        (O.enum (n + k) ((F.index k).index z)).2.1 ∈
            (G (O.enum (n + k) ((F.index k).index z)).1).carrier ↔
          (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier) ∧
      (O.boringConeRefinementRootMap B n F M S levels hs hl hS).Boring B ∧
      Function.Injective (fun a => (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint a) ∧
      ∀ z, (∃ a, (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint a = some z) ↔
        (O.enum (n + levels 0) z).2.1 ∈ (G (O.enum (n + levels 0) z).1).carrier := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  obtain ⟨levels, hl, S, hs, hS, value, hv⟩ := productStrong_one M.forest M.ordered M.boringSystem colour
  exact ⟨levels, hl, S, hs, hS, value, hv,
    O.boringConeRefinement_boring B n F M S levels hs hl hS,
    O.boringConeRefinement_prefix B n F M S levels hs hl hS,
    O.boringConeRefinement_selected_carrier_iff B n F M S levels hs hl hS,
    O.boringConeRefinementRootMap_boring B n F M S levels hs hl hS,
    O.boringConeRefinementRootMap_injective B n F M S levels hs hl hS,
    O.boringConeRefinementRootMap_image_iff B n F M S levels hs hl hS⟩

end BoringMilliken.BoringConeRefinementCheck
