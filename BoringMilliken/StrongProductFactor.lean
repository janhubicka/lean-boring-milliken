import BoringMilliken.StrongProductComposition

/-! # Factoring nested actual strong trees

Carrier containment, rather than a chosen embedding, determines the
relative strong tree in the identity compression.
-/
namespace BoringMilliken
open Milliken
open Milliken.GeneralTree
open Milliken.GeneralTree.CompressedSourceSelection

namespace StrongComposition
variable {U : AmbientTree} (S C : StrongSubtree U)

private theorem child_below {x z : U} (hxz : x < z) :
    ∃ y : U, x ⋖ y ∧ y ≤ z := by
  have hc : Order.pred z ⋖ z :=
    Order.pred_covBy_of_not_isMin (not_isMin_iff_ne_bot.mpr
      (ne_of_gt (lt_of_le_of_lt bot_le hxz)))
  rcases (Order.le_pred_of_lt hxz).eq_or_lt with he | hlt
  · exact ⟨z, he ▸ hc, le_rfl⟩
  · obtain ⟨y, hy, hyz⟩ := child_below hlt
    exact ⟨y, hy, hyz.trans hc.le⟩
termination_by U.level z
decreasing_by exact U.level_lt hc.lt

/-- A selected ambient node viewed in the compressed forest. -/
private def selectedNode (n : Nat) (x : U) (hx : x ∈ S.carrier)
    (hl : U.level x = S.levels n) : Compressed S := ⟨n, x, hx, hl⟩

private theorem selectedNode_level (n : Nat) (x : U) (hx : x ∈ S.carrier)
    (hl : U.level x = S.levels n) :
    (Compressed S).level (selectedNode S n x hx hl) = n :=
  compressedAmbient_level_eq_index S sourceIdentity _

variable (K : Nat → Nat) (hK : StrictMono K)
  (hC : C.levels = S.levels ∘ K) (hsub : C.carrier ⊆ S.carrier)

include hC in
private theorem factor_level (x : Compressed S) (n : Nat)
    (h : U.level (value S x) = C.levels n) : (Compressed S).level x = K n :=
  S.levels_strictMono.injective ((value_level S x).symm.trans (h.trans (congrFun hC n)))

/-- Pull a nested strong subtree back to its relative levels, without
any extra thinning or a premise about boringness. -/
noncomputable def factor : StrongSubtree (Compressed S) where
  carrier := value S ⁻¹' C.carrier
  levels := K
  levels_strictMono := hK
  root := selectedNode S (K 0) C.root (hsub C.root_mem)
    (C.root_level.trans (congrFun hC 0))
  root_mem := C.root_mem
  root_level := selectedNode_level S _ _ _ _
  root_below := by
    intro x hx
    exact (value_le_iff S _ x).1 (C.root_below _ hx)
  carrier_levels := by
    intro x hx
    obtain ⟨n, hn⟩ := C.carrier_levels _ hx
    exact ⟨n, factor_level S C K hC x n hn⟩
  predecessor_exists := by
    intro n x hx hl
    have hxl : U.level (value S x) = C.levels (n+1) :=
      (value_level S x).trans ((congrArg S.levels hl).trans (congrFun hC _).symm)
    obtain ⟨y, hy, hyl, hyx⟩ := C.predecessor_exists n _ hx hxl
    let z := selectedNode S (K n) y (hsub hy) (hyl.trans (congrFun hC n))
    exact ⟨z, hy, selectedNode_level S _ _ _ _, (value_le_iff S z x).1 hyx⟩
  successor_unique := by
    intro n x hx hl y hxy
    have hxl : U.level (value S x) = C.levels n :=
      (value_level S x).trans ((congrArg S.levels hl).trans (congrFun hC _).symm)
    have hval : value S x < value S y := lt_of_le_of_ne
      ((value_le_iff S x y).2 hxy.le) (fun h => hxy.lt.ne (value_injective S h))
    obtain ⟨z, hxz, hzy⟩ := child_below hval
    obtain ⟨w, hw, hu⟩ := C.successor_unique n _ hx hxl z hxz
    let t := selectedNode S (K (n+1)) w (hsub hw.1) (hw.2.1.trans (congrFun hC _))
    refine ⟨t, ⟨hw.1, selectedNode_level S _ _ _ _,
      child_above_le S x t z hxz hw.2.2 y hxy hzy⟩, ?_⟩
    rintro a ⟨ha, hal, hya⟩
    apply value_injective S
    apply hu
    exact ⟨ha, (value_level S a).trans ((congrArg S.levels hal).trans (congrFun hC _).symm),
      hzy.trans ((value_le_iff S y a).2 hya)⟩

/-- Exact inverse to composition, including the entire carrier. -/
theorem compose_factor : compose S (factor S C K hK hC hsub) = C := by
  apply StrongSubtree.ext_carrier
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨n, hn⟩ := S.carrier_levels x (hsub hx)
    exact ⟨selectedNode S n x (hsub hx) hn, hx, rfl⟩

/-- A strong tree contained in another has an automatically synchronized
relative level map (in one coordinate). -/
theorem exists_levelFactor (hsub : C.carrier ⊆ S.carrier) :
    ∃ K : Nat → Nat, StrictMono K ∧ C.levels = S.levels ∘ K := by
  have hex : ∀ n : Nat, ∃ k : Nat, C.levels n = S.levels k := by
    intro n
    obtain ⟨x, hx⟩ := C.sourceLevel_nonempty n
    obtain ⟨k, hk⟩ := S.carrier_levels x (hsub hx.1)
    exact ⟨k, hx.2.symm.trans hk⟩
  let K := fun n => Classical.choose (hex n)
  have he : C.levels = S.levels ∘ K := funext fun n => Classical.choose_spec (hex n)
  refine ⟨K, ?_, he⟩
  intro a b hab
  have h := C.levels_strictMono hab
  rw [he] at h
  exact S.levels_strictMono.lt_iff_lt.mp h

end StrongComposition
end BoringMilliken
