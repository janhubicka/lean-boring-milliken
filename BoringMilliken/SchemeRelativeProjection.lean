import BoringMilliken.SchemeProjectionRanges

/-! # Relative surjectivity of the scheme projection

A boring strong product contained in a projected scheme lifts to a
boring full subscheme of that very scheme. All full maps preserve the
prescribed boundary endpoints while composing only crossed ambient
blocks and common boring basic maps. -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

/-- Relative completion at an explicitly specified source level. -/
theorem relativeCompletionAt (f : O.FullScheme B) (a b : Nat) (hab : a ≤ b)
    {s h : Nat} (F : O.EndpointMap s h) (hf : F.Boring B)
    (hs : s = (f.block a).source) (ht : s+h = f.levels b)
    (hr : ∀ j, a ≤ j → j ≤ b → F.RespectsBlock (f.block j)) :
    ∃ G : O.FullExtensionMap B s h,
      (∀ x z, F.endpoint x = some z → G.image x = z) ∧
      ∀ j, a ≤ j → j ≤ b → (⟨s,h,G⟩ : O.ExtensionBlock B).Respects (f.block j) := by
  subst s
  exact f.relativeCompletion a b hab F hf ht hr

variable (f : O.FullScheme B)
    (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl)
    (hsub : ∀ i, (S i).carrier ⊆ (f.projection i).carrier)

include hsub in
/-- The absolute root map needs no further completion: all its points
are already prescribed by the roots of the contained strong product. -/
theorem liftRoot_respects (k : Nat) (hk : L 0 = f.levels k) (j : Nat) (hjk : j ≤ k) :
    (⟨0,L 0,liftRoot S L hs hl hS⟩ : O.ExtensionBlock B).Respects (f.block j) := by
  let r := liftRoot S L hs hl hS
  have hr : r.rootProduct.1 = strongRootProduct S L hs :=
    congrArg Subtype.val (FullExtensionMap.rootProduct_ofRootProduct
      ⟨strongRootProduct S L hs,(O.product_boring_iff_endpoint B _).2 hS.root_boring⟩)
  have hc : ∀ a z, r.map.endpoint a = some z →
      (O.enum (0+L 0) z).2.1 ∈ (f.projection (O.enum (0+L 0) z).1).carrier := by
    intro a z hz
    have he : r.image a = z := Option.some.inj ((r.endpoint_eq a).symm.trans hz)
    let i := O.rootIndexEquiv a
    have ha : O.rootIndexEquiv.symm i = a := O.rootIndexEquiv.symm_apply_apply a
    have hroot := r.rootProduct_image_enum i
    rw [ha,he] at hroot
    have hnode : O.enum (0+L 0) z = (⟨i,r.rootProduct.1 i⟩ : T.Level (0+L 0)) :=
      (congrArg (O.enum (0+L 0)) hroot).trans ((O.enum (0+L 0)).apply_symm_apply _)
    rw [hnode]
    have hval : (r.rootProduct.1 i).1 = (S i).root := congrArg (fun v => (v i).1) hr
    change (r.rootProduct.1 i).1 ∈ (f.projection i).carrier
    rw [hval]
    exact hsub i (S i).root_mem
  intro x
  exact f.endpointMap_respectsBlock_of_projection r.map j k hjk
    ((Nat.zero_add _).trans hk) hc x (r.image x) (r.endpoint_eq x)

include hS hsub in
/-- Relative completion of one entire ambient boundary of the contained
strong product. The output is simultaneously a full subscheme block
and agrees with the prescribed partial strong boundary. -/
theorem exists_relativeBoundary (μ : Nat → Nat) (hm : StrictMono μ)
    (hL : ∀ n, L n = f.levels (μ n)) (n : Nat) :
    ∃ p : O.FullExtensionMap B (L n+1) (strongGap L n),
      (∀ a z, (O.strongBoundaryMap B S L hs n (strongGap L n)
        (strongGap_eq L hl n)).endpoint a = some z → p.image a = z) ∧
      ∀ j, μ n+1 ≤ j → j ≤ μ (n+1) →
        (⟨L n+1,strongGap L n,p⟩ : O.ExtensionBlock B).Respects (f.block j) := by
  let F := O.strongBoundaryMap B S L hs n (strongGap L n) (strongGap_eq L hl n)
  have ha : μ n+1 ≤ μ (n+1) := hm (Nat.lt_succ_self n)
  have hsource : L n+1 = (f.block (μ n+1)).source :=
    (congrArg (·+1) (hL n)).trans (f.consecutive (μ n)).symm
  have ht : (L n+1)+strongGap L n = f.levels (μ (n+1)) :=
    (strongGap_eq L hl n).trans (hL (n+1))
  apply f.relativeCompletionAt (μ n+1) (μ (n+1)) ha F (hS.boundary_boring n) hsource ht
  intro j hj hj'
  apply f.endpointMap_respectsBlock_of_projection F j (μ (n+1)) hj' ht
  intro x z hz
  exact hsub _ (O.strongBoundaryMap_selected B S L hs n _ _ x z hz)

include hs hl hS hsub in
/-- Relative projection surjectivity with the selected level indices
specified explicitly. -/
theorem relativeProjection_surjective_of_levels (μ : Nat → Nat) (hm : StrictMono μ)
    (hL : ∀ n, L n = f.levels (μ n)) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ g.levels = L ∧ g.projection = S := by
  let r := liftRoot S L hs hl hS
  have hroot : r.rootProduct.1 = strongRootProduct S L hs :=
    congrArg Subtype.val (FullExtensionMap.rootProduct_ofRootProduct
      ⟨strongRootProduct S L hs,(O.product_boring_iff_endpoint B _).2 hS.root_boring⟩)
  choose p hp hpres using fun n => f.exists_relativeBoundary S L hs hl hS hsub μ hm hL n
  let g := ofMaps L hl r p
  have hg : g.levels = L := ofMaps_levels _ _ _ _
  refine ⟨g, ?_,hg,ofMaps_projection_of_agrees S L hs hl r p hroot hp⟩
  constructor
  · intro k
    exact ⟨μ k,(congrFun hg k).trans (hL k)⟩
  · intro k j hj htop
    cases k with
    | zero =>
      have htop' : f.levels j ≤ f.levels (μ 0) := htop.trans
        ((congrFun hg 0).trans (hL 0)).le
      exact f.liftRoot_respects S L hs hl hS hsub (μ 0) (hL 0) j
        (f.levels_strict.le_iff_le.mp htop')
    | succ k =>
      have htop' : f.levels j ≤ f.levels (μ (k+1)) := htop.trans
        ((congrFun hg (k+1)).trans (hL (k+1))).le
      have hbot : μ k+1 ≤ j := by
        change L k+1 ≤ f.levels j at hj
        have hbad : f.levels (μ k)+1 ≤ f.levels j := by rwa [← hL k]
        have hlt : f.levels (μ k) < f.levels j := by omega
        exact f.levels_strict.lt_iff_lt.mp hlt
      exact hpres k j hbot (f.levels_strict.le_iff_le.mp htop')

include hs hl hS hsub in
/-- In positive dimension, level inclusion follows from carrier
inclusion, so the level subsequence is not a separate hypothesis. -/
theorem relativeProjection_surjective (hd : 0 < d) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ g.levels = L ∧ g.projection = S := by
  have hlevels (n : Nat) : ∃ k, L n = f.levels k := by
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨x,hx⟩ := (S i).sourceLevel_nonempty n
    obtain ⟨k,hk⟩ := (f.projection i).carrier_levels x (hsub i hx.1)
    exact ⟨k,((congrFun (hs i) n).symm.trans hx.2.symm).trans hk⟩
  choose μ hL using hlevels
  have hm : StrictMono μ := by
    intro i j hij
    apply f.levels_strict.lt_iff_lt.mp
    rw [← hL i,← hL j]
    exact hl hij
  exact f.relativeProjection_surjective_of_levels S L hs hl hS hsub μ hm hL

end FullScheme
end OrderedForest
end BoringMilliken
