import BoringMilliken.FiniteSchemeProjection

/-! # Relative lifting of finite projected products

A finite boring strong product is represented as an initial part of a
boring strong product. Only its finite carrier need lie in the ambient
projection; no relative infinite extension is assumed. -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

variable (f : O.FullScheme B) (S : ∀ i, StrongSubtree (T i))
    (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl)

include hs hl hS in
/-- Relative lifting for every finite height, in positive
dimension. The finite target may have an arbitrary boring extension,
not necessarily one contained in the ambient scheme. -/
theorem finiteRelativeProjection_surjective (n : Nat) (hd : 0 < d)
    (hsub : ∀ i, (S i).initialPart n ⊆ (f.projection i).carrier) :
    ∃ a : O.FiniteScheme B n, (∃ m, a.RangeSubscheme (f.approx m)) ∧
      ∀ i, a.projectionCarrier i = (S i).initialPart n := by
  by_cases hn : n = 0
  · subst n
    refine ⟨FiniteScheme.empty,⟨0,FiniteScheme.empty_rangeSubscheme _⟩,?_⟩
    intro i
    simp [FiniteScheme.projectionCarrier]
  have hLexists (k : Fin n) : ∃ j, L k = f.levels j := by
    let i : Fin d := ⟨0,hd⟩
    obtain ⟨x,hx⟩ := (S i).sourceLevel_nonempty k
    obtain ⟨j,hj⟩ := (f.projection i).carrier_levels x
      (hsub i ((S i).sourceLevel_subset_initialPart k.isLt hx))
    exact ⟨j,((congrFun (hs i) k).symm.trans hx.2.symm).trans hj⟩
  choose μ hL using hLexists
  have hm : StrictMono μ := by
    intro i j hij
    apply f.levels_strict.lt_iff_lt.mp
    rw [← hL i,← hL j]
    exact hl hij
  let r := liftRoot S L hs hl hS
  have hr : r.rootProduct.1 = strongRootProduct S L hs :=
    congrArg Subtype.val (FullExtensionMap.rootProduct_ofRootProduct
      ⟨strongRootProduct S L hs,(O.product_boring_iff_endpoint B _).2 hS.root_boring⟩)
  let zero : Fin n := ⟨0,by omega⟩
  have hrootRespects (j : Nat) (hj : j ≤ μ zero) :
      (⟨0,L 0,r⟩ : O.ExtensionBlock B).Respects (f.block j) := by
    intro a
    apply f.endpointMap_respectsBlock_of_projection r.map j (μ zero) hj
      ((Nat.zero_add _).trans (hL zero)) _ a (r.image a) (r.endpoint_eq a)
    intro x z hx
    have he : r.image x = z := Option.some.inj ((r.endpoint_eq x).symm.trans hx)
    let i := O.rootIndexEquiv x
    have hroot := r.rootProduct_image_enum i
    rw [O.rootIndexEquiv.symm_apply_apply x,he] at hroot
    have hnode : O.enum (0+L 0) z = (⟨i,r.rootProduct.1 i⟩ : T.Level (0+L 0)) :=
      (congrArg (O.enum (0+L 0)) hroot).trans ((O.enum (0+L 0)).apply_symm_apply _)
    rw [hnode]
    have hval : (r.rootProduct.1 i).1 = (S i).root := congrArg (fun v => (v i).1) hr
    change (r.rootProduct.1 i).1 ∈ (f.projection i).carrier
    rw [hval]
    apply hsub i
    apply (S i).sourceLevel_subset_initialPart (show 0<n by omega)
    rw [(S i).sourceLevel_zero_eq_singleton]
    exact Set.mem_singleton _
  have hpExists (k : Nat) :
      ∃ p : O.FullExtensionMap B (L k+1) (strongGap L k),
      (∀ a z, (O.strongBoundaryMap B S L hs k (strongGap L k)
        (strongGap_eq L hl k)).endpoint a = some z → p.image a = z) ∧
      ∀ hk : k+1 < n, ∀ j, μ ⟨k,by omega⟩+1 ≤ j → j ≤ μ ⟨k+1,hk⟩ →
        (⟨L k+1,strongGap L k,p⟩ : O.ExtensionBlock B).Respects (f.block j) := by
    by_cases hk : k+1<n
    · let i : Fin n := ⟨k,by omega⟩
      let i' : Fin n := ⟨k+1,hk⟩
      let F := O.strongBoundaryMap B S L hs k (strongGap L k) (strongGap_eq L hl k)
      have ha : μ i+1 ≤ μ i' := hm (show i < i' by exact Nat.lt_succ_self k)
      have hsource : L k+1 = (f.block (μ i+1)).source :=
        (congrArg (·+1) (hL i)).trans (f.consecutive (μ i)).symm
      have ht : (L k+1)+strongGap L k = f.levels (μ i') :=
        (strongGap_eq L hl k).trans (hL i')
      obtain ⟨p,hp,hpres⟩ := f.relativeCompletionAt (μ i+1) (μ i') ha F
        (hS.boundary_boring k) hsource ht (by
          intro j _ hj
          apply f.endpointMap_respectsBlock_of_projection F j (μ i') hj ht
          intro x z hz
          have hmem := O.strongBoundaryMap_selected B S L hs k _ _ x z hz
          apply hsub _
          apply (S _).sourceLevel_subset_initialPart hk
          refine ⟨hmem,?_⟩
          exact (O.enum _ z).2.2.trans ((strongGap_eq L hl k).trans (congrFun (hs _) (k+1)).symm))
      exact ⟨p,hp,fun _ => hpres⟩
    · exact ⟨liftBoundary S L hs hl hS k,
        fun a z hz => FullExtensionMap.ofPartial_agrees _ (hS.boundary_boring k) a z hz,
        fun hk' => False.elim (hk hk')⟩
  choose p hp hpres using hpExists
  let g := ofMaps L hl r p
  have hg : g.levels = L := ofMaps_levels _ _ _ _
  have hproj : g.projection = S :=
    ofMaps_projection_of_agrees S L hs hl r p hr hp
  let last : Fin n := ⟨n-1,by omega⟩
  let m := μ last+1
  refine ⟨g.approx n,⟨m,?_⟩,?_⟩
  · constructor
    · intro k
      have hle : k ≤ last := by change k.val ≤ n-1; omega
      refine ⟨⟨μ k, Nat.lt_succ_of_le (hm.monotone hle)⟩,?_⟩
      change g.levels k = f.levels (μ k)
      rw [hg]
      exact hL k
    · intro k j hj htop
      have ht : f.levels j ≤ f.levels (μ k) := htop.trans
        (((congrFun hg k).trans (hL k)).le)
      have hj' := f.levels_strict.le_iff_le.mp ht
      rcases k with ⟨k,hk⟩
      cases k with
      | zero => exact hrootRespects j hj'
      | succ k =>
        have hbot : μ ⟨k,by omega⟩+1 ≤ j := by
          change L k+1 ≤ f.levels j at hj
          have hlt : f.levels (μ ⟨k,by omega⟩) < f.levels j := by
            rw [← hL ⟨k,by omega⟩]
            exact hj
          exact f.levels_strict.lt_iff_lt.mp hlt
        exact hpres k hk j hbot hj'
  · intro i
    rw [FiniteScheme.projectionCarrier_approx,hproj]

/-- Observation es-str for realized finite boring strong products,
including the empty product prefix. The right side independently
requires boring realization, and componentwise carrier containment. -/
theorem finiteRelativeProjection_iff (f : O.FullScheme B) (n : Nat) (hd : 0 < d)
    (C : ∀ i, Set (T i)) :
    (∃ a : O.FiniteScheme B n, (∃ m, a.RangeSubscheme (f.approx m)) ∧
      ∀ i, a.projectionCarrier i = C i) ↔
    (∃ (U : ∀ i, StrongSubtree (T i)) (K : Nat → Nat)
      (hu : ∀ i, (U i).levels = K) (hk : StrictMono K),
      O.BoringStrongProduct B U K hu hk ∧ ∀ i, (U i).initialPart n = C i) ∧
      ∀ i, C i ⊆ (f.projection i).carrier := by
  constructor
  · rintro ⟨a,⟨m,hm⟩,ha⟩
    refine ⟨⟨a.extend.projection,a.extend.levels,a.extend.projection_levels,
      a.extend.levels_strict,a.extend.projection_boring,ha⟩,?_⟩
    intro i
    rw [← ha i]
    exact FiniteScheme.projectionCarrier_subset hm i
  · rintro ⟨⟨U,K,hu,hk,hU,hC⟩,hsub⟩
    obtain ⟨a,hm,ha⟩ := f.finiteRelativeProjection_surjective U K hu hk hU n hd
      (fun i => (hC i).symm ▸ hsub i)
    exact ⟨a,hm,fun i => (ha i).trans (hC i)⟩

/-- Observation es-str for infinite boring strong products. -/
theorem relativeProjection_iff (f : O.FullScheme B)
    (U : ∀ i, StrongSubtree (T i)) (K : Nat → Nat)
    (hu : ∀ i, (U i).levels = K) (hk : StrictMono K)
    (hU : O.BoringStrongProduct B U K hu hk) (hd : 0 < d) :
    (∃ g : O.FullScheme B, g.RangeSubscheme f ∧ g.levels = K ∧ g.projection = U) ↔
      ∀ i, (U i).carrier ⊆ (f.projection i).carrier := by
  constructor
  · rintro ⟨g,hg,_,he⟩
    rw [← he]
    exact projection_mono hg
  · intro h
    exact f.relativeProjection_surjective U K hu hk hU h hd

end FullScheme
end OrderedForest
end BoringMilliken
