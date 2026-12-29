import BoringMilliken.FullScheme
import Milliken.GeneralTree.Extensionality
import Milliken.GeneralTree.Ancestry

/-! # Lifting boring strong products to full schemes

The absolute projection is onto: complete the prescribed boundary
maps on the entire source levels. The relative lifting inside a
specified larger scheme is a further statement. -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace ExtensionBlock

theorem asMap_heq (b : O.ExtensionBlock B) (s h : Nat)
    (hs : b.source = s) (ht : b.finish = s + h) :
    HEq (b.asMap s h hs ht) b.map := by
  cases b with
  | mk a g F =>
    dsimp at hs
    subst s
    have hg : g = h := by simpa [finish] using ht
    subst h
    rfl

end ExtensionBlock

namespace FullScheme

theorem ofMaps_rootMap_heq (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n)) :
    HEq (ofMaps L hl r p).rootMap r :=
  ExtensionBlock.asMap_heq _ _ _ _ _

theorem ofMaps_boundaryMap_heq (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n)) (n : Nat) :
    HEq ((ofMaps L hl r p).boundaryMap n) (p n) :=
  ExtensionBlock.asMap_heq _ _ _ _ _

theorem projection_eq_of_maps (f : O.FullScheme B)
    (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n))
    (he : f.levels = L) (hr : HEq f.rootMap r)
    (hp : ∀ n, HEq (f.boundaryMap n) (p n)) :
    f.projection = O.selectedForestPaths B L hl r.rootProduct
      (fun n => (p n).map.paths B) := by
  subst L
  have hr' : f.rootMap = r := eq_of_heq hr
  have hp' : f.boundaryMap = p := funext (fun n => eq_of_heq (hp n))
  subst r
  subst p
  rfl

theorem ofMaps_projection (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n)) :
    (ofMaps L hl r p).projection = O.selectedForestPaths B L hl r.rootProduct
      (fun n => (p n).map.paths B) :=
  projection_eq_of_maps _ L hl r p (ofMaps_levels L hl r p)
    (ofMaps_rootMap_heq L hl r p) (ofMaps_boundaryMap_heq L hl r p)

end FullScheme

variable (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl)

namespace FullScheme

noncomputable def liftRoot : O.FullExtensionMap B 0 (L 0) :=
  FullExtensionMap.ofRootProduct
    ⟨strongRootProduct S L hs, (O.product_boring_iff_endpoint B _).2 hS.root_boring⟩

noncomputable def liftBoundary (n : Nat) :
    O.FullExtensionMap B (L n + 1) (strongGap L n) :=
  FullExtensionMap.ofPartial (O.strongBoundaryMap B S L hs n (strongGap L n)
    (strongGap_eq L hl n)) (hS.boundary_boring n)

noncomputable def liftStrong : O.FullScheme B :=
  ofMaps L hl (liftRoot S L hs hl hS) (liftBoundary S L hs hl hS)

theorem liftStrong_levels : (liftStrong S L hs hl hS).levels = L :=
  ofMaps_levels _ _ _ _

/-- Each child of a selected source node is in the domain of the partial
boundary map, hence its completed continuation is on the given subtree. -/
theorem boundary_next_mem_of_agrees (n : Nat)
    (Q : O.FullExtensionMap B (L n+1) (strongGap L n))
    (hQ : ∀ a z, (O.strongBoundaryMap B S L hs n (strongGap L n)
      (strongGap_eq L hl n)).endpoint a = some z → Q.image a = z)
    (i : Fin d)
    (x : T i) (hx : x ∈ (S i).sourceLevel n) (y : T i) (hxy : x ⋖ y) :
    O.forestPathNode B (L n + 1) (strongGap L n)
      (Q.map.paths B) i y
      (((T i).level_covBy hxy).trans (congrArg (· + 1) (hx.2.trans (congrFun (hs i) n))))
      ∈ (S i).sourceLevel (n+1) := by
  let gap := strongGap L n
  let F := O.strongBoundaryMap B S L hs n gap (strongGap_eq L hl n)
  let P := Q.map.paths B
  have hxlevel : (T i).level x = L n := hx.2.trans (congrFun (hs i) n)
  have hylevel : (T i).level y = L n + 1 :=
    ((T i).level_covBy hxy).trans (congrArg (· + 1) hxlevel)
  let a := (O.enum (L n)).symm ⟨i, ⟨x, hxlevel⟩⟩
  let b := (O.enum (L n + 1)).symm ⟨i, ⟨y, hylevel⟩⟩
  have ha : a ∈ O.selectedNodes S L n := by
    apply (O.selectedNodes_mem S L n a).2
    change (O.enum (L n) ((O.enum (L n)).symm ⟨i, ⟨x, hxlevel⟩⟩)).2.1 ∈
      (S (O.enum (L n) ((O.enum (L n)).symm ⟨i, ⟨x, hxlevel⟩⟩)).1).carrier
    rw [(O.enum _).apply_symm_apply]
    exact hx.1
  obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S L n) a).2 ha
  have hb : O.strongBoundary B S L n b := by
    have he : O.enum (L n) ((O.selectedSublevel S L n).index j) =
        (⟨i, ⟨x, hxlevel⟩⟩ : T.Level (L n)) := by
      change O.enum (L n) ((OrderedSublevel.ofFinset _).index j) = _
      rw [hj]
      exact (O.enum _).apply_symm_apply _
    let v : O.Child (L n) ((O.selectedSublevel S L n).index j) :=
      cast (congrArg T.ChildAt he.symm) (⟨y, hxy⟩ : T.ChildAt ⟨i, ⟨x, hxlevel⟩⟩)
    refine ⟨j, v, ?_⟩
    apply (O.enum (L n + 1)).injective
    change O.enum (L n + 1) ((O.toLevelEvolution B).target (L n)
      ((O.selectedSublevel S L n).index j) v) = O.enum _ b
    rw [O.target_node B]
    rw [(O.enum _).apply_symm_apply]
    have hn (z : T.Level (L n)) (e : z = ⟨i, ⟨x, hxlevel⟩⟩) :
        T.nextNode z (cast (congrArg T.ChildAt e.symm) (⟨y, hxy⟩ : T.ChildAt ⟨i, ⟨x, hxlevel⟩⟩)) =
          (⟨i, ⟨y, hylevel⟩⟩ : T.Level (L n + 1)) := by
      subst z
      rfl
    exact hn _ he
  have hactive : F.active b :=
    (O.strongBoundaryMap_active B S L hs n gap (strongGap_eq L hl n) b).2 hb
  obtain ⟨z, hz⟩ : ∃ z, F.endpoint b = some z := by
    cases he : F.endpoint b with
    | none => exact False.elim (hactive he)
    | some z => exact ⟨z, rfl⟩
  have hP : P.node b gap = z := hQ b z hz
  have hselected := O.strongBoundaryMap_selected B S L hs n gap (strongGap_eq L hl n) b z hz
  obtain ⟨ht, _, hnode⟩ := O.forestPathNode_spec B (L n+1) gap P i y hylevel
  change O.enum _ (P.node b gap) = _ at hnode
  rw [hP] at hnode
  rw [hnode] at hselected
  exact ⟨hselected, ht.trans ((strongGap_eq L hl n).trans (congrFun (hs i) (n+1)).symm)⟩

theorem liftBoundary_next_mem (i : Fin d) (n : Nat)
    (x : T i) (hx : x ∈ (S i).sourceLevel n) (y : T i) (hxy : x ⋖ y) :
    O.forestPathNode B (L n + 1) (strongGap L n)
      ((liftBoundary S L hs hl hS n).map.paths B) i y
      (((T i).level_covBy hxy).trans (congrArg (· + 1) (hx.2.trans (congrFun (hs i) n))))
      ∈ (S i).sourceLevel (n+1) :=
  boundary_next_mem_of_agrees S L hs hl n (liftBoundary S L hs hl hS n)
    (fun a z hz => FullExtensionMap.ofPartial_agrees _ (hS.boundary_boring n) a z hz)
    i x hx y hxy

/-- The immediate child on the ambient path between two distinct nodes. -/
private theorem child_below (U : Milliken.AmbientTree) {x z : U} (hxz : x < z) :
    ∃ y : U, x ⋖ y ∧ y ≤ z := by
  have hc : Order.pred z ⋖ z :=
    Order.pred_covBy_of_not_isMin (not_isMin_iff_ne_bot.mpr
      (ne_of_gt (lt_of_le_of_lt bot_le hxz)))
  rcases (Order.le_pred_of_lt hxz).eq_or_lt with he | hlt
  · exact ⟨z, he ▸ hc, le_rfl⟩
  · obtain ⟨y, hy, hyz⟩ := child_below U hlt
    exact ⟨y, hy, hyz.trans hc.le⟩
termination_by U.level z
decreasing_by exact U.level_lt hc.lt

/-- The safely completed scheme projects to exactly the given strong
product, including all of its nodes on every selected level. -/
theorem ofMaps_projection_of_agrees
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n+1) (strongGap L n))
    (hr : r.rootProduct.1 = strongRootProduct S L hs)
    (hagree : ∀ n a z, (O.strongBoundaryMap B S L hs n (strongGap L n)
      (strongGap_eq L hl n)).endpoint a = some z → (p n).image a = z) :
    (ofMaps L hl r p).projection = S := by
  let P := fun n => (p n).map.paths B
  let W := O.selectedForestPaths B L hl r.rootProduct P
  have hp : (ofMaps L hl r p).projection = W := ofMaps_projection L hl r p
  rw [hp]
  funext i
  have hWL : (W i).levels = L := rfl
  have hroot : (W i).root = (S i).root := congrArg (fun v => (v i).1) hr
  have hlevels (n : Nat) : (W i).sourceLevel n = (S i).sourceLevel n := by
    induction n with
    | zero => rw [(W i).sourceLevel_zero_eq_singleton, (S i).sourceLevel_zero_eq_singleton, hroot]
    | succ n ih =>
      have shared (x : T i) (hx : x ∈ (W i).sourceLevel n) (y : T i) (hxy : x ⋖ y) :
          ∃ q : T i, q ∈ (W i).sourceLevel (n+1) ∧ q ∈ (S i).sourceLevel (n+1) ∧ y ≤ q := by
        let hy := ((T i).level_covBy hxy).trans (congrArg (· + 1) hx.2)
        let q := O.forestPathNode B (L n+1) (strongGap L n) (P n) i y hy
        refine ⟨q, ?_, ?_, ?_⟩
        · exact O.selectedForestPaths_next_mem B L hl r.rootProduct P i n x hx y hxy
        · have hx' : x ∈ (S i).sourceLevel n := ih ▸ hx
          exact boundary_next_mem_of_agrees S L hs hl n (p n) (hagree n) i x hx' y hxy
        · exact (O.forestPathNode_spec B (L n+1) (strongGap L n) (P n) i y hy).choose_spec.1
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, hxl, hxz⟩ := (W i).predecessor_exists n z hz.1 hz.2
        have hne : x ≠ z := by
          intro he
          subst x
          exact (ne_of_lt ((W i).levels_strictMono (Nat.lt_succ_self n))) (hxl.symm.trans hz.2)
        obtain ⟨y, hxy, hyz⟩ := child_below (T i) (lt_of_le_of_ne hxz hne)
        obtain ⟨q, hqW, hqS, hyq⟩ := shared x ⟨hx,hxl⟩ y hxy
        obtain ⟨w, hw, huniq⟩ := (W i).successor_unique n x hx hxl y hxy
        have he : z = q := (huniq z ⟨hz.1,hz.2,hyz⟩).trans
          (huniq q ⟨hqW.1,hqW.2,hyq⟩).symm
        exact he.symm ▸ hqS
      · intro hz
        obtain ⟨x, hx, hxl, hxz⟩ := (S i).predecessor_exists n z hz.1 hz.2
        have hne : x ≠ z := by
          intro he
          subst x
          exact (ne_of_lt ((S i).levels_strictMono (Nat.lt_succ_self n))) (hxl.symm.trans hz.2)
        obtain ⟨y, hxy, hyz⟩ := child_below (T i) (lt_of_le_of_ne hxz hne)
        have hxW : x ∈ (W i).sourceLevel n := ih.symm ▸ (show x ∈ (S i).sourceLevel n from ⟨hx,hxl⟩)
        obtain ⟨q, hqW, hqS, hyq⟩ := shared x hxW y hxy
        obtain ⟨w, hw, huniq⟩ := (S i).successor_unique n x hx hxl y hxy
        have he : z = q := (huniq z ⟨hz.1,hz.2,hyz⟩).trans
          (huniq q ⟨hqS.1,hqS.2,hyq⟩).symm
        exact he.symm ▸ hqW
  apply StrongSubtree.ext_carrier
  rw [(W i).carrier_eq_iUnion_sourceLevel, (S i).carrier_eq_iUnion_sourceLevel]
  congr 1
  funext n
  exact hlevels n

/-- The absolute safe completion is a special case of the agreement
criterion, which also applies to relative safe completions. -/
theorem liftStrong_projection : (liftStrong S L hs hl hS).projection = S := by
  apply ofMaps_projection_of_agrees S L hs hl
  · exact congrArg Subtype.val (FullExtensionMap.rootProduct_ofRootProduct
      ⟨strongRootProduct S L hs, (O.product_boring_iff_endpoint B _).2 hS.root_boring⟩)
  · intro n a z hz
    exact FullExtensionMap.ofPartial_agrees _ (hS.boundary_boring n) a z hz

include hs hl hS in
/-- Every boring strong product has a full boring extension scheme above it. -/
theorem projection_surjective : ∃ f : O.FullScheme B, f.levels = L ∧ f.projection = S :=
  ⟨liftStrong S L hs hl hS, liftStrong_levels S L hs hl hS, liftStrong_projection S L hs hl hS⟩

end FullScheme
end OrderedForest
end BoringMilliken
