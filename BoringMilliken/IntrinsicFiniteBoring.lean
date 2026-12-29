import BoringMilliken.StrongApproximationProjection
import BoringMilliken.DefaultStrongProduct

/-! # Finite boringness without a boring infinite continuation

The finite vector approximation library uses ordinary infinite
realizers. The realizer of a finite boring product need not itself be
boring above that prefix. Agreement on only the first finitely many
boundary maps suffices: safely complete them, and choose arbitrary
default boring maps later.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

private theorem child_below_prefix (U : Milliken.AmbientTree) {x z : U}
    (hxz : x < z) : ∃ y : U, x ⋖ y ∧ y ≤ z := by
  have hc : Order.pred z ⋖ z :=
    Order.pred_covBy_of_not_isMin (not_isMin_iff_ne_bot.mpr
      (ne_of_gt (lt_of_le_of_lt bot_le hxz)))
  rcases (Order.le_pred_of_lt hxz).eq_or_lt with he | hlt
  · exact ⟨z, he ▸ hc, le_rfl⟩
  · obtain ⟨y,hy,hyz⟩ := child_below_prefix U hlt
    exact ⟨y,hy,hyz.trans hc.le⟩
termination_by U.level z
decreasing_by exact U.level_lt hc.lt

/-- Agreement of the selected root and the first k boundary maps
determines the kth selected source level of the projection. No
agreement is imposed beyond that level. -/
theorem ofMaps_sourceLevel_of_prefix_agrees
    (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ j, O.FullExtensionMap B (L j+1) (strongGap L j))
    (hr : r.rootProduct.1 = strongRootProduct S L hs)
    (k : Nat)
    (hagree : ∀ j, j<k → ∀ a z,
      (O.strongBoundaryMap B S L hs j (strongGap L j)
        (strongGap_eq L hl j)).endpoint a = some z → (p j).image a = z)
    (i : Fin d) :
    ((ofMaps L hl r p).projection i).sourceLevel k = (S i).sourceLevel k := by
  rw [ofMaps_projection L hl r p]
  let P := fun j => (p j).map.paths B
  let W := O.selectedForestPaths B L hl r.rootProduct P
  change (W i).sourceLevel k = (S i).sourceLevel k
  induction k with
  | zero =>
    have hroot : (W i).root = (S i).root := congrArg (fun v => (v i).1) hr
    rw [(W i).sourceLevel_zero_eq_singleton,(S i).sourceLevel_zero_eq_singleton,hroot]
  | succ k ih =>
    have he := ih (fun j hj => hagree j (by omega))
    have shared (x : T i) (hx : x ∈ (W i).sourceLevel k) (y : T i) (hxy : x ⋖ y) :
        ∃ q : T i, q ∈ (W i).sourceLevel (k+1) ∧ q ∈ (S i).sourceLevel (k+1) ∧ y ≤ q := by
      let hy := ((T i).level_covBy hxy).trans (congrArg (· + 1) hx.2)
      let q := O.forestPathNode B (L k+1) (strongGap L k) (P k) i y hy
      refine ⟨q, ?_, ?_, ?_⟩
      · exact O.selectedForestPaths_next_mem B L hl r.rootProduct P i k x hx y hxy
      · have hx' : x ∈ (S i).sourceLevel k := he ▸ hx
        exact boundary_next_mem_of_agrees S L hs hl k (p k)
          (hagree k (Nat.lt_succ_self k)) i x hx' y hxy
      · exact (O.forestPathNode_spec B (L k+1) (strongGap L k) (P k) i y hy).choose_spec.1
    have child_below {x z : T i} (hxz : x ≤ z) (hlt : (T i).level x < (T i).level z) :
        ∃ y : T i, x ⋖ y ∧ y ≤ z := by
      exact child_below_prefix (T i) (lt_of_le_of_ne hxz (by
        intro h
        rw [h] at hlt
        exact (lt_irrefl _ hlt)))
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,hxl,hxz⟩ := (W i).predecessor_exists k z hz.1 hz.2
      obtain ⟨y,hxy,hyz⟩ := child_below hxz (by
        rw [hxl,hz.2]; exact (W i).levels_strictMono (Nat.lt_succ_self k))
      obtain ⟨q,hqW,hqS,hyq⟩ := shared x ⟨hx,hxl⟩ y hxy
      obtain ⟨w,hw,huniq⟩ := (W i).successor_unique k x hx hxl y hxy
      have heq : z = q := (huniq z ⟨hz.1,hz.2,hyz⟩).trans
        (huniq q ⟨hqW.1,hqW.2,hyq⟩).symm
      exact heq.symm ▸ hqS
    · intro hz
      obtain ⟨x,hx,hxl,hxz⟩ := (S i).predecessor_exists k z hz.1 hz.2
      obtain ⟨y,hxy,hyz⟩ := child_below hxz (by
        rw [hxl,hz.2]; exact (S i).levels_strictMono (Nat.lt_succ_self k))
      have hxW : x ∈ (W i).sourceLevel k := he.symm ▸ (show x ∈ (S i).sourceLevel k from ⟨hx,hxl⟩)
      obtain ⟨q,hqW,hqS,hyq⟩ := shared x hxW y hxy
      obtain ⟨w,hw,huniq⟩ := (S i).successor_unique k x hx hxl y hxy
      have heq : z = q := (huniq z ⟨hz.1,hz.2,hyz⟩).trans
        (huniq q ⟨hqS.1,hqS.2,hyq⟩).symm
      exact heq.symm ▸ hqW

/-- Finite agreement of root and boundaries gives equality of the
finite projected carrier. -/
theorem ofMaps_initialPart_of_prefix_agrees
    (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ j, O.FullExtensionMap B (L j+1) (strongGap L j))
    (hr : r.rootProduct.1 = strongRootProduct S L hs)
    (n : Nat)
    (hagree : ∀ j, j+1<n → ∀ a z,
      (O.strongBoundaryMap B S L hs j (strongGap L j)
        (strongGap_eq L hl j)).endpoint a = some z → (p j).image a = z)
    (i : Fin d) :
    ((ofMaps L hl r p).projection i).initialPart n = (S i).initialPart n := by
  ext x
  constructor
  · rintro ⟨hx,k,hk,hxl⟩
    have he := ofMaps_sourceLevel_of_prefix_agrees S L hs hl r p hr k
      (fun j hj => hagree j (by omega)) i
    have hx' : x ∈ (S i).sourceLevel k := he ▸
      (show x ∈ ((ofMaps L hl r p).projection i).sourceLevel k from ⟨hx,hxl⟩)
    exact ⟨hx'.1,k,hk,hx'.2⟩
  · rintro ⟨hx,k,hk,hxl⟩
    have he := ofMaps_sourceLevel_of_prefix_agrees S L hs hl r p hr k
      (fun j hj => hagree j (by omega)) i
    have hx' : x ∈ ((ofMaps L hl r p).projection i).sourceLevel k := he.symm ▸
      (show x ∈ (S i).sourceLevel k from ⟨hx,hxl⟩)
    exact ⟨hx'.1,k,hk,hx'.2⟩

end FullScheme

/-- The finite root and the finite list of boundary maps of an
ordinary synchronized vector strong subtree are boring. The
ordinary continuation is not required to be boring anywhere else. -/
def FinitePrefixBoring (O : OrderedForest T) (B : O.BoringSystem)
    (S : StrongVectorSubtree T) (n : Nat) : Prop :=
  (0<n → (O.rootTupleEndpoint B (O.productToRoot B
    (strongRootProduct S.coordinate S.levels S.synchronized))
    (O.productToRoot_follows B (strongRootProduct S.coordinate S.levels S.synchronized))).Boring B) ∧
  ∀ j, j+1<n → (O.strongBoundaryMap B S.coordinate S.levels S.synchronized j
    (strongGap S.levels j) (strongGap_eq S.levels S.levels_strictMono j)).Boring B

/-- Any finite boring prefix of an ordinary vector strong subtree
admits a boring infinite realization, preserving the finite
carrier exactly, by safe completion of its finite maps. -/
theorem finitePrefixBoring_realized
    (S : StrongVectorSubtree T) (n : Nat)
    (hS : O.FinitePrefixBoring B S n) :
    ∃ a : O.FiniteScheme B n, ∀ i, a.projectionCarrier i = (S.coordinate i).initialPart n := by
  by_cases hn : n=0
  · subst n
    exact ⟨FiniteScheme.empty,fun i => by simp [FiniteScheme.projectionCarrier]⟩
  let L := S.levels
  let hl := S.levels_strictMono
  let r : O.FullExtensionMap B 0 (L 0) := FullExtensionMap.ofRootProduct
    ⟨strongRootProduct S.coordinate L S.synchronized,
      (O.product_boring_iff_endpoint B _).2 (hS.1 (by omega))⟩
  let D := O.defaultStrongProduct B L hl
  let hd := O.defaultStrongProduct_boring B L hl
  let p (j : Nat) : O.FullExtensionMap B (L j+1) (strongGap L j) :=
    if h : j+1<n then FullExtensionMap.ofPartial _ (hS.2 j h)
    else FullScheme.liftBoundary D L (O.defaultStrongProduct_levels B L hl) hl hd j
  let f := FullScheme.ofMaps L hl r p
  refine ⟨f.approx n,fun i => ?_⟩
  rw [FiniteScheme.projectionCarrier_approx]
  apply FullScheme.ofMaps_initialPart_of_prefix_agrees S.coordinate L S.synchronized hl r p
  · exact congrArg Subtype.val (FullExtensionMap.rootProduct_ofRootProduct _)
  · intro j hj a z hz
    dsimp only [p]
    rw [dite_eq_left hj]
    exact FullExtensionMap.ofPartial_agrees _ (hS.2 j hj) a z hz

/-- The realized boring approximation subtype includes every finite
prefix satisfying just the finite boringness conditions. -/
theorem finitePrefixBoring_approx
    (S : StrongVectorSubtree T) (n : Nat) (hS : O.FinitePrefixBoring B S n) :
    ∃ a : O.BoringStrongApprox B n, a.val = vectorApprox n S := by
  obtain ⟨b,hb⟩ := finitePrefixBoring_realized S n hS
  refine ⟨O.strongProjectionApprox B S.dimension_pos b,?_⟩
  apply FiniteVectorApprox.ext_carriers
  exact hb

end OrderedForest
end BoringMilliken
