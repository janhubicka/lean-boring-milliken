import BoringMilliken.StrongBoundaryTuple
import BoringMilliken.StrongRootProduct
import BoringMilliken.ProductHomogeneousRestriction

/-! # Transferring homogeneous witnesses from boring strong products -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- Boringness of the root map and all subsequent boundary maps of a
synchronized strong product subtree. -/
structure BoringStrongProduct : Prop where
  root_boring :
    (O.rootTupleEndpoint B (O.productToRoot B (strongRootProduct S levels hs))
      (O.productToRoot_follows B (strongRootProduct S levels hs))).Boring B
  boundary_boring : ∀ n, let h := strongGap levels n
    let hh := strongGap_eq levels hlevels n
    (O.strongBoundaryMap B S levels hs n h hh).Boring B

theorem BoringStrongProduct.ambient_root_boring
    (hS : O.BoringStrongProduct B S levels hs hlevels) :
    (O.strongAmbientRootTuple B S levels hs hlevels).Boring :=
  (O.strongAmbientRootTuple_boring_iff_endpoint B S levels hs hlevels).2 hS.root_boring

variable
  (hroot : (O.strongAmbientRootTuple B S levels hs hlevels).Boring)
  (hbound : ∀ n, let h := strongGap levels n
    let hh := strongGap_eq levels hlevels n
    (O.strongBoundaryMap B S levels hs n h hh).Boring B)

/-- Regard a selected boring tuple as the same ambient boring tuple. -/
noncomputable def strongBoringRootTupleToAmbient (n : Nat)
    (x : (O.strongEvolution B S levels hs hlevels).BoringRootTuple n) :
    (O.toLevelEvolution B).BoringRootTuple (levels n) :=
  ⟨O.strongRootTupleToAmbient B S levels hs hlevels n x.1,
    O.strongRootTuple_ambient_boring_of_boring B S levels hs hlevels hroot hbound n x.1 x.2⟩

/-- Restrict any ambient boring-tuple colouring to the selected evolution. -/
noncomputable def strongSelectedRootColour {κ : Type u}
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (n : Nat) (x : (O.strongEvolution B S levels hs hlevels).BoringRootTuple n) : κ :=
  colour (levels n) (O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound n x)

/-- A homogeneous witness one selected level above its base transfers to
a homogeneous full boring ambient map one ambient level above that base. -/
theorem strongEvolution_transfer_homogeneous {κ : Type u}
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (m : Nat) (base : (O.strongEvolution B S levels hs hlevels).BoringRootTuple m)
    (c : κ)
    (hw : RootTuple.HasHomogeneous (O.strongEvolution B S levels hs hlevels)
      (O.strongEvolutionParentEdges B S levels hs hlevels) m base
      (O.strongSelectedRootColour B S levels hs hlevels hroot hbound colour) 1 c) :
    RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B) (levels m)
      (O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound m base) colour 1 c := by
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let G := O.toLevelEvolution B
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let e := O.selectedSublevel S levels m
  let baseA := O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound m base
  obtain ⟨h, Q, hQ, hhom⟩ := hw
  obtain ⟨R, hR, hRend⟩ := O.strongEvolution_fullLift_from_boundary B S levels hs hlevels hbound m Q h hQ
  let gap := strongGap levels m
  let off := strongOffset levels (m + 1) h
  refine ⟨gap + off, R, hR, ?_⟩
  intro y hy
  have hparent (a : Fin (E.width 0)) : (O.parentEdges B).parent (levels m) (y.1 (roots a)) =
      e.index (base.1 a) := by
    have h := hy (roots a)
    change (O.parentEdges B).parent (levels m) (y.1 (roots a)) =
      O.strongRootTupleToAmbient B S levels hs hlevels m base.1 (roots a) at h
    rw [O.strongRootTupleToAmbient_apply B S levels hs hlevels m base.1 a] at h
    exact h
  obtain ⟨v, hv, hzbor⟩ := O.strongBoundary_boring_successors B S levels hs hlevels m base.1 y hparent (hbound m)
  let z : E.BoringRootTuple (m + 1) := ⟨fun a => E.target m (base.1 a) (v a), hzbor⟩
  have hz : RootTuple.Extends E D base.1 z.1 := by
    intro a
    change D.parent m (E.target m (base.1 a) (v a)) = base.1 a
    exact D.parent_target m (base.1 a) (v a)
  have hc := hhom z hz
  have hlev : (levels m + 1) + (gap + off) = levels (m + 1 + h) := by
    have hgap := strongGap_eq levels hlevels m
    have hoff := strongOffset_level levels hlevels (m + 1) h
    omega
  let target := O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound
    (m + 1 + h) (RootTuple.image E z Q hQ)
  have himage : RootTuple.castBoringLevel hlev (RootTuple.image G y R hR) = target := by
    apply Subtype.ext
    funext b
    apply eq_of_heq
    have hcast := RootTuple.castLevel_apply_heq hlev (RootTuple.image G y R hR).1 b
    let a := roots.symm b
    have hr : roots a = b := roots.apply_symm_apply b
    have hends := hRend (base.1 a) (v a)
    rw [hv a, hr] at hends
    have he : HEq (R.node (y.1 b) (gap + off))
        (target.1 b) := by
      exact hends
    exact hcast.trans he
  change colour (levels (m + 1 + h)) target = c at hc
  change colour ((levels m + 1) + (gap + off)) (RootTuple.image G y R hR) = c
  rw [← RootTuple.colour_cast G colour hlev (RootTuple.image G y R hR), himage]
  exact hc

/-- The same transfer, expressed with actual boring product tuples and a
full ambient endpoint map. -/
theorem strongEvolution_transfer_product_homogeneous {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (m : Nat) (base : (O.strongEvolution B S levels hs hlevels).BoringRootTuple m)
    (c : κ)
    (hw : RootTuple.HasHomogeneous (O.strongEvolution B S levels hs hlevels)
      (O.strongEvolutionParentEdges B S levels hs hlevels) m base
      (O.strongSelectedRootColour B S levels hs hlevels hroot hbound
        (O.productColourToRoots B colour)) 1 c) :
    let b := O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound m base
    O.ProductEndpointHasHomogeneous B (levels m) ((O.boringProductRootEquiv B (levels m)).symm b)
      colour 1 c := by
  let b := O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound m base
  let v := (O.boringProductRootEquiv B (levels m)).symm b
  have hv : O.boringProductRootEquiv B (levels m) v = b :=
    (O.boringProductRootEquiv B (levels m)).apply_symm_apply b
  apply (O.productEndpointHasHomogeneous_iff_root B (levels m) v colour 1 c).2
  apply (O.endpointHasHomogeneous_iff B (levels m) _ (O.productColourToRoots B colour) 1 c).2
  rw [hv]
  exact O.strongEvolution_transfer_homogeneous B S levels hs hlevels hroot hbound
    (O.productColourToRoots B colour) m base c hw

omit hroot hbound in
/-- The product-colour transfer for a boring synchronized strong product,
with its root and boundary hypotheses packaged as in the manuscript. -/
theorem strongEvolution_transfer_of_boringProduct {κ : Type u}
    (hS : O.BoringStrongProduct B S levels hs hlevels)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (m : Nat) (base : (O.strongEvolution B S levels hs hlevels).BoringRootTuple m)
    (c : κ)
    (hw : RootTuple.HasHomogeneous (O.strongEvolution B S levels hs hlevels)
      (O.strongEvolutionParentEdges B S levels hs hlevels) m base
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour)) 1 c) :
    let b := O.strongBoringRootTupleToAmbient B S levels hs hlevels
      hS.ambient_root_boring hS.boundary_boring m base
    O.ProductEndpointHasHomogeneous B (levels m) ((O.boringProductRootEquiv B (levels m)).symm b)
      colour 1 c :=
  O.strongEvolution_transfer_product_homogeneous B S levels hs hlevels
    hS.ambient_root_boring hS.boundary_boring colour m base c hw

end OrderedForest
end BoringMilliken
