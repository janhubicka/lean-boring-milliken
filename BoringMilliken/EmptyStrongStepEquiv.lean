import BoringMilliken.StrongApproximationDensity

/-! # Exact parameterization of the empty-prefix extensions -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
set_option quotPrecheck false

/-- The extension of the empty prefix at level k is an actual
one-level boring strong approximation. -/
def StrongRootApproxAt (k : ℕ) :=
  {a : O.BoringStrongApprox B 1 // ∃ U : O.BoringStrongPoint B,
    U.val.levels 0 = k ∧ U.approx 1 = a}

/-- The root tuple is read from the one-level finite carrier. -/
def StrongRootReads (k : ℕ) (a : O.StrongRootApproxAt B k)
    (w : (goodForest (O.singletonEdges B)).ProductLevel k) : Prop :=
  ∀ i, (w i).val.val ∈ a.val.val.carriers i

/-- Every boring root product is realized by a boring strong product,
using arbitrary consecutive identity maps above its root. -/
theorem boringRoot_realize (hd : 0<d) (k : ℕ) (v : O.BoringProductTuple B k) :
    ∃ U : O.BoringStrongPoint B, U.val.levels 0 = k ∧
      ∀ i, (U.val.coordinate i).root = (v.1 i).1 := by
  let L : ℕ → ℕ := fun j => k+j
  have hL : StrictMono L := by
    intro a b hab
    dsimp [L]
    omega
  have h0 : k = L 0 := (Nat.add_zero k).symm
  let v' : O.BoringProductTuple B (L 0) := h0 ▸ v
  let R := FullExtensionMap.ofRootProduct v'
  let P (j : ℕ) : O.FullExtensionMap B (L j+1) (strongGap L j) :=
    (show 0 = strongGap L j by
      have hh := strongGap_eq L hL j
      change k+j+1+strongGap L j = k+(j+1) at hh
      omega) ▸ FullExtensionMap.identity (L j+1)
  let f := FullScheme.ofMaps L hL R P
  refine ⟨O.strongProjectionPoint B hd f,?_,?_⟩
  · exact (congrFun (FullScheme.ofMaps_levels L hL R P) 0).trans (Nat.add_zero k)
  · intro i
    change (f.projection i).root = (v.1 i).1
    rw [FullScheme.ofMaps_projection L hL R P]
    change (R.rootProduct.1 i).1 = (v.1 i).1
    rw [FullExtensionMap.rootProduct_ofRootProduct]

private theorem initialPart_one (U : StrongVectorSubtree T) (i : Fin d) :
    (U.coordinate i).initialPart 1 = {(U.coordinate i).root} := by
  rw [show (1:ℕ) = 0+1 by rfl,StrongSubtree.initialPart_succ,
    StrongSubtree.initialPart_zero,(U.coordinate i).sourceLevel_zero_eq_singleton]
  exact Set.empty_union _

/-- Every good root tuple realizes a one-level finite approximation. -/
theorem strongRootReads_exists_approx (hd : 0<d) (hI : ∀ j, (B j).Independent) (k : ℕ)
    (w : (goodForest (O.singletonEdges B)).ProductLevel k) :
    ∃ a : O.StrongRootApproxAt B k, O.StrongRootReads B k a w := by
  let v := O.goodProductEquiv B hI k w
  obtain ⟨U,hlev,hroot⟩ := O.boringRoot_realize B hd k v
  refine ⟨⟨U.approx 1,U,hlev,rfl⟩,?_⟩
  intro i
  change (w i).val.val ∈ (U.val.coordinate i).initialPart 1
  rw [initialPart_one,hroot]
  rfl

/-- Every one-level boring approximation is a good root tuple. -/
theorem strongRootReads_exists_tuple (hI : ∀ j, (B j).Independent) (k : ℕ)
    (a : O.StrongRootApproxAt B k) :
    ∃ w : (goodForest (O.singletonEdges B)).ProductLevel k, O.StrongRootReads B k a w := by
  obtain ⟨U,hlev,hU⟩ := a.property
  let v0 : O.BoringProductTuple B (U.val.levels 0) :=
    ⟨strongRootProduct U.val.coordinate U.val.levels U.val.synchronized,
      (O.product_boring_iff_endpoint B _).2 U.property.root_boring⟩
  let v : O.BoringProductTuple B k := hlev ▸ v0
  let e := O.goodProductEquiv B hI k
  let w := e.symm v
  refine ⟨w,?_⟩
  intro i
  have he (s t : ℕ) (eh : s=t) (u : O.BoringProductTuple B s) :
      (((eh ▸ u : O.BoringProductTuple B t).1 i).1) = (u.1 i).1 := by
    cases eh
    rfl
  have hroot : (w i).val.val = (U.val.coordinate i).root :=
    (congrArg (fun x : O.BoringProductTuple B k => (x.val i).val) (e.apply_symm_apply v)).trans
      (he (U.val.levels 0) k hlev v0)
  rw [← hU]
  change (w i).val.val ∈ (U.val.coordinate i).initialPart 1
  rw [initialPart_one,hroot]
  rfl

theorem strongRootReads_tuple_unique (k : ℕ) (a : O.StrongRootApproxAt B k)
    (u v : (goodForest (O.singletonEdges B)).ProductLevel k)
    (hu : O.StrongRootReads B k a u) (hv : O.StrongRootReads B k a v) : u=v := by
  obtain ⟨U,_,hU⟩ := a.property
  funext i
  apply Subtype.ext
  apply Subtype.ext
  have hu' := hu i
  have hv' := hv i
  rw [← hU] at hu' hv'
  change (u i).val.val ∈ (U.val.coordinate i).initialPart 1 at hu'
  change (v i).val.val ∈ (U.val.coordinate i).initialPart 1 at hv'
  rw [initialPart_one] at hu' hv'
  exact hu'.trans hv'.symm

theorem strongRootReads_approx_unique (k : ℕ) (a b : O.StrongRootApproxAt B k)
    (w : (goodForest (O.singletonEdges B)).ProductLevel k)
    (ha : O.StrongRootReads B k a w) (hb : O.StrongRootReads B k b w) : a=b := by
  obtain ⟨U,_,hU⟩ := a.property
  obtain ⟨V,_,hV⟩ := b.property
  apply Subtype.ext
  rw [← hU,← hV]
  apply Subtype.ext
  apply FiniteVectorApprox.ext_carriers
  intro i
  change (U.val.coordinate i).initialPart 1 = (V.val.coordinate i).initialPart 1
  rw [initialPart_one,initialPart_one]
  have ha' := ha i
  have hb' := hb i
  rw [← hU] at ha'
  rw [← hV] at hb'
  change (w i).val.val ∈ (U.val.coordinate i).initialPart 1 at ha'
  change (w i).val.val ∈ (V.val.coordinate i).initialPart 1 at hb'
  rw [initialPart_one] at ha' hb'
  exact congrArg (fun x => ({x} : Set (T i))) (ha'.symm.trans hb')

/-- The exact tuple parameterization of one-level extensions of the
empty prefix, with no infinite realization stored. -/
noncomputable def strongRootEquiv (hd : 0<d) (hI : ∀ j, (B j).Independent) (k : ℕ) :
    (goodForest (O.singletonEdges B)).ProductLevel k ≃ O.StrongRootApproxAt B k where
  toFun w := Classical.choose (O.strongRootReads_exists_approx B hd hI k w)
  invFun a := Classical.choose (O.strongRootReads_exists_tuple B hI k a)
  left_inv w := O.strongRootReads_tuple_unique B k _ _ _
    (Classical.choose_spec (O.strongRootReads_exists_tuple B hI k _))
    (Classical.choose_spec (O.strongRootReads_exists_approx B hd hI k w))
  right_inv a := O.strongRootReads_approx_unique B k _ _ _
    (Classical.choose_spec (O.strongRootReads_exists_approx B hd hI k _))
    (Classical.choose_spec (O.strongRootReads_exists_tuple B hI k a))

end OrderedForest
end BoringMilliken
