import BoringMilliken.BoringHalpernLauchli
import BoringMilliken.StrongCompositionBoundaryGeometry
import BoringMilliken.SelectedForestStableAt

/-! # Halpern--Läuchli relative to a boring strong product

Apply the global theorem in the actual selected forest, then compose the
two strong products. The colour pullback and the joint boring boundary
conditions are explicit. -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem cast_boring_tuple_apply {E F : LevelEvolution} (h : E = F)
    (m : Nat) (x : (E).BoringRootTuple m)
    (a : Fin ((E).width 0)) (b : Fin (F.width 0)) (hab : HEq a b) :
    HEq (((Equiv.cast (congrArg (fun G : LevelEvolution => G.BoringRootTuple m) h)) x).1 b)
      (x.1 a) := by
  cases h
  cases hab
  rfl

/-- The actual root-indexed node is precisely the corresponding
coordinate of the product tuple, on the unshifted level. -/
theorem boringProductRootEquiv_enum (h : Nat) (v : O.BoringProductTuple B h) (i : Fin d) :
    O.enum h ((O.boringProductRootEquiv B h v).1 (O.rootIndexEquiv.symm i)) =
      (⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add h)⟩⟩ : T.Level h) := by
  have he := O.boringProductRootEquiv_component B h v i
  have aux {s t : Nat} (e : s=t) (a : Fin (O.width s)) (b : Fin (O.width t))
      (hab : HEq a b) : HEq (O.enum s a) (O.enum t b) := by
    cases e
    cases hab
    rfl
  have hn := (aux (Nat.zero_add h).symm _ _ he).trans
    (heq_of_eq ((O.enum (0+h)).apply_symm_apply ⟨i,v.1 i⟩))
  have aux' {s t : Nat} (e : s=t) (i : Fin d) (x : T i) (hx : (T i).level x = s) :
      HEq (⟨i,⟨x,hx⟩⟩ : T.Level s) (⟨i,⟨x,hx.trans e⟩⟩ : T.Level t) := by
    cases e
    rfl
  have hh := aux' (Nat.zero_add h) i (v.1 i).1 (v.1 i).2
  exact eq_of_heq (hn.trans hh)

variable (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)

local notation "A" => O.selectedStrongOrdered B S L hs hl
local notation "D" => O.selectedStrongBoringSystem B S L hs hl
local notation "E" => O.strongEvolution B S L hs hl

/-- The root-coordinate bijection of the selected actual forest is the
original selected evolution's coordinate bijection. -/
theorem selectedForest_rootCoord (a : Fin ((A).width 0)) :
    (A).rootIndexEquiv a = O.strongRootCoord S L a := by
  have he := congrArg Sigma.fst (O.selectedStrongEnum_ambient S L hs 0 a)
  exact he

/-- Actual selected-forest relabelling leaves the tuple indices unchanged. -/
theorem selectedForestBoringTupleEquiv_apply (m : Nat) (x : (E).BoringRootTuple m)
    (a : Fin ((E).width 0)) :
    ((O.selectedForestBoringTupleEquiv B S L hs hl m) x).1 a = x.1 a := by
  let e := fun k i => O.selectedForestChildEquiv B S L hs hl k i
  let C := fun k i => (A).Child k i
  let y := RootTuple.relabelEquiv E C e m x
  have he := cast_boring_tuple_apply (O.selectedStrongEvolution_eq_relabel B S L hs hl).symm
    m y a a HEq.rfl
  exact eq_of_heq he

variable (hS : O.BoringStrongProduct B S L hs hl)

/-- Lift an actual boring product tuple in the selected forest to an
ambient boring product tuple at the corresponding original level. -/
noncomputable def selectedProductLift (m : Nat) (v : (A).BoringProductTuple D m) :
    O.BoringProductTuple B (L m) :=
  (O.boringProductRootEquiv B (L m)).symm
    (O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring m
      ((O.selectedForestBoringTupleEquiv B S L hs hl m).symm ((A).boringProductRootEquiv D m v)))

/-- The tuple lift keeps the underlying ambient node in every coordinate. -/
theorem selectedProductLift_value (m : Nat) (v : (A).BoringProductTuple D m) (i : Fin d) :
    ((O.selectedProductLift B S L hs hl hS m v).1 i).1 =
      StrongComposition.value (S i) (v.1 i).1 := by
  let a := (A).rootIndexEquiv.symm i
  let x := (O.selectedForestBoringTupleEquiv B S L hs hl m).symm ((A).boringProductRootEquiv D m v)
  let y := O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring m x
  let w := O.selectedProductLift B S L hs hl hS m v
  have ha := O.selectedForest_rootCoord B S L hs hl a
  have hai : O.strongRootToAmbient S L hs B hl a = O.rootIndexEquiv.symm i := by
    apply O.rootIndexEquiv.injective
    exact (O.strongRootToAmbient_coord S L hs B hl a).trans
      (ha.symm.trans (((A).rootIndexEquiv.apply_symm_apply i).trans
        (O.rootIndexEquiv.apply_symm_apply i).symm))
  have hx : (O.selectedForestBoringTupleEquiv B S L hs hl m) x = (A).boringProductRootEquiv D m v :=
    (O.selectedForestBoringTupleEquiv B S L hs hl m).apply_symm_apply _
  have hxval := O.selectedForestBoringTupleEquiv_apply B S L hs hl m x a
  rw [hx] at hxval
  have hv := (A).boringProductRootEquiv_enum D m v i
  change (A).enum m (((A).boringProductRootEquiv D m v).1 a) = _ at hv
  rw [hxval] at hv
  have hw := O.boringProductRootEquiv_enum B (L m) w i
  have hy : O.boringProductRootEquiv B (L m) w = y :=
    (O.boringProductRootEquiv B (L m)).apply_symm_apply _
  rw [hy,← hai] at hw
  change O.enum (L m) (O.strongRootTupleToAmbient B S L hs hl m x.1
    (O.strongRootToAmbient S L hs B hl a)) = _ at hw
  have hw' := (congrArg (O.enum (L m))
    (O.strongRootTupleToAmbient_apply B S L hs hl m x.1 a)).symm.trans hw
  have hgeom := O.selectedStrongEnum_ambient S L hs m (x.1 a)
  change ((T.selectedStrongLevelEquiv S L hs m) ((A).enum m (x.1 a))).1 = _ at hgeom
  have hgeom' := congrArg (fun t => ((T.selectedStrongLevelEquiv S L hs m) t).1) hv
  have hnode := hw'.symm.trans (hgeom.symm.trans hgeom')
  -- The selected-tree embedding is just the underlying original node.
  have he : (⟨i,⟨(w.1 i).1,(w.1 i).2.trans (Nat.zero_add (L m))⟩⟩ : T.Level (L m)) =
      ⟨i,⟨StrongComposition.value (S i) (v.1 i).1,
        (StrongComposition.value_level (S i) (v.1 i).1).trans
          (congrArg (S i).levels ((v.1 i).2.trans (Nat.zero_add m)) |>.trans (congrFun (hs i) m))⟩⟩ := hnode
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)

/-- Every ambient boring tuple contained in this strong product has a
preimage in its actual selected forest. -/
theorem selectedProductLift_surjective (m : Nat) (v : O.BoringProductTuple B (L m))
    (hv : ∀ i, (v.1 i).1 ∈ (S i).carrier) :
    ∃ w : (A).BoringProductTuple D m, O.selectedProductLift B S L hs hl hS m w = v := by
  let y := O.boringProductRootEquiv B (L m) v
  obtain ⟨x,hx⟩ := O.selectedBoringTuple_surjective B S L hs hl
    hS.ambient_root_boring hS.boundary_boring m y (O.selectedProduct_indices B S L m v hv)
  let w := ((A).boringProductRootEquiv D m).symm ((O.selectedForestBoringTupleEquiv B S L hs hl m) x)
  refine ⟨w,?_⟩
  apply (O.boringProductRootEquiv B (L m)).injective
  change (O.boringProductRootEquiv B (L m)) ((O.boringProductRootEquiv B (L m)).symm
    (O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring m
      ((O.selectedForestBoringTupleEquiv B S L hs hl m).symm ((A).boringProductRootEquiv D m w)))) = y
  rw [Equiv.apply_symm_apply]
  change O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring m
    ((O.selectedForestBoringTupleEquiv B S L hs hl m).symm ((A).boringProductRootEquiv D m
      (((A).boringProductRootEquiv D m).symm ((O.selectedForestBoringTupleEquiv B S L hs hl m) x)))) = y
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  exact hx

include hS in
/-- Relative boring HL: homogenize a colouring on a specified boring
strong product, without leaving that product. -/
theorem productStrong_relative {κ : Type u} [Fintype κ] (hd : 0<d)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    ∃ (K : Nat → Nat) (hk : StrictMono K) (U : ∀ i, StrongSubtree (T i))
      (hu : ∀ i, (U i).levels = K), O.BoringStrongProduct B U K hu hk ∧
        (∀ i, (U i).carrier ⊆ (S i).carrier) ∧
        ∃ c, ∀ n (v : O.BoringProductTuple B (K n)),
          (∀ i, (v.1 i).1 ∈ (U i).carrier) → colour (K n) v = c := by
  let χ : (m : Nat) → (A).BoringProductTuple D m → κ :=
    fun m v => colour (L m) (O.selectedProductLift B S L hs hl hS m v)
  have hHL : ProductStrongStatement d κ := by
    cases d with
    | zero => omega
    | succ k => exact productStrong_positive k κ
  obtain ⟨K,hK,Q,hQlevels,hQ,c,hmono⟩ := hHL (T.selectedStrongForest S) A D χ
  let U := fun i => StrongComposition.compose (S i) (Q i)
  have hu : ∀ i, (U i).levels = L ∘ K := by
    intro i
    change (S i).levels ∘ (Q i).levels = L ∘ K
    rw [hs i,hQlevels i]
  have hsub : ∀ i, (U i).carrier ⊆ (S i).carrier :=
    fun i => StrongComposition.compose_subset (S i) (Q i)
  have hU : O.BoringStrongProduct B U (L ∘ K) hu (hl.comp hK) := by
    constructor
    · let v : (A).BoringProductTuple D (K 0) := ⟨strongRootProduct Q K hQlevels,
        ((A).product_boring_iff_endpoint D _).2 hQ.root_boring⟩
      let w := O.selectedProductLift B S L hs hl hS (K 0) v
      have hw : w.1 = strongRootProduct U (L ∘ K) hu := by
        funext i
        apply Subtype.ext
        exact O.selectedProductLift_value B S L hs hl hS (K 0) v i
      exact (O.product_boring_iff_endpoint B _).1 (hw ▸ w.2)
    · intro n
      exact O.composeStrong_boundary_boring B S L hs hl Q K hQlevels hK
        hS.boundary_boring hQ.boundary_boring n
  refine ⟨L ∘ K,hl.comp hK,U,hu,hU,hsub,c,?_⟩
  intro n v hv
  obtain ⟨w,hw⟩ := O.selectedProductLift_surjective B S L hs hl hS (K n) v
    (fun i => hsub i (hv i))
  have hwmem (i : Fin d) : (w.1 i).1 ∈ (Q i).carrier := by
    have hh := hv i
    rw [← hw] at hh
    have hval := O.selectedProductLift_value B S L hs hl hS (K n) w i
    rw [hval] at hh
    obtain ⟨x,hx,he⟩ := hh
    exact (StrongComposition.value_injective (S i) he) ▸ hx
  have hc := hmono n w hwmem
  change colour (L (K n)) (O.selectedProductLift B S L hs hl hS (K n) w) = c at hc
  rw [hw] at hc
  exact hc

end OrderedForest
end BoringMilliken
