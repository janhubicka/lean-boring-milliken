import BoringMilliken.RootSetDensityGraft
import BoringMilliken.FreeConeRestriction

/-! # Exact endpoint-map tuples on arbitrary selected cones

Every jointly boring partial extension map gives an actual boring product
tuple on the cones based at its domain, preserving exactly the endpoints.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))
set_option quotPrecheck false
local notation "F" => (O.shiftedEdges B s).rootSetFreeCones X
local notation "M" => O.rootSetConeModel B s X

private theorem enum_cast_heq {q : ℕ} {Y : Forest q} (A : OrderedForest Y)
    {k l : ℕ} (he : k = l) (x : Y.Level k) :
    HEq ((A.enum k).symm x) ((A.enum l).symm (he ▸ x)) := by
  cases he
  rfl

private theorem level_cast_mk {q : ℕ} {Y : Forest q} {k l : ℕ} (he : k=l)
    (i : Fin q) (x : Y i) (hx : (Y i).level x = k) :
    (he ▸ (⟨i,⟨x,hx⟩⟩ : Y.Level k) : Y.Level l) = ⟨i,⟨x,hx.trans he⟩⟩ := by
  cases he
  rfl

/-- The selected root indices at height zero are precisely the specified
root set. -/
theorem rootSetFree_root_mem (a : Fin ((F).width 0)) :
    ((F).index 0).index a ∈ X := by
  exact (O.shiftedEdges B s).rootSetIndex_root X 0 a

theorem rootSetFree_root_surjective (a : Fin (O.width s)) (ha : a ∈ X) :
    ∃ b : Fin ((F).width 0), ((F).index 0).index b = a := by
  exact (OrderedSublevel.mem_range_ofFinset ((O.shiftedEdges B s).rootSetNodes X 0) a).2
    (((O.shiftedEdges B s).mem_rootSetNodes X 0 a).2 ha)

/-- Read the actual product node at each selected root, using the
ordered free endpoint index. -/
theorem rootSetProduct_endpoint (k : ℕ)
    (v : (M).ordered.BoringProductTuple (M).boringSystem k) (i : Fin X.card) :
    O.rootSetConeValue s X k
      ⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add k)⟩⟩ =
    O.enum (s+k) (((F).index k).index
      (((M).boringProductEquiv k v).1 ((M).ordered.rootIndexEquiv.symm i))) := by
  let node : (M).forest.Level (0+k) := ⟨i,v.1 i⟩
  let nodek : (M).forest.Level k := (Nat.zero_add k) ▸ node
  have he : (((M).boringProductEquiv k v).1 ((M).ordered.rootIndexEquiv.symm i)) =
      ((M).enum k).symm nodek :=
    eq_of_heq (((M).boringProductEquiv_component k v i).trans
      (enum_cast_heq (M).ordered (Nat.zero_add k) node))
  rw [he]
  have hv := O.rootSetConeEnum_ambient B s X k (((M).enum k).symm nodek)
  change O.rootSetConeValue s X k ((M).enum k (((M).enum k).symm nodek)) = _ at hv
  rw [Equiv.apply_symm_apply] at hv
  have hn : nodek = (⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add k)⟩⟩ : (M).forest.Level k) :=
    level_cast_mk (Nat.zero_add k) i (v.1 i).1 (v.1 i).2
  exact (congrArg (O.rootSetConeValue s X k) hn.symm).trans hv

/-- Restrict the full safe completion of a boring endpoint map to the
actual cone forest and pull it back to a product of actual nodes. -/
theorem rootSetEndpoint_product (k : ℕ) (R : O.EndpointMap s k) (hR : R.Boring B)
    (hX : ∀ a ∈ X, R.active a) :
    ∃ v : (M).ordered.BoringProductTuple (M).boringSystem k,
      ∀ i : Fin X.card,
        R.endpoint (((F).index 0).index ((M).ordered.rootIndexEquiv.symm i)) =
          some ((O.enum (s+k)).symm (O.rootSetConeValue s X k
            ⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add k)⟩⟩)) := by
  let E := (O.toLevelEvolution B).tail s
  let P := E.completedPaths ((R.paths B).induced R.active)
  let U := (F).restrictPaths P
  let w : (F).unconditionedEvolution.BoringRootTuple k :=
    ⟨fun a => U.node a k,U,fun _ => rfl,(F).restrictPaths_boring P k (R.complete_boring B hR)⟩
  let v := ((M).boringProductEquiv k).symm w
  refine ⟨v,?_⟩
  intro i
  let a := (M).ordered.rootIndexEquiv.symm i
  let b := ((F).index 0).index a
  have ha := hX b (O.rootSetFree_root_mem B s X a)
  obtain ⟨z,hz⟩ : ∃ z, R.endpoint b = some z := by
    cases he : R.endpoint b with
    | none => exact False.elim (ha he)
    | some z => exact ⟨z,rfl⟩
  have hv := O.rootSetProduct_endpoint B s X k v i
  change O.rootSetConeValue s X k _ = O.enum (s+k) (((F).index k).index (((M).boringProductEquiv k v).1 a)) at hv
  rw [Equiv.apply_symm_apply] at hv
  have hp : ((F).index k).index (w.1 a) = R.complete B b := (F).restrictNode_index P a k
  rw [hp,R.complete_agrees B b z hz] at hv
  rw [hv,Equiv.symm_apply_apply]
  exact hz

/-- Under independence the endpoint tuple is a genuine tuple of the
pruned good cone forest, with the original endpoints unchanged. -/
theorem rootSetEndpoint_good (hI : ∀ j, (B j).Independent) (k : ℕ)
    (R : O.EndpointMap s k) (hR : R.Boring B) (hX : ∀ a ∈ X, R.active a) :
    ∃ w : (goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel k,
      ∀ i : Fin X.card,
        R.endpoint (((F).index 0).index ((M).ordered.rootIndexEquiv.symm i)) =
          some ((O.enum (s+k)).symm (O.rootSetGoodValue B s X k w i)) := by
  obtain ⟨v,hv⟩ := O.rootSetEndpoint_product B s X k R hR hX
  let e := (M).ordered.goodProductEquiv (M).boringSystem (O.rootSetConeModel_independent B s X hI) k
  refine ⟨e.symm v,?_⟩
  intro i
  have he := e.apply_symm_apply v
  have hc : O.rootSetGoodValue B s X k (e.symm v) i =
      O.rootSetConeValue s X k ⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add k)⟩⟩ := by
    rw [← he]
    rfl
  rw [hc]
  exact hv i

/-- If the selected roots are exactly the domain, the good tuple has
precisely the whole image of the original endpoint map. -/
theorem rootSetEndpoint_good_image (hI : ∀ j, (B j).Independent) (k : ℕ)
    (R : O.EndpointMap s k) (hR : R.Boring B) (hX : ∀ a, R.active a ↔ a ∈ X) :
    ∃ w : (goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel k,
      ∀ z : Fin (O.width (s+k)), (∃ a, R.endpoint a = some z) ↔
        ∃ i : Fin X.card, O.rootSetGoodValue B s X k w i = O.enum (s+k) z := by
  obtain ⟨w,hw⟩ := O.rootSetEndpoint_good B s X hI k R hR (fun a ha => (hX a).2 ha)
  refine ⟨w,?_⟩
  intro z
  constructor
  · rintro ⟨a,ha⟩
    have ha' : R.active a := by
      intro hn
      rw [ha] at hn
      cases hn
    obtain ⟨b,hb⟩ := O.rootSetFree_root_surjective B s X a ((hX a).1 ha')
    let i := (M).ordered.rootIndexEquiv b
    have hi : (M).ordered.rootIndexEquiv.symm i = b :=
      (M).ordered.rootIndexEquiv.symm_apply_apply b
    have he := hw i
    rw [hi,hb,ha] at he
    refine ⟨i,?_⟩
    exact ((O.enum (s+k)).apply_symm_apply _).symm.trans
      (congrArg (O.enum (s+k)) (Option.some.inj he).symm)
  · rintro ⟨i,hi⟩
    refine ⟨((F).index 0).index ((M).ordered.rootIndexEquiv.symm i),?_⟩
    have he := hw i
    rw [hi,Equiv.symm_apply_apply] at he
    exact he


end OrderedForest
end BoringMilliken
