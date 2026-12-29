import BoringMilliken.RootSetEndpointTuples
import BoringMilliken.FreeConeCompletion
import BoringMilliken.ForestHomogeneousRestriction

/-! # The converse: a good cone tuple is a jointly boring endpoint map -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))
set_option quotPrecheck false
local notation "F" => (O.shiftedEdges B s).rootSetFreeCones X
local notation "M" => O.rootSetConeModel B s X

private theorem cast_boring_apply {E G : LevelEvolution} (h : E=G) (k : ℕ)
    (v : E.BoringRootTuple k) (a : Fin (E.width 0)) (b : Fin (G.width 0)) (hab : HEq a b) :
    HEq ((Equiv.cast (congrArg (fun H => H.BoringRootTuple k) h) v).1 b) (v.1 a) := by
  cases h
  cases hab
  rfl

private theorem cast_path_boring {E G : LevelEvolution} (h : E=G) (P : E.PathFamily)
    (k : ℕ) (hp : P.Boring (fun _ => True) k) :
    ((congrArg (fun H : LevelEvolution => H.PathFamily) h) ▸ P).Boring (fun _ => True) k := by
  cases h
  exact hp

private theorem cast_path_node {E G : LevelEvolution} (h : E=G) (P : E.PathFamily)
    (a : Fin (E.width 0)) (b : Fin (G.width 0)) (hab : HEq a b) (k : ℕ) :
    HEq (((congrArg (fun H : LevelEvolution => H.PathFamily) h) ▸ P).node b k) (P.node a k) := by
  cases h
  cases hab
  rfl

private theorem free_index_heq {E : LevelEvolution} (D : E.FreeConeSelection)
    {k l : ℕ} (h : k=l) (a : Fin (D.width k)) (b : Fin (D.width l)) (hab : HEq a b) :
    HEq ((D.index k).index a) ((D.index l).index b) := by
  cases h
  cases hab
  rfl

/-- Every boring cone product gives a boring map with exactly the selected
root set as its domain and the required endpoint in every cone. -/
theorem rootSetProduct_map (k : ℕ) (v : (M).ordered.BoringProductTuple (M).boringSystem k) :
    ∃ R : O.EndpointMap s k, R.Boring B ∧ (∀ a, R.active a ↔ a ∈ X) ∧
      ∀ i : Fin X.card,
        R.endpoint (((F).index 0).index ((M).ordered.rootIndexEquiv.symm i)) =
          some ((O.enum (s+k)).symm (O.rootSetConeValue s X k
            ⟨i,⟨(v.1 i).1,(v.1 i).2.trans (Nat.zero_add k)⟩⟩)) := by
  classical
  let E := (O.toLevelEvolution B).tail s
  let H := (F).unconditionedEvolution
  let x := (M).boringProductEquiv k v
  let x0 : (H.tail 0).BoringRootTuple k :=
    Equiv.cast (congrArg (fun G => G.BoringRootTuple k) H.tail_zero.symm) x
  let P := Classical.choose x0.2
  let Q := (F).completedFreePaths 0 P (fun _ => True)
  let Q' : E.PathFamily := (congrArg (fun G => G.PathFamily) E.tail_zero) ▸ Q
  have hp := (Classical.choose_spec x0.2).2
  have hQ : Q.Boring (fun _ => True) k := (F).completedFreePaths_boring 0 P (fun _ => True) k hp
  have hQ' : Q'.Boring (fun _ => True) k := cast_path_boring E.tail_zero Q k hQ
  let R0 := O.fullEndpointOfPaths B s k Q'
  let R := R0.restrict (fun a => a ∈ X)
  have hR0 : R0.Boring B := (O.fullEndpointOfPaths_boring_iff B s k Q').2 hQ'
  have hR : R.Boring B := R0.restrict_boring B (fun a => a ∈ X) hR0
  refine ⟨R,hR,?_,?_⟩
  · intro a
    by_cases ha : a ∈ X <;> simp [R,R0,EndpointMap.active,EndpointMap.restrict,fullEndpointOfPaths,ha]
  · intro i
    let a := (M).ordered.rootIndexEquiv.symm i
    let b := ((F).index 0).index a
    have hb : b ∈ X := O.rootSetFree_root_mem B s X a
    change (ite (b ∈ X) (some (Q'.node b k)) none) = _
    rw [if_pos hb]
    have hnode : HEq (Q'.node b k) (Q.node b k) :=
      cast_path_node E.tail_zero Q b b HEq.rfl k
    have hsel := (F).completedFreePaths_selected 0 P (fun _ => True) a trivial k k (le_refl _)
    have hP := (Classical.choose_spec x0.2).1 a
    have hval : HEq (x0.1 a) (x.1 a) := cast_boring_apply H.tail_zero.symm k x a a HEq.rfl
    have hindex := free_index_heq (F) (Nat.zero_add k) (P.node a k) (x.1 a)
      ((heq_of_eq hP).trans hval)
    have hend : Q'.node b k = ((F).index k).index (x.1 a) :=
      eq_of_heq (hnode.trans ((heq_of_eq hsel).trans hindex))
    have hv := O.rootSetProduct_endpoint B s X k v i
    change O.rootSetConeValue s X k _ = O.enum (s+k) (((F).index k).index (x.1 a)) at hv
    rw [hv]
    exact congrArg some (hend.trans ((O.enum (s+k)).symm_apply_apply _).symm)

/-- Every good cone tuple is realized by a boring map with exactly the
specified domain and exactly the tuple's complete set of endpoints. -/
theorem rootSetGood_map (hI : ∀ j, (B j).Independent) (k : ℕ)
    (w : (goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel k) :
    ∃ R : O.EndpointMap s k, R.Boring B ∧ (∀ a, R.active a ↔ a ∈ X) ∧
      ∀ z : Fin (O.width (s+k)), (∃ a, R.endpoint a = some z) ↔
        ∃ i : Fin X.card, O.rootSetGoodValue B s X k w i = O.enum (s+k) z := by
  let v := (M).ordered.goodProductEquiv (M).boringSystem (O.rootSetConeModel_independent B s X hI) k w
  obtain ⟨R,hR,hX,hv⟩ := O.rootSetProduct_map B s X k v
  refine ⟨R,hR,hX,?_⟩
  have hw (i : Fin X.card) : R.endpoint (((F).index 0).index ((M).ordered.rootIndexEquiv.symm i)) =
      some ((O.enum (s+k)).symm (O.rootSetGoodValue B s X k w i)) := hv i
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
    exact ⟨i,((O.enum (s+k)).apply_symm_apply _).symm.trans
      (congrArg (O.enum (s+k)) (Option.some.inj he).symm)⟩
  · rintro ⟨i,hi⟩
    refine ⟨((F).index 0).index ((M).ordered.rootIndexEquiv.symm i),?_⟩
    have he := hw i
    rw [hi,Equiv.symm_apply_apply] at he
    exact he

end OrderedForest
end BoringMilliken
