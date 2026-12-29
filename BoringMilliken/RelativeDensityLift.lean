import BoringMilliken.InducedIndependence
import BoringMilliken.RelativeBoringHL

/-! # Transfer of dense selected levels under strong composition -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
variable (S : ∀ i, StrongSubtree (T i)) (L : ℕ → ℕ)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl)
local notation "A" => O.selectedStrongOrdered B S L hs hl
local notation "D" => O.selectedStrongBoringSystem B S L hs hl

/-- Compose a dense selected forest with its containing strong forest.
Every boring tuple of the resulting selected level pulls back to one of the
specified good tuples of the induced independent system. -/
theorem relativeDensityLift (hI : ∀ n, (B n).Independent)
    (Q : StrongVectorSubtree (T.selectedStrongForest S))
    (hQ : (A).BoringStrongProduct D Q.coordinate Q.levels Q.synchronized Q.levels_strictMono)
    (P : ℕ → Prop) (C : ∀ n, Finset ((goodForest ((A).singletonEdges D)).ProductLevel n))
    (hgood : ∀ q, P q → IndependentLevelGood ((A).singletonEdges D) Q q (C (Q.levels q))) :
    ∃ (U : ∀ i, StrongSubtree (T i)) (hu : ∀ i, (U i).levels = L ∘ Q.levels),
      O.BoringStrongProduct B U (L ∘ Q.levels) hu (hl.comp Q.levels_strictMono) ∧
      (∀ i, (U i).carrier ⊆ (S i).carrier) ∧
      ∀ q, P q → ∀ v : O.BoringProductTuple B (L (Q.levels q)),
        (∀ i, (v.1 i).1 ∈ (U i).carrier) →
        ∃ w : (goodForest ((A).singletonEdges D)).ProductLevel (Q.levels q),
          w ∈ C (Q.levels q) ∧
          O.selectedProductLift B S L hs hl hS (Q.levels q)
            ((A).goodProductEquiv D (O.selectedStrongBoringSystem_independent B hI S L hs hl) _ w) = v := by
  let K := Q.levels
  let R := Q.coordinate
  have hK := Q.levels_strictMono
  have hQlevels := Q.synchronized
  let U := fun i => StrongComposition.compose (S i) (R i)
  have hu : ∀ i, (U i).levels = L ∘ K := by
    intro i
    change (S i).levels ∘ (R i).levels = L ∘ K
    rw [hs i,hQlevels i]
  have hsub : ∀ i, (U i).carrier ⊆ (S i).carrier :=
    fun i => StrongComposition.compose_subset (S i) (R i)
  have hU : O.BoringStrongProduct B U (L ∘ K) hu (hl.comp hK) := by
    constructor
    · let v : (A).BoringProductTuple D (K 0) := ⟨strongRootProduct R K hQlevels,
        ((A).product_boring_iff_endpoint D _).2 hQ.root_boring⟩
      let w := O.selectedProductLift B S L hs hl hS (K 0) v
      have hw : w.1 = strongRootProduct U (L ∘ K) hu := by
        funext i
        apply Subtype.ext
        exact O.selectedProductLift_value B S L hs hl hS (K 0) v i
      exact (O.product_boring_iff_endpoint B _).1 (hw ▸ w.2)
    · intro n
      exact O.composeStrong_boundary_boring B S L hs hl R K hQlevels hK
        hS.boundary_boring hQ.boundary_boring n
  refine ⟨U,hu,hU,hsub,?_⟩
  intro n hn v hv
  obtain ⟨w,hw⟩ := O.selectedProductLift_surjective B S L hs hl hS (K n) v
    (fun i => hsub i (hv i))
  have hwmem (i : Fin d) : (w.1 i).1 ∈ (R i).carrier := by
    have hh := hv i
    rw [← hw] at hh
    have hval := O.selectedProductLift_value B S L hs hl hS (K n) w i
    rw [hval] at hh
    obtain ⟨x,hx,he⟩ := hh
    exact (StrongComposition.value_injective (S i) he) ▸ hx
  let e := (A).goodProductEquiv D (O.selectedStrongBoringSystem_independent B hI S L hs hl) (K n)
  refine ⟨e.symm w,?_,?_⟩
  · apply hgood n hn
    intro i
    change (w.1 i).1 ∈ (R i).sourceLevel n
    exact ⟨hwmem i,(w.1 i).2.trans ((Nat.zero_add _).trans (congrFun (hQlevels i) n).symm)⟩
  · change O.selectedProductLift B S L hs hl hS (K n) (e (e.symm w)) = v
    rw [e.apply_symm_apply]
    exact hw
end OrderedForest
end BoringMilliken
