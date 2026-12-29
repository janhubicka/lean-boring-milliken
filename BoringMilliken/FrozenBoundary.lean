import BoringMilliken.ActualFusionBoring

/-! # Locality of joint strong-subtree boundary maps

The graph of a boundary map is completely determined by the two actual
source levels. In particular, it does not depend on the remaining
(infinite) part of either strong product.
-/
namespace BoringMilliken
open Milliken.GeneralTree

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The graph described solely by the actual two source levels. -/
def boundaryGraph (A D : ∀ i, Set (T i)) (s h : Nat)
    (a : Fin (O.width (s+1))) (z : Fin (O.width ((s+1)+h))) : Prop :=
  (∃ x : Fin (O.width s), (O.enum s x).2.1 ∈ A (O.enum s x).1 ∧
    ∃ v : O.Child s x, (O.toLevelEvolution B).target s x v = a) ∧
  T.Ancestor (O.enum (s+1) a) (O.enum ((s+1)+h) z) ∧
  (O.enum ((s+1)+h) z).2.1 ∈ D (O.enum ((s+1)+h) z).1

/-- The selected boundary is exactly the set of immediate children of
the source level, described without the selected enumeration. -/
theorem strongBoundary_iff_source (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (n : Nat) (a : Fin (O.width (L n+1))) :
    O.strongBoundary B S L n a ↔
      ∃ x : Fin (O.width (L n)), (O.enum (L n) x).2.1 ∈ (S (O.enum (L n) x).1).sourceLevel n ∧
        ∃ v : O.Child (L n) x, (O.toLevelEvolution B).target (L n) x v = a := by
  constructor
  · rintro ⟨i, v, rfl⟩
    let x := (O.selectedSublevel S L n).index i
    refine ⟨x, ⟨O.selectedSublevel_mem S L n i, ?_⟩, v, rfl⟩
    rw [hs]
    exact (O.enum (L n) x).2.2
  · rintro ⟨x, hx, v, rfl⟩
    have hm := (O.selectedNodes_mem S L n x).2 hx.1
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S L n) x).2 hm
    change (O.selectedSublevel S L n).index i = x at hi
    subst x
    exact ⟨i, v, rfl⟩

/-- The actual map selects precisely the unique descendant in the
next source level of each boundary node. -/
theorem strongBoundaryMap_graph (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (n h : Nat) (hh : (L n+1)+h = L (n+1))
    (a : Fin (O.width (L n+1))) (z : Fin (O.width ((L n+1)+h))) :
    (O.strongBoundaryMap B S L hs n h hh).endpoint a = some z ↔
      O.boundaryGraph B (fun i => (S i).sourceLevel n)
        (fun i => (S i).sourceLevel (n+1)) (L n) h a z := by
  let M := O.strongBoundaryMap B S L hs n h hh
  constructor
  · intro hz
    have ha : M.active a := by
      intro he
      rw [hz] at he
      cases he
    have hb := (O.strongBoundaryMap_active B S L hs n h hh a).1 ha
    refine ⟨(O.strongBoundary_iff_source B S L hs n a).1 hb, M.descends a z hz,
      O.strongBoundaryMap_selected B S L hs n h hh a z hz, ?_⟩
    rw [hs, ← hh]
    exact (O.enum ((L n+1)+h) z).2.2
  · rintro ⟨ha, hz, hm⟩
    have hb := (O.strongBoundary_iff_source B S L hs n a).2 ha
    have hactive := (O.strongBoundaryMap_active B S L hs n h hh a).2 hb
    cases he : M.endpoint a with
    | none => exact False.elim (hactive he)
    | some w =>
      have h := O.strongBoundaryMap_unique B S L hs n h hh a w z he hz hm.1
      exact congrArg some h.symm

private theorem endpointMap_heq_of_graph {s t h k : Nat}
    (hs : s = t) (hh : h = k) (F : O.EndpointMap s h) (G : O.EndpointMap t k)
    (he : HEq (fun a z => F.endpoint a = some z) (fun a z => G.endpoint a = some z)) :
    HEq F G := by
  cases hs
  cases hh
  have he' := eq_of_heq he
  have hf : F.endpoint = G.endpoint := by
    funext a
    cases hF : F.endpoint a with
    | none =>
      cases hG : G.endpoint a with
      | none => rfl
      | some z =>
        have hz : F.endpoint a = some z := (Iff.of_eq (congrFun (congrFun he' a) z)).2 hG
        rw [hF] at hz
        cases hz
    | some z =>
      exact ((Iff.of_eq (congrFun (congrFun he' a) z)).1 hF).symm
  cases F
  cases G
  cases hf
  rfl

/-- Exact local equality of the joint boundary maps whenever the two
adjacent sets of actual nodes and their ambient level numbers agree. -/
theorem strongBoundaryMap_heq_of_sourceLevels
    (S R : ∀ i, StrongSubtree (T i)) (L K : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hr : ∀ i, (R i).levels = K)
    (n h k : Nat) (hh : (L n+1)+h = L (n+1)) (hk : (K n+1)+k = K (n+1))
    (hL : L n = K n) (hgap : h = k)
    (hsource : ∀ i, (S i).sourceLevel n = (R i).sourceLevel n)
    (hdest : ∀ i, (S i).sourceLevel (n+1) = (R i).sourceLevel (n+1)) :
    HEq (O.strongBoundaryMap B S L hs n h hh) (O.strongBoundaryMap B R K hr n k hk) := by
  have he : HEq (O.boundaryGraph B (fun i => (S i).sourceLevel n)
      (fun i => (S i).sourceLevel (n+1)) (L n) h)
      (O.boundaryGraph B (fun i => (R i).sourceLevel n)
        (fun i => (R i).sourceLevel (n+1)) (K n) k) := by
    have hA := funext hsource
    have hD := funext hdest
    rw [hA, hD]
    generalize L n = s at hL ⊢
    generalize K n = t at hL ⊢
    cases hL
    cases hgap
    rfl
  have h1 : (fun a z => (O.strongBoundaryMap B S L hs n h hh).endpoint a = some z) =
      O.boundaryGraph B (fun i => (S i).sourceLevel n) (fun i => (S i).sourceLevel (n+1)) (L n) h := by
    funext a z
    exact propext (O.strongBoundaryMap_graph B S L hs n h hh a z)
  have h2 : (fun a z => (O.strongBoundaryMap B R K hr n k hk).endpoint a = some z) =
      O.boundaryGraph B (fun i => (R i).sourceLevel n) (fun i => (R i).sourceLevel (n+1)) (K n) k := by
    funext a z
    exact propext (O.strongBoundaryMap_graph B R K hr n k hk a z)
  exact O.endpointMap_heq_of_graph (congrArg (· + 1) hL) hgap _ _
    ((heq_of_eq h1).trans (he.trans (heq_of_eq h2.symm)))

/-- Heterogeneously equal maps on equal level numbers have the same
joint boringness. -/
theorem EndpointMap.boring_iff_of_heq {s t h k : Nat}
    (hs : s = t) (hh : h = k) (F : O.EndpointMap s h) (G : O.EndpointMap t k)
    (he : HEq F G) : F.Boring B ↔ G.Boring B := by
  cases hs
  cases hh
  cases eq_of_heq he
  exact Iff.rfl

end OrderedForest

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- Both adjacent levels of the actual fusion have already frozen
in stage n+1. Hence its boundary map equals that stage's boundary map. -/
theorem actualFusion_boundary_boring (hstrong : VectorStrong d κ) (n : Nat) :
    let L := X.actualFusionLevels hstrong
    let h := OrderedForest.strongGap L n
    let hh := OrderedForest.strongGap_eq L (X.actualSchedule_diagonal_strictMono hstrong) n
    (X.ordered.strongBoundaryMap X.boring (X.actualFusionTrees hstrong) L
      (X.actualFusionTrees_levels hstrong) n h hh).Boring X.boring := by
  let F := X.actualFusionTrees hstrong
  let L := X.actualFusionLevels hstrong
  let R := (X.actualSchedule hstrong (n+1)).refinement
  let h := OrderedForest.strongGap L n
  let k := OrderedForest.strongGap R.levels n
  let hh := OrderedForest.strongGap_eq L (X.actualSchedule_diagonal_strictMono hstrong) n
  let hk := OrderedForest.strongGap_eq R.levels R.strictMono n
  have hL : L n = R.levels n := (X.actualSchedule_level_frozen hstrong n (n+1) (Nat.le_succ n)).symm
  have hK : L (n+1) = R.levels (n+1) := rfl
  have hgap : h = k := by
    change L (n+1) - (L n+1) = R.levels (n+1) - (R.levels n+1)
    rw [hL, hK]
  have he := X.ordered.strongBoundaryMap_heq_of_sourceLevels X.boring F R.trees L R.levels
    (X.actualFusionTrees_levels hstrong) R.levels_eq n h k hh hk hL hgap
    (fun i => X.actualFusionTrees_sourceLevel_prefix hstrong i n (n+1) (Nat.le_succ n))
    (fun i => X.actualFusionTrees_sourceLevel hstrong i (n+1))
  exact (OrderedForest.EndpointMap.boring_iff_of_heq X.ordered X.boring (congrArg (· + 1) hL) hgap _ _ he).2
    (R.isBoring.boundary_boring n)

/-- The single actual fusion is a boring strong product of the
original forest, not just a geometric product of strong trees. -/
noncomputable def actualFusionRefinement (hstrong : VectorStrong d κ) : X.Refinement where
  levels := X.actualFusionLevels hstrong
  strictMono := X.actualSchedule_diagonal_strictMono hstrong
  trees := X.actualFusionTrees hstrong
  levels_eq := X.actualFusionTrees_levels hstrong
  isBoring := {
    root_boring := (X.ordered.strongAmbientRootTuple_boring_iff_endpoint X.boring
      (X.actualFusionTrees hstrong) (X.actualFusionLevels hstrong)
      (X.actualFusionTrees_levels hstrong) (X.actualSchedule_diagonal_strictMono hstrong)).1
      (X.actualFusion_root_boring hstrong)
    boundary_boring := X.actualFusion_boundary_boring hstrong
  }

end StabilizationState
end BoringMilliken
