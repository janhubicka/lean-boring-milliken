import BoringMilliken.FreeConeProductCompletion

/-! # Inclusion of free-cone strong products

The completed ambient product agrees exactly with the selected free-cone
product on every level, including its boundary maps. The proof uses the
actual shared level indices and never assumes independence of successors.
Grafting above an arbitrary ambient level and fusion remain separate.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (F : (O.toLevelEvolution B).FreeConeSelection) (M : F.ForestModel q)
  (S : ∀ i, StrongSubtree (M.forest i))
  (R : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)

/-- Every chosen free node at a selected level occurs in the ambient product. -/
def FreeSelectedLevelIncluded (n : Nat) : Prop :=
  ∀ x : Fin (F.width (levels n)), x ∈ M.ordered.selectedNodes S levels n →
    (F.index (levels n)).index x ∈ O.selectedNodes R levels n

private theorem target_cast (k : Nat) {a b : Fin (O.width k)} (h : a = b)
    (v : O.Child k b) :
    (O.toLevelEvolution B).target k a (h.symm ▸ v) =
      (O.toLevelEvolution B).target k b v := by
  cases h
  rfl

private theorem apply_heq {α β β' : Type} (hb : β = β') {f : α → β} {g : α → β'}
    (h : HEq f g) (x : α) : HEq (f x) (g x) := by
  cases hb
  cases h
  rfl

private theorem cast_boring_apply_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (k : Nat) (x : E₁.BoringRootTuple k) (a : Fin (E₁.width 0))
    (b : Fin (E₂.width 0)) (hab : HEq a b) :
    HEq (((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple k) h)) x).1 b)
      (x.1 a) := by
  cases h
  cases hab
  rfl

private theorem enum_node_heq {s t : Nat} (h : s = t) (i : Fin d)
    (x : T i) (hx : (T i).level x = s) (hy : (T i).level x = t) :
    HEq ((O.enum s).symm ⟨i, ⟨x, hx⟩⟩) ((O.enum t).symm ⟨i, ⟨x, hy⟩⟩) := by
  cases h
  rfl

private theorem freeIndex_heq {s t : Nat} (h : s = t)
    (x : Fin (F.width s)) (y : Fin (F.width t)) (hxy : HEq x y) :
    HEq ((F.index s).index x) ((F.index t).index y) := by
  cases h
  cases hxy
  rfl

/-- Taking the actual parent commutes with the free-cone inclusion. -/
theorem freeParent_index (k : Nat) (z : Fin (F.width (k + 1))) :
    (O.parentEdges B).parent k ((F.index (k + 1)).index z) =
      (F.index k).index ((M.ordered.parentEdges M.boringSystem).parent k z) := by
  let D := M.ordered.parentEdges M.boringSystem
  let p := D.parent k z
  let v := D.child k z
  have hv : (O.toLevelEvolution B).target k ((F.index k).index p)
      ((M.childEquiv k p).symm v) = (F.index (k + 1)).index z := by
    exact (F.target_index k p ((M.childEquiv k p).symm v)).symm.trans
      (congrArg (F.index (k + 1)).index ((M.ordered_target k p v).symm.trans (D.target_eq k z)))
  exact (congrArg ((O.parentEdges B).parent k) hv.symm).trans
    ((O.parentEdges B).parent_target k ((F.index k).index p) ((M.childEquiv k p).symm v))

/-- All nodes in a free component remain in one ambient component. -/
theorem freeIndex_root_component (k : Nat) (z : Fin (F.width k)) :
    (O.enum k ((F.index k).index z)).1 =
      (O.enum 0 ((F.index 0).index ((M.ordered.parentEdges M.boringSystem).root k z))).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h := O.parent_component B k ((F.index (k + 1)).index z)
      rw [O.freeParent_index B F M k z] at h
      exact h.symm.trans (ih ((M.ordered.parentEdges M.boringSystem).parent k z))

/-- Decoding any earlier level commutes with the free-cone inclusion. -/
theorem freeShiftedRoot_index (s h : Nat) (z : Fin (F.width (s + h))) :
    (O.shiftedEdges B s).root h ((F.index (s + h)).index z) =
      (F.index s).index ((M.ordered.shiftedEdges M.boringSystem s).root h z) := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change (O.shiftedEdges B s).root h
        ((O.parentEdges B).parent (s + h) ((F.index (s + (h + 1))).index z)) =
        (F.index s).index ((M.ordered.shiftedEdges M.boringSystem s).root h
          ((M.ordered.parentEdges M.boringSystem).parent (s + h) z))
      exact (congrArg ((O.shiftedEdges B s).root h) (O.freeParent_index B F M (s + h) z)).trans
        (ih ((M.ordered.parentEdges M.boringSystem).parent (s + h) z))

/-- The realization and the ambient forest have exactly the same ancestor
relation on free-cone indices. -/
theorem freeAncestor_iff (s h : Nat) (x : Fin (F.width s)) (z : Fin (F.width (s + h))) :
    M.forest.Ancestor (M.enum s x) (M.enum (s + h) z) ↔
      T.Ancestor (O.enum s ((F.index s).index x)) (O.enum (s + h) ((F.index (s + h)).index z)) := by
  constructor
  · intro hm
    have he := M.ordered.shifted_root_eq_of_ancestor M.boringSystem s h x z hm
    have ha := O.shifted_root_ancestor B s h ((F.index (s + h)).index z)
    rw [O.freeShiftedRoot_index B F M s h z, he] at ha
    exact ha
  · intro ha
    have he := O.shifted_root_eq_of_ancestor B s h ((F.index s).index x)
      ((F.index (s + h)).index z) ha
    rw [O.freeShiftedRoot_index B F M s h z] at he
    have hf := (F.index s).injective he
    have hm := M.ordered.shifted_root_ancestor M.boringSystem s h z
    rw [hf] at hm
    exact hm

/-- Inclusion of a selected level carries the complete free immediate-child
boundary into the ambient strong-product boundary. -/
theorem freeBoundary_image_of_selectedLevelIncluded (n : Nat)
    (hincl : O.FreeSelectedLevelIncluded B F M S R levels n)
    (a : Fin (F.width (levels n + 1)))
    (ha : M.ordered.strongBoundary M.boringSystem S levels n a) :
    O.strongBoundary B R levels n ((F.index (levels n + 1)).index a) := by
  obtain ⟨i, v, rfl⟩ := ha
  let x := (M.ordered.selectedSublevel S levels n).index i
  have hx : x ∈ M.ordered.selectedNodes S levels n := by
    apply (OrderedSublevel.mem_range_ofFinset (M.ordered.selectedNodes S levels n) x).1
    exact ⟨i, rfl⟩
  have hm := hincl x hx
  obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes R levels n)
    ((F.index (levels n)).index x)).2 hm
  change (O.selectedSublevel R levels n).index j = (F.index (levels n)).index x at hj
  let u : O.Child (levels n) ((O.selectedSublevel R levels n).index j) :=
    hj.symm ▸ (M.childEquiv (levels n) x).symm v
  refine ⟨j, u, ?_⟩
  have ht := M.ordered_target (levels n) x v
  have hf := F.target_index (levels n) x ((M.childEquiv (levels n) x).symm v)
  change (O.toLevelEvolution B).target (levels n)
    ((O.selectedSublevel R levels n).index j)
      (hj.symm ▸ (M.childEquiv (levels n) x).symm v) =
    (F.index (levels n + 1)).index ((M.ordered.toLevelEvolution M.boringSystem).target (levels n) x v)
  exact (O.target_cast B (levels n) hj ((M.childEquiv (levels n) x).symm v)).trans
    (hf.symm.trans (congrArg (F.index (levels n + 1)).index ht.symm))

/-- If the selected nodes are reflected at one level, a free node on the
ambient boundary also lies on the free product's boundary. -/
theorem freeBoundary_reflect_of_selectedLevel_reflect (n : Nat)
    (hreflect : ∀ x : Fin (F.width (levels n)),
      (F.index (levels n)).index x ∈ O.selectedNodes R levels n →
        x ∈ M.ordered.selectedNodes S levels n)
    (a : Fin (F.width (levels n + 1)))
    (ha : O.strongBoundary B R levels n ((F.index (levels n + 1)).index a)) :
    M.ordered.strongBoundary M.boringSystem S levels n a := by
  let D := M.ordered.parentEdges M.boringSystem
  let p := D.parent (levels n) a
  obtain ⟨i, v, hv⟩ := ha
  have hparent : (O.parentEdges B).parent (levels n) ((F.index (levels n + 1)).index a) =
      (O.selectedSublevel R levels n).index i := by
    exact (congrArg ((O.parentEdges B).parent (levels n)) hv.symm).trans
      ((O.parentEdges B).parent_target (levels n) ((O.selectedSublevel R levels n).index i) v)
  have hm : (F.index (levels n)).index p ∈ O.selectedNodes R levels n := by
    have he := (O.freeParent_index B F M (levels n) a).symm.trans hparent
    rw [he]
    exact (OrderedSublevel.mem_range_ofFinset (O.selectedNodes R levels n) _).1 ⟨i, rfl⟩
  have hp := hreflect p hm
  obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset (M.ordered.selectedNodes S levels n) p).2 hp
  change (M.ordered.selectedSublevel S levels n).index j = p at hj
  let u : M.ordered.Child (levels n) ((M.ordered.selectedSublevel S levels n).index j) :=
    hj.symm ▸ D.child (levels n) a
  refine ⟨j, u, ?_⟩
  change (M.ordered.toLevelEvolution M.boringSystem).target (levels n)
    ((M.ordered.selectedSublevel S levels n).index j) (hj.symm ▸ D.child (levels n) a) = a
  exact (M.ordered.target_cast M.boringSystem (levels n) hj (D.child (levels n) a)).trans
    (D.target_eq (levels n) a)

/-- Every chosen node on a positive strong level is an endpoint of the
preceding complete immediate-child boundary map. -/
theorem selectedLevel_succ_boundary_endpoint
    (R : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
    (hr : ∀ i, (R i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (z : Fin (O.width ((levels n + 1) + h)))
    (hz : (O.enum ((levels n + 1) + h) z).2.1 ∈
      (R (O.enum ((levels n + 1) + h) z).1).carrier) :
    ∃ a : Fin (O.width (levels n + 1)),
      (O.strongBoundaryMap B R levels hr n h hh).endpoint a = some z := by
  let w := O.enum ((levels n + 1) + h) z
  have hwlev : (T w.1).level w.2.1 = (R w.1).levels (n + 1) := by
    exact w.2.2.trans (hh.trans (congrFun (hr w.1) (n + 1)).symm)
  obtain ⟨p, hp, hplev, hpw⟩ := (R w.1).predecessor_exists n w.2.1 hz hwlev
  have hplev' : (T w.1).level p = levels n := hplev.trans (congrFun (hr w.1) n)
  let x : Fin (O.width (levels n)) := (O.enum (levels n)).symm ⟨w.1, ⟨p, hplev'⟩⟩
  have hx : x ∈ O.selectedNodes R levels n := by
    apply (O.selectedNodes_mem R levels n x).2
    change (O.enum (levels n) ((O.enum (levels n)).symm ⟨w.1, ⟨p, hplev'⟩⟩)).2.1 ∈ _
    rw [(O.enum (levels n)).apply_symm_apply]
    exact hp
  obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes R levels n) x).2 hx
  change (O.selectedSublevel R levels n).index i = x at hi
  have hw : T.Ancestor (O.enum (levels n) ((O.selectedSublevel R levels n).index i)) w := by
    rw [hi]
    change T.Ancestor (O.enum (levels n) ((O.enum (levels n)).symm ⟨w.1, ⟨p, hplev'⟩⟩)) w
    rw [(O.enum (levels n)).apply_symm_apply]
    exact ⟨rfl, hpw⟩
  obtain ⟨v, hv⟩ := O.strongChildIndex_surjective B R levels hr n h hh i z hw hz
  refine ⟨((O.toLevelEvolution B).tail (levels n)).target 0
    ((O.selectedSublevel R levels n).index i) v, ?_⟩
  rw [← hv]
  exact O.strongChildIndex_spec B R levels hr n h hh i v

/-- In every free component, the prescribed root tuple names that
component's actual chosen strong-subtree root. -/
theorem freeStrongRootTuple_component
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (i : Fin q) :
    HEq ((M.freeStrongRootTuple S levels hs hlevels hS).1 (M.ordered.rootIndexEquiv.symm i))
      (M.ordered.strongRootIndex S levels hs i) := by
  let x := M.freeStrongRootProduct S levels hs hlevels hS
  have hval : HEq ((M.freeStrongRootTuple S levels hs hlevels hS).1
      (M.ordered.rootIndexEquiv.symm i))
      ((M.boringProductEquiv (levels 0) x).1 (M.ordered.rootIndexEquiv.symm i)) := by
    exact cast_boring_apply_heq F.unconditionedEvolution.tail_zero.symm (levels 0)
      (M.boringProductEquiv (levels 0) x) _ _ HEq.rfl
  have hcomponent := M.boringProductEquiv_component (levels 0) x i
  have hindex : HEq ((M.enum (0 + levels 0)).symm ⟨i, x.1 i⟩)
      (M.ordered.strongRootIndex S levels hs i) := by
    change HEq ((M.enum (0 + levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩)
      ((M.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩)
    exact M.ordered.enum_node_heq (Nat.zero_add _) i (S i).root _ _
  exact hval.trans (hcomponent.trans hindex)

/-- Every value of the ambient root tuple is on the chosen first level. -/
theorem strongAmbientRootTuple_mem (R : ∀ i, StrongSubtree (T i))
    (levels : Nat → Nat) (hr : ∀ i, (R i).levels = levels)
    (hlevels : StrictMono levels) (a : Fin (O.width 0)) :
    O.strongAmbientRootTuple B R levels hr hlevels a ∈ O.selectedNodes R levels 0 := by
  apply (OrderedSublevel.mem_range_ofFinset (O.selectedNodes R levels 0) _).1
  exact ⟨(O.strongRootToAmbient R levels hr B hlevels).symm a, rfl⟩

/-- A strong product has only one selected root in each component. -/
theorem selectedRoot_unique_of_component (R : ∀ i, StrongSubtree (T i))
    (levels : Nat → Nat) (hr : ∀ i, (R i).levels = levels)
    (a b : Fin (O.width (levels 0)))
    (ha : a ∈ O.selectedNodes R levels 0) (hb : b ∈ O.selectedNodes R levels 0)
    (hcomponent : (O.enum (levels 0) a).1 = (O.enum (levels 0) b).1) : a = b := by
  rw [O.selectedNodes_zero_eq_roots R levels hr] at ha hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  have hij : i = j := by
    change (O.enum (levels 0) ((O.enum (levels 0)).symm ⟨i, ⟨(R i).root, _⟩⟩)).1 =
      (O.enum (levels 0) ((O.enum (levels 0)).symm ⟨j, ⟨(R j).root, _⟩⟩)).1 at hcomponent
    simpa only [Equiv.apply_symm_apply] using hcomponent
  subst j
  rfl

/-- The completed ambient product contains every chosen free root. -/
theorem freeConeCompletedProduct_selectedLevel_zero
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels) :
    O.FreeSelectedLevelIncluded B F M S
      (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels 0 := by
  let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
  let hR := O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS
  let root := O.freeConeCompletedRoot B F M S levels hs hlevels hS
  let P := O.freeCompletedStrongPaths B levels F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels)
  have hr : strongRootProduct R levels hR = root.1 := by
    exact O.selectedForestPaths_rootProduct B levels hlevels root P
  have ht := O.strongRootProduct_toRoot_heq B R levels hR hlevels
  rw [hr] at ht
  intro j hj
  rw [M.ordered.selectedNodes_zero_eq_roots S levels hs] at hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  let a := M.ordered.rootIndexEquiv.symm i
  have hf := O.freeStrongRootTuple_component B F M S levels hs hlevels hS i
  have hi := O.freeIndex_heq B F (Nat.zero_add (levels 0)) _ _ hf
  have hc := O.freeConeCompletedRoot_selected B F M S levels hs hlevels hS a
  have hchosen := (heq_of_eq hc).trans hi
  have ha := apply_heq (congrArg (fun k => Fin (O.width k)) (Nat.zero_add (levels 0))) ht
    ((F.index 0).index a)
  have heq : O.strongAmbientRootTuple B R levels hR hlevels ((F.index 0).index a) =
      (F.index (levels 0)).index (M.ordered.strongRootIndex S levels hs i) :=
    eq_of_heq (ha.symm.trans hchosen)
  rw [← heq]
  exact O.strongAmbientRootTuple_mem B R levels hR hlevels ((F.index 0).index a)

/-- On the selected first level, the completed product has exactly the
chosen free roots in the free cones. -/
theorem freeConeCompletedProduct_selectedLevel_zero_iff
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (z : Fin (F.width (levels 0))) :
    z ∈ M.ordered.selectedNodes S levels 0 ↔
      (F.index (levels 0)).index z ∈
        O.selectedNodes (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels 0 := by
  constructor
  · exact O.freeConeCompletedProduct_selectedLevel_zero B F M S levels hs hlevels hS z
  · intro hz
    let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
    let hR := O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS
    let i := (M.enum (levels 0) z).1
    let j := M.ordered.strongRootIndex S levels hs i
    have hj : j ∈ M.ordered.selectedNodes S levels 0 := by
      rw [M.ordered.selectedNodes_zero_eq_roots S levels hs]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hjR := O.freeConeCompletedProduct_selectedLevel_zero B F M S levels hs hlevels hS j hj
    have hcompM : (M.enum (levels 0) z).1 = (M.enum (levels 0) j).1 := by
      change i = (M.enum (levels 0) ((M.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩)).1
      rw [(M.enum (levels 0)).apply_symm_apply]
    have hroot : (M.ordered.parentEdges M.boringSystem).root (levels 0) z =
        (M.ordered.parentEdges M.boringSystem).root (levels 0) j := by
      apply M.ordered.root_eq_of_component M.boringSystem (levels 0)
      exact (M.ordered.root_component M.boringSystem (levels 0) j).trans hcompM.symm
    have hcomp : (O.enum (levels 0) ((F.index (levels 0)).index z)).1 =
        (O.enum (levels 0) ((F.index (levels 0)).index j)).1 := by
      calc
        _ = (O.enum 0 ((F.index 0).index ((M.ordered.parentEdges M.boringSystem).root (levels 0) z))).1 :=
          O.freeIndex_root_component B F M (levels 0) z
        _ = (O.enum 0 ((F.index 0).index ((M.ordered.parentEdges M.boringSystem).root (levels 0) j))).1 := by rw [hroot]
        _ = _ := (O.freeIndex_root_component B F M (levels 0) j).symm
    have he := O.selectedRoot_unique_of_component R levels hR _ _ hz hjR hcomp
    have he' : z = j := (F.index (levels 0)).injective he
    rw [he']
    exact hj

/-- Inclusion of the chosen free product on one selected level propagates
to the next selected level in the completed ambient product. -/
theorem freeConeCompletedProduct_selectedLevel_succ
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (n : Nat)
    (hincl : O.FreeSelectedLevelIncluded B F M S
      (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels n) :
    O.FreeSelectedLevelIncluded B F M S
      (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels (n + 1) := by
  let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have hstep : ∀ z : Fin (F.width ((levels n + 1) + h)),
      (M.enum ((levels n + 1) + h) z).2.1 ∈ (S (M.enum ((levels n + 1) + h) z).1).carrier →
      (O.enum ((levels n + 1) + h) ((F.index ((levels n + 1) + h)).index z)).2.1 ∈
        (R (O.enum ((levels n + 1) + h) ((F.index ((levels n + 1) + h)).index z)).1).carrier := by
    intro z hz
    obtain ⟨a, ha⟩ := M.ordered.selectedLevel_succ_boundary_endpoint M.boringSystem S levels hs n h hh z hz
    have hactive : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n h hh).active a := by
      intro hn
      rw [ha] at hn
      cases hn
    have hfree := (M.ordered.strongBoundaryMap_active M.boringSystem S levels hs n h hh a).1 hactive
    have hamb := O.freeBoundary_image_of_selectedLevelIncluded B F M S R levels n hincl a hfree
    exact O.freeConeCompletedProduct_boundary_contains B F M S levels hs hlevels hS n a z ha hamb
  rw [hh] at hstep
  intro z hz
  have hz' := (M.ordered.selectedNodes_mem S levels (n + 1) z).1 hz
  apply (O.selectedNodes_mem R levels (n + 1) _).2
  exact hstep z hz'

/-- The completed ambient product contains the chosen free product on
every selected level. -/
theorem freeConeCompletedProduct_selectedLevel_all
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels) :
    ∀ n, O.FreeSelectedLevelIncluded B F M S
      (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels n := by
  intro n
  induction n with
  | zero => exact O.freeConeCompletedProduct_selectedLevel_zero B F M S levels hs hlevels hS
  | succ n ih => exact O.freeConeCompletedProduct_selectedLevel_succ B F M S levels hs hlevels hS n ih

/-- Every chosen free immediate-child boundary is on the completed ambient
boundary, with no separate boundary-membership assumption. -/
theorem freeConeCompletedProduct_boundary_included
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (n : Nat) (a : Fin (F.width (levels n + 1)))
    (ha : M.ordered.strongBoundary M.boringSystem S levels n a) :
    O.strongBoundary B (O.freeConeCompletedProduct B F M S levels hs hlevels hS)
      levels n ((F.index (levels n + 1)).index a) :=
  O.freeBoundary_image_of_selectedLevelIncluded B F M S _ levels n
    (O.freeConeCompletedProduct_selectedLevel_all B F M S levels hs hlevels hS n) a ha

/-- Every node of the actual chosen free product occurs, at the same
ambient level and index, in the completed ambient strong product. -/
theorem freeConeCompletedProduct_contains_selected
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (k : Nat) (z : Fin (F.width k))
    (hz : (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier) :
    (O.enum k ((F.index k).index z)).2.1 ∈
      (O.freeConeCompletedProduct B F M S levels hs hlevels hS
        (O.enum k ((F.index k).index z)).1).carrier := by
  have hzlev := (M.enum k z).2.2
  obtain ⟨n, hn⟩ := (S (M.enum k z).1).carrier_levels (M.enum k z).2.1 hz
  have hk : k = levels n := hzlev.symm.trans (hn.trans (congrFun (hs (M.enum k z).1) n))
  subst k
  have hm := (M.ordered.selectedNodes_mem S levels n z).2 hz
  exact (O.selectedNodes_mem (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels n _).1
    (O.freeConeCompletedProduct_selectedLevel_all B F M S levels hs hlevels hS n z hm)

/-- Exactness on one selected level propagates to the next selected level:
strongness prevents extra completed nodes inside the free cones. -/
theorem freeConeCompletedProduct_selectedLevel_succ_iff
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (n : Nat)
    (ih : ∀ x : Fin (F.width (levels n)), x ∈ M.ordered.selectedNodes S levels n ↔
      (F.index (levels n)).index x ∈
        O.selectedNodes (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels n)
    (z : Fin (F.width (levels (n + 1)))) :
    z ∈ M.ordered.selectedNodes S levels (n + 1) ↔
      (F.index (levels (n + 1))).index z ∈
        O.selectedNodes (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels (n + 1) := by
  let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
  let hR := O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS
  let s := levels n + 1
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  constructor
  · exact O.freeConeCompletedProduct_selectedLevel_all B F M S levels hs hlevels hS (n + 1) z
  · have hstep : ∀ w : Fin (F.width (s + h)),
        (O.enum (s + h) ((F.index (s + h)).index w)).2.1 ∈
          (R (O.enum (s + h) ((F.index (s + h)).index w)).1).carrier →
        (M.enum (s + h) w).2.1 ∈ (S (M.enum (s + h) w).1).carrier := by
      intro w hw
      obtain ⟨a, ha⟩ := O.selectedLevel_succ_boundary_endpoint B R levels hR n h hh
        ((F.index (s + h)).index w) hw
      have hactive : (O.strongBoundaryMap B R levels hR n h hh).active a := by
        intro hn
        rw [ha] at hn
        cases hn
      have hboundary := (O.strongBoundaryMap_active B R levels hR n h hh a).1 hactive
      let b := (M.ordered.shiftedEdges M.boringSystem s).root h w
      have hroot := O.shifted_root_eq_of_ancestor B s h a ((F.index (s + h)).index w)
        ((O.strongBoundaryMap B R levels hR n h hh).descends a _ ha)
      have hb : a = (F.index s).index b := hroot.symm.trans (O.freeShiftedRoot_index B F M s h w)
      rw [hb] at ha hboundary
      have hfree := O.freeBoundary_reflect_of_selectedLevel_reflect B F M S R levels n
        (fun x hx => (ih x).2 hx) b hboundary
      have hfreeActive := (M.ordered.strongBoundaryMap_active M.boringSystem S levels hs n h hh b).2 hfree
      cases hendpoint : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n h hh).endpoint b with
      | none => exact False.elim (hfreeActive hendpoint)
      | some u =>
          have hu := M.ordered.strongBoundaryMap_selected M.boringSystem S levels hs n h hh b u hendpoint
          have hanc := (O.freeAncestor_iff B F M s h b u).1
            ((M.ordered.strongBoundaryMap M.boringSystem S levels hs n h hh).descends b u hendpoint)
          have huR := O.freeConeCompletedProduct_contains_selected B F M S levels hs hlevels hS (s + h) u hu
          have he := O.strongBoundaryMap_unique B R levels hR n h hh ((F.index s).index b)
            ((F.index (s + h)).index w) ((F.index (s + h)).index u) ha hanc huR
          have he' : u = w := (F.index (s + h)).injective he
          rw [← he']
          exact hu
    rw [hh] at hstep
    intro hz
    have hz' := (O.selectedNodes_mem R levels (n + 1) _).1 hz
    apply (M.ordered.selectedNodes_mem S levels (n + 1) z).2
    exact hstep z hz'

/-- On every selected level the completed ambient product meets the free
cones in exactly the chosen free product. -/
theorem freeConeCompletedProduct_selectedLevel_iff
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels) :
    ∀ n (z : Fin (F.width (levels n))), z ∈ M.ordered.selectedNodes S levels n ↔
      (F.index (levels n)).index z ∈
        O.selectedNodes (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels n := by
  intro n
  induction n with
  | zero => exact O.freeConeCompletedProduct_selectedLevel_zero_iff B F M S levels hs hlevels hS
  | succ n ih => exact O.freeConeCompletedProduct_selectedLevel_succ_iff B F M S levels hs hlevels hS n ih

/-- At every ambient height, the completed product restricted to the free
cones is exactly the chosen strong product. -/
theorem freeConeCompletedProduct_carrier_iff
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (k : Nat) (z : Fin (F.width k)) :
    (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier ↔
      (O.enum k ((F.index k).index z)).2.1 ∈
        (O.freeConeCompletedProduct B F M S levels hs hlevels hS
          (O.enum k ((F.index k).index z)).1).carrier := by
  constructor
  · exact O.freeConeCompletedProduct_contains_selected B F M S levels hs hlevels hS k z
  · intro hz
    let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
    let hR := O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS
    let p := O.enum k ((F.index k).index z)
    obtain ⟨n, hn⟩ := (R p.1).carrier_levels p.2.1 hz
    have hk : k = levels n := p.2.2.symm.trans (hn.trans (congrFun (hR p.1) n))
    subst k
    have hr := (O.selectedNodes_mem R levels n _).2 hz
    exact (M.ordered.selectedNodes_mem S levels n z).1
      ((O.freeConeCompletedProduct_selectedLevel_iff B F M S levels hs hlevels hS n z).2 hr)

/-- The chosen free and completed ambient boundaries agree on free nodes. -/
theorem freeConeCompletedProduct_boundary_iff
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (n : Nat) (a : Fin (F.width (levels n + 1))) :
    M.ordered.strongBoundary M.boringSystem S levels n a ↔
      O.strongBoundary B (O.freeConeCompletedProduct B F M S levels hs hlevels hS)
        levels n ((F.index (levels n + 1)).index a) := by
  constructor
  · exact O.freeConeCompletedProduct_boundary_included B F M S levels hs hlevels hS n a
  · exact O.freeBoundary_reflect_of_selectedLevel_reflect B F M S _ levels n
      (fun x hx => (O.freeConeCompletedProduct_selectedLevel_iff B F M S levels hs hlevels hS n x).2 hx) a

/-- The completed ambient boundary map agrees exactly with the chosen free
boundary map on its domain. -/
theorem freeConeCompletedProduct_boundary_endpoint_exact
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)
    (n : Nat) (a : Fin (F.width (levels n + 1)))
    (z : Fin (F.width ((levels n + 1) + strongGap levels n)))
    (hz : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
      (strongGap_eq levels hlevels n)).endpoint a = some z) :
    (O.strongBoundaryMap B (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels
      (O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS) n (strongGap levels n)
      (strongGap_eq levels hlevels n)).endpoint ((F.index (levels n + 1)).index a) =
        some ((F.index ((levels n + 1) + strongGap levels n)).index z) := by
  let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
  let hR := O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have hf : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n h hh).active a := by
    intro hn
    rw [hz] at hn
    cases hn
  have hb := O.freeConeCompletedProduct_boundary_included B F M S levels hs hlevels hS n a
    ((M.ordered.strongBoundaryMap_active M.boringSystem S levels hs n h hh a).1 hf)
  have ha := (O.strongBoundaryMap_active B R levels hR n h hh ((F.index (levels n + 1)).index a)).2 hb
  cases he : (O.strongBoundaryMap B R levels hR n h hh).endpoint ((F.index (levels n + 1)).index a) with
  | none => exact False.elim (ha he)
  | some w =>
      have hanc := (O.freeAncestor_iff B F M (levels n + 1) h a z).1
        ((M.ordered.strongBoundaryMap M.boringSystem S levels hs n h hh).descends a z hz)
      have hm := O.freeConeCompletedProduct_contains_selected B F M S levels hs hlevels hS
        ((levels n + 1) + h) z
        (M.ordered.strongBoundaryMap_selected M.boringSystem S levels hs n h hh a z hz)
      have hw := O.strongBoundaryMap_unique B R levels hR n h hh _ w _ he hanc hm
      rw [hw]
      rfl

end OrderedForest
end BoringMilliken
