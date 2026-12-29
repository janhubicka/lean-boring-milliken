import BoringMilliken.StrongFullLift

/-! # Composed strong-product gaps

Separate the path argument for composing boring boundaries from the
geometric identification of selected nodes and relabelled children.
The endpoint criterion below applies to arbitrary synchronized strong
subtrees, not only to a particular refinement construction.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- To verify a joint boring boundary it suffices to give one full boring
family of paths reaching the selected carrier from every boundary node.
Strongness identifies the endpoint uniquely, so no extra equality
hypothesis about the chosen boundary map is needed. -/
theorem strongBoundaryMap_boring_of_fullPaths
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
    (n h : Nat) (hh : (levels n + 1) + h = levels (n + 1))
    (P : ((O.toLevelEvolution B).tail (levels n + 1)).PathFamily)
    (hP : P.Boring (fun _ => True) h)
    (hmem : ∀ a, O.strongBoundary B S levels n a →
      (O.enum ((levels n + 1) + h) (P.node a h)).2.1 ∈
        (S (O.enum ((levels n + 1) + h) (P.node a h)).1).carrier) :
    (O.strongBoundaryMap B S levels hs n h hh).Boring B := by
  let M := O.strongBoundaryMap B S levels hs n h hh
  have hagree : ∀ a z, M.endpoint a = some z → P.node a h = z := by
    intro a z hz
    have ha : M.active a := by
      intro hn
      rw [hz] at hn
      cases hn
    have hb := (O.strongBoundaryMap_active B S levels hs n h hh a).1 ha
    have hr := (O.shiftedEdges B (levels n + 1)).root_node P a h
    have hanc := O.shifted_root_ancestor B (levels n + 1) h (P.node a h)
    rw [hr] at hanc
    exact O.strongBoundaryMap_unique B S levels hs n h hh a z (P.node a h)
      hz hanc (hmem a hb)
  exact (M.boring_iff_paths B P hagree).2
    (P.boring_restrict (fun _ => True) M.active h hP (fun _ _ => trivial))

/-- The gap of a composite level map consists of the first ordinary
boundary gap followed by the remaining selected-level distance. -/
theorem strongGap_compose (L K : Nat → Nat)
    (hL : StrictMono L) (hK : StrictMono K) (n : Nat) :
    strongGap (L ∘ K) n =
      strongGap L (K n) + strongOffset L (K n + 1) (strongGap K n) := by
  have h₁ := strongGap_eq L hL (K n)
  have h₂ := strongGap_eq K hK n
  have h₃ := strongOffset_level (levels := L) hL (K n + 1) (strongGap K n)
  have h₄ := strongGap_eq (L ∘ K) (hL.comp hK) n
  rw [h₂] at h₃
  change (L (K n) + 1) + strongGap (L ∘ K) n = L (K (n + 1)) at h₄
  omega

private theorem path_node_heq_of_eq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {h k : Nat} (he : h = k) :
    HEq (P.node a h) (P.node a k) := by
  cases he
  rfl

/-- Full paths lifted across a composed boundary, with the length
normalized to the actual gap of the composite level map.
This preserves all endpoints above children of the first selected level,
not merely those in the second selection. -/
theorem strongEvolution_fullLift_composedGap
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hL : StrictMono L)
    (hbound : ∀ m,
      (O.strongBoundaryMap B S L hs m (strongGap L m) (strongGap_eq L hL m)).Boring B)
    (K : Nat → Nat) (hK : StrictMono K) (n : Nat)
    (Q : ((O.strongEvolution B S L hs hL).tail (K n + 1)).PathFamily)
    (hQ : Q.Boring (fun _ => True) (strongGap K n)) :
    let E := O.strongEvolution B S L hs hL
    let e := O.selectedSublevel S L (K n)
    let gap := strongGap (L ∘ K) n
    ∃ P : ((O.toLevelEvolution B).tail (L (K n) + 1)).PathFamily,
      P.Boring (fun _ => True) gap ∧
      ∀ (i : Fin (E.width (K n))) (v : E.child (K n) i),
        HEq (P.node (((O.toLevelEvolution B).tail (L (K n))).target 0 (e.index i) v) gap)
          ((O.selectedSublevel S L (K n + 1 + strongGap K n)).index
            (Q.node (E.target (K n) i v) (strongGap K n))) := by
  obtain ⟨P, hp, he⟩ := O.strongEvolution_fullLift_from_boundary B S L hs hL hbound
    (K n) Q (strongGap K n) hQ
  have hg := strongGap_compose L K hL hK n
  refine ⟨P, ?_, ?_⟩
  · rw [hg]
    exact hp
  · intro i v
    exact (path_node_heq_of_eq P _ hg).trans (he i v)


private theorem target_cast_child (m : Nat) (a b : Fin (O.width m))
    (he : a = b) (v : O.Child m b) :
    (O.toLevelEvolution B).target m a (he.symm ▸ v) =
      (O.toLevelEvolution B).target m b v := by
  cases he
  rfl

private theorem carrier_mem_of_heq
    (C : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    {s t : Nat} (hst : s = t) (a : Fin (O.width s)) (b : Fin (O.width t))
    (hab : HEq a b)
    (hb : (O.enum t b).2.1 ∈ (C (O.enum t b).1).carrier) :
    (O.enum s a).2.1 ∈ (C (O.enum s a).1).carrier := by
  cases hst
  rw [eq_of_heq hab]
  exact hb

/-- Composition reduces joint boundary boringness to two geometric
conditions: each composite parent occurs in the first selection, and
the lifted second boundary reaches the composite carrier above every
such parent. The full path family and the unique endpoints need not
be supplied as additional assumptions. -/
theorem strongBoundaryMap_boring_of_composed_paths
    (S C : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hL : StrictMono L)
    (hbound : ∀ m,
      (O.strongBoundaryMap B S L hs m (strongGap L m) (strongGap_eq L hL m)).Boring B)
    (K : Nat → Nat) (hK : StrictMono K) (hc : ∀ i, (C i).levels = L ∘ K)
    (n : Nat)
    (Q : ((O.strongEvolution B S L hs hL).tail (K n + 1)).PathFamily)
    (hQ : Q.Boring (fun _ => True) (strongGap K n))
    (hparent : ∀ j : Fin (O.selectedNodes C (L ∘ K) n).card,
      ∃ i : Fin ((O.strongEvolution B S L hs hL).width (K n)),
        (O.selectedSublevel S L (K n)).index i =
          (O.selectedSublevel C (L ∘ K) n).index j)
    (hend : ∀ (i : Fin ((O.strongEvolution B S L hs hL).width (K n)))
      (v : (O.strongEvolution B S L hs hL).child (K n) i),
      (O.selectedSublevel S L (K n)).index i ∈ O.selectedNodes C (L ∘ K) n →
      let b := (O.selectedSublevel S L (K n + 1 + strongGap K n)).index
        (Q.node ((O.strongEvolution B S L hs hL).target (K n) i v) (strongGap K n))
      (O.enum (L (K n + 1 + strongGap K n)) b).2.1 ∈
        (C (O.enum (L (K n + 1 + strongGap K n)) b).1).carrier) :
    (O.strongBoundaryMap B C (L ∘ K) hc n (strongGap (L ∘ K) n)
      (strongGap_eq (L ∘ K) (hL.comp hK) n)).Boring B := by
  let E := O.strongEvolution B S L hs hL
  let e := O.selectedSublevel S L (K n)
  let c := O.selectedSublevel C (L ∘ K) n
  let gap := strongGap (L ∘ K) n
  let hgap := strongGap_eq (L ∘ K) (hL.comp hK) n
  obtain ⟨P, hp, he⟩ := O.strongEvolution_fullLift_composedGap B S L hs hL hbound K hK n Q hQ
  apply O.strongBoundaryMap_boring_of_fullPaths B C (L ∘ K) hc n gap hgap P hp
  intro a ha
  obtain ⟨j, v, rfl⟩ := ha
  obtain ⟨i, hi⟩ := hparent j
  change e.index i = c.index j at hi
  change O.Child (L (K n)) (c.index j) at v
  let w : O.Child (L (K n)) (e.index i) := hi.symm ▸ v
  have ht := target_cast_child O B (L (K n)) _ _ hi v
  change ((O.toLevelEvolution B).tail (L (K n))).target 0 (e.index i) w =
    ((O.toLevelEvolution B).tail (L (K n))).target 0 (c.index j) v at ht
  have hpc : e.index i ∈ O.selectedNodes C (L ∘ K) n := by
    rw [hi]
    exact (OrderedSublevel.mem_range_ofFinset (O.selectedNodes C (L ∘ K) n) _).1 ⟨j, rfl⟩
  have hm := hend i w hpc
  have hE := he i w
  rw [ht] at hE
  have hlevels : L (K n) + 1 + gap = L (K n + 1 + strongGap K n) :=
    hgap.trans (congrArg L (strongGap_eq K hK n)).symm
  exact carrier_mem_of_heq O C hlevels _ _ hE hm

end OrderedForest
end BoringMilliken
