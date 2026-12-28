import BoringMilliken.StrongReflectPaths
import BoringMilliken.GenericThinPaths

/-! # Ancestor geometry of selected product-tree paths -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem ancestor_cast_right {k s t : Nat} (he : s = t)
    (x : T.Level k) (z : Fin (O.width s)) :
    T.Ancestor x (O.enum t (O.castLevel he z)) ↔ T.Ancestor x (O.enum s z) := by
  cases he
  rfl

/-- The selected target lies above the specified ambient immediate child. -/
theorem strongEvolution_child_ancestor (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n))
    (v : (O.strongEvolution B S levels hs hlevels).child n i) :
    T.Ancestor
      (T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v)
      (O.enum (levels (n + 1)) ((O.selectedSublevel S levels (n + 1)).index
        ((O.strongEvolution B S levels hs hlevels).target n i v))) := by
  change T.Ancestor _ (O.enum (levels (n + 1))
    ((O.selectedSublevel S levels (n + 1)).index
      (O.strongEvolutionTarget B S levels hs hlevels n i v)))
  rw [O.strongEvolutionTarget_index B S levels hs hlevels n i v]
  apply (O.ancestor_cast_right (strongGap_eq levels hlevels n) _ _).2
  exact O.strongChildIndex_extends B S levels hs n (strongGap levels n)
    (strongGap_eq levels hlevels n) i v

/-- Each selected edge maps a node to an ambient descendant. -/
theorem strongEvolution_target_ancestor (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n))
    (v : (O.strongEvolution B S levels hs hlevels).child n i) :
    T.Ancestor (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
      (O.enum (levels (n + 1)) ((O.selectedSublevel S levels (n + 1)).index
        ((O.strongEvolution B S levels hs hlevels).target n i v))) :=
  T.ancestor_trans (T.ancestor_next _ v)
    (O.strongEvolution_child_ancestor B S levels hs hlevels n i v)

/-- Nodes along a selected path form an ambient ancestor chain. -/
theorem strongEvolution_path_ancestor
    (P : (O.strongEvolution B S levels hs hlevels).PathFamily)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (k l : Nat) (hkl : k ≤ l) :
    T.Ancestor (O.enum (levels k) ((O.selectedSublevel S levels k).index (P.node a k)))
      (O.enum (levels l) ((O.selectedSublevel S levels l).index (P.node a l))) := by
  induction l, hkl using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ l hkl ih =>
      have h := O.strongEvolution_target_ancestor B S levels hs hlevels l (P.node a l) (P.child a l)
      have hp := P.step a l
      rw [← hp] at h
      exact T.ancestor_trans ih h

/-- Nodes on an ambient path form an ancestor chain. -/
theorem ambient_path_ancestor (Q : (O.toLevelEvolution B).PathFamily)
    (a : Fin ((O.toLevelEvolution B).width 0)) (k l : Nat) (hkl : k ≤ l) :
    T.Ancestor (O.enum k (Q.node a k)) (O.enum l (Q.node a l)) := by
  induction l, hkl using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ l hkl ih =>
      have h : O.enum (l + 1) (Q.node a (l + 1)) =
          T.nextNode (O.enum l (Q.node a l)) (Q.child a l) := by
        rw [Q.step]
        exact O.target_node B l _ _
      rw [h]
      exact T.ancestor_trans ih (T.ancestor_next _ _)

/-- Selected and ambient paths ending at the same nodes agree at every
earlier selected level. -/
theorem strongEvolution_path_nodes_of_endpoints
    (P : (O.strongEvolution B S levels hs hlevels).PathFamily)
    (Q : (O.toLevelEvolution B).PathFamily)
    (roots : Fin ((O.strongEvolution B S levels hs hlevels).width 0) →
      Fin ((O.toLevelEvolution B).width 0))
    (h : Nat)
    (hend : ∀ a, (O.selectedSublevel S levels h).index (P.node a h) =
      Q.node (roots a) (levels h))
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (k : Nat) (hk : k ≤ h) :
    (O.selectedSublevel S levels k).index (P.node a k) = Q.node (roots a) (levels k) := by
  have hp := O.strongEvolution_path_ancestor B S levels hs hlevels P a k h hk
  have hq := O.ambient_path_ancestor B Q (roots a) (levels k) (levels h) (hlevels.monotone hk)
  rw [hend a] at hp
  apply (O.enum (levels k)).injective
  exact T.ancestor_unique _ _ _ hp hq

/-- Matching endpoints also force the same ambient immediate child at each
earlier selected level. -/
theorem strongEvolution_path_children_of_endpoints
    (P : (O.strongEvolution B S levels hs hlevels).PathFamily)
    (Q : (O.toLevelEvolution B).PathFamily)
    (roots : Fin ((O.strongEvolution B S levels hs hlevels).width 0) →
      Fin ((O.toLevelEvolution B).width 0))
    (h : Nat)
    (hend : ∀ a, (O.selectedSublevel S levels h).index (P.node a h) =
      Q.node (roots a) (levels h))
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (k : Nat) (hk : k < h) :
    HEq (P.child a k) (Q.child (roots a) (levels k)) := by
  have hp := O.strongEvolution_child_ancestor B S levels hs hlevels k (P.node a k) (P.child a k)
  rw [← P.step a k] at hp
  have htail := O.strongEvolution_path_ancestor B S levels hs hlevels P a (k + 1) h (by omega)
  have hp' := T.ancestor_trans hp htail
  rw [hend a] at hp'
  have hlevel : levels k + 1 ≤ levels h := by
    have hh := hlevels hk
    omega
  have hq := O.ambient_path_ancestor B Q (roots a) (levels k + 1) (levels h) hlevel
  have hqnode : O.enum (levels k + 1) (Q.node (roots a) (levels k + 1)) =
      T.nextNode (O.enum (levels k) (Q.node (roots a) (levels k)))
        (Q.child (roots a) (levels k)) := by
    rw [Q.step]
    exact O.target_node B (levels k) _ _
  rw [hqnode] at hq
  have hc := T.ancestor_unique _ _ _ hp' hq
  have ht : (O.toLevelEvolution B).target (levels k)
      ((O.selectedSublevel S levels k).index (P.node a k)) (P.child a k) =
      (O.toLevelEvolution B).target (levels k) (Q.node (roots a) (levels k))
        (Q.child (roots a) (levels k)) := by
    apply (O.enum (levels k + 1)).injective
    exact (O.target_node B (levels k) ((O.selectedSublevel S levels k).index (P.node a k))
      (P.child a k)).trans (hc.trans
        (O.target_node B (levels k) (Q.node (roots a) (levels k)) (Q.child (roots a) (levels k))).symm)
  have hpair : (⟨(O.selectedSublevel S levels k).index (P.node a k), P.child a k⟩ :
      Σ x : Fin ((O.toLevelEvolution B).width (levels k)), (O.toLevelEvolution B).child (levels k) x) =
      ⟨Q.node (roots a) (levels k), Q.child (roots a) (levels k)⟩ :=
    O.edge_targets_injective B (levels k) ht
  exact (Sigma.mk.inj hpair).2

/-- If corresponding selected and ambient paths share endpoints and the
ambient paths are jointly boring, the selected paths are jointly boring. -/
theorem strongEvolution_path_boring_of_endpoints
    (P : (O.strongEvolution B S levels hs hlevels).PathFamily)
    (Q : (O.toLevelEvolution B).PathFamily)
    (roots : Fin ((O.strongEvolution B S levels hs hlevels).width 0) →
      Fin ((O.toLevelEvolution B).width 0))
    (h : Nat)
    (hend : ∀ a, (O.selectedSublevel S levels h).index (P.node a h) =
      Q.node (roots a) (levels h))
    (hQ : Q.Boring (fun _ => True) (levels h)) : P.Boring (fun _ => True) h := by
  apply O.strongEvolution_path_boring_of_aligned B S levels hs hlevels P Q roots h
  · intro a k hk
    exact O.strongEvolution_path_nodes_of_endpoints B S levels hs hlevels P Q roots h hend a k (by omega)
  · intro a k hk
    exact O.strongEvolution_path_children_of_endpoints B S levels hs hlevels P Q roots h hend a k hk
  · exact hQ

end OrderedForest
end BoringMilliken
