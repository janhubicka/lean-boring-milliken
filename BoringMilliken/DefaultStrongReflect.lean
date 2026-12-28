import BoringMilliken.NodeBoringReflect

/-! # Reflecting ambient boringness to a selected default tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- Each selected edge maps a node to an ambient descendant. -/
theorem defaultStrongEvolution_target_above (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card)
    (v : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).child n i) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    O.defaultStrongEvolutionNode B levels hlevels n i ≤
      O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := O.toLevelEvolution B
  let p := (O.selectedSublevel S levels n).index i
  let a := (F.tail (levels n)).target 0 p v
  have hnode := O.target_node B (levels n) p v
  change O.enum (levels n + 1) a = (singletonForest U).nextNode (O.enum (levels n) p) v at hnode
  have hchild : O.defaultStrongEvolutionNode B levels hlevels n i ≤ (O.enum (levels n + 1) a).2.1 := by
    change (O.enum (levels n) p).2.1 ≤ (O.enum (levels n + 1) a).2.1
    rw [hnode]
    exact v.2.le
  have hdefault := O.defaultNode_above B (levels n + 1) (O.enum (levels n + 1) a).2.1
    (O.enum (levels n + 1) a).2.2 (strongGap levels n)
  have he := O.defaultStrongEvolution_target_node B levels hlevels n i v
  change O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v) =
    O.defaultNode B (levels n + 1) (O.enum (levels n + 1) a).2.1
      (O.enum (levels n + 1) a).2.2 (strongGap levels n) at he
  exact hchild.trans (he.symm ▸ hdefault)

/-- The nodes along an induced path form an ambient ancestor chain. -/
theorem defaultStrongEvolution_path_ancestor (levels : Nat → Nat) (hlevels : StrictMono levels)
    (P : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).PathFamily)
    (a : Fin ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).width 0))
    (k l : Nat) (hkl : k ≤ l) :
    O.defaultStrongEvolutionNode B levels hlevels k (P.node a k) ≤
      O.defaultStrongEvolutionNode B levels hlevels l (P.node a l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
      have hn := O.defaultStrongEvolution_target_above B levels hlevels l (P.node a l) (P.child a l)
      have hs := P.step a l
      have hn' : O.defaultStrongEvolutionNode B levels hlevels l (P.node a l) ≤
          O.defaultStrongEvolutionNode B levels hlevels (l + 1) (P.node a (l + 1)) :=
        (congrArg (O.defaultStrongEvolutionNode B levels hlevels (l + 1)) hs).symm ▸ hn
      exact ih.trans hn'

private theorem induced_true_singleton {E : LevelEvolution} (P : E.PathFamily)
    (r : Fin (E.width 0)) (hr : ∀ a : Fin (E.width 0), a = r) (k : Nat) :
    P.induced (fun _ => True) k = Prescription.empty.insert (P.node r k) (P.child r k) := by
  classical
  funext j
  by_cases hj : P.node r k = j
  · subst j
    exact (P.induced_selected (fun _ => True) r trivial k).trans
      (Prescription.insert_self Prescription.empty (P.node r k) (P.child r k)).symm
  · have hnone : P.induced (fun _ => True) k j = none := by
      by_contra hn
      obtain ⟨a, _, ha⟩ := (P.induced_domain (fun _ => True) k j).1 hn
      rw [hr a] at ha
      exact hj ha
    exact hnone.trans ((Prescription.insert_ne Prescription.empty (P.node r k) j (P.child r k) hj).trans rfl).symm

/-- If a selected target is ambient boring, the selected incoming edge is
a boring singleton in the induced ordered system. -/
theorem defaultStrongEvolution_edge_boring_of_target (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card)
    (v : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).child n i)
    (hy : let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v))) :
    ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).safety n).boring
        (Prescription.empty.insert i v) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := O.toLevelEvolution B
  let e := O.selectedSublevel S levels n
  let p := e.index i
  let a := (F.tail (levels n)).target 0 p v
  have htarget := O.defaultStrongEvolution_target_node B levels hlevels n i v
  change O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v) =
    O.defaultNode B (levels n + 1) (O.enum (levels n + 1) a).2.1
      (O.enum (levels n + 1) a).2.2 (strongGap levels n) at htarget
  have hy' : O.NodeBoring B (O.defaultNode B (levels n + 1) (O.enum (levels n + 1) a).2.1
      (O.enum (levels n + 1) a).2.2 (strongGap levels n)) := htarget ▸ hy
  have hancestor := O.defaultNode_above B (levels n + 1) (O.enum (levels n + 1) a).2.1
    (O.enum (levels n + 1) a).2.2 (strongGap levels n)
  have hchild : O.NodeBoring B (O.enum (levels n + 1) a).2.1 :=
    O.nodeBoring_ancestor B hancestor hy'
  have hvambient : (B (levels n)).boring
      ((Prescription.empty : Prescription (O.Child (levels n))).insert p v) :=
    O.indexed_child_boring_of_nodeBoring B (levels n) p v hchild
  have hlift : (Prescription.empty.insert i v).liftSublevel e =
      (Prescription.empty : Prescription (O.Child (levels n))).insert p v := by
    have he := Prescription.liftSublevel_insert e
      (Prescription.empty : Prescription (fun j => O.Child (levels n) (e.index j))) i v
    exact he.trans (congrArg (fun (q : Prescription (O.Child (levels n))) => q.insert p v)
      (Prescription.liftSublevel_empty e))
  apply (O.strongEvolution_boring_iff B S levels hs hlevels n _).2
  exact (iff_of_eq (congrArg (B (levels n)).boring hlift)).2 hvambient


/-- On a one-coordinate default strong tree, a selected node is boring in
the ambient tree exactly when its selected root tuple is boring. -/
theorem defaultStrongEvolution_nodeBoring_iff (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (j : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels n j) ↔
      RootTuple.Boring E (fun _ => j) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let r := O.defaultStrongEvolutionRoot B levels hlevels
  have hone : E.width 0 = 1 := O.strongEvolution_width_zero S levels hs B hlevels
  have hr : ∀ a : Fin (E.width 0), a = r := by
    intro a
    apply Fin.ext
    have ha : a.val < E.width 0 := a.isLt
    have hb : r.val < E.width 0 := r.isLt
    have hw : E.width 0 ≤ 1 := le_of_eq hone
    have ha1 : a.val < 1 := lt_of_lt_of_le ha hw
    have hb1 : r.val < 1 := lt_of_lt_of_le hb hw
    omega
  constructor
  · intro hbor
    let f : Fin (E.width 0) → Option (Fin (E.width n)) := fun _ => some j
    let P := D.endpointPaths n f
    have hEnd : P.node r n = j := D.endpointPaths_spec n f r j rfl (hr (D.root n j))
    have hPathB : P.Boring (fun _ => True) n := by
      intro k hk
      have hanc := O.defaultStrongEvolution_path_ancestor B levels hlevels P r (k + 1) n (by omega)
      have hanc' : O.defaultStrongEvolutionNode B levels hlevels (k + 1) (P.node r (k + 1)) ≤
          O.defaultStrongEvolutionNode B levels hlevels n j := by
        rw [← hEnd]
        exact hanc
      have hkbor := O.nodeBoring_ancestor B hanc' hbor
      have hp := P.step r k
      have htarget : O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels (k + 1)
          (E.target k (P.node r k) (P.child r k))) :=
        (congrArg (O.defaultStrongEvolutionNode B levels hlevels (k + 1)) hp) ▸ hkbor
      have hsingle := O.defaultStrongEvolution_edge_boring_of_target B levels hlevels k
        (P.node r k) (P.child r k) htarget
      have he := induced_true_singleton P r hr k
      exact he.symm ▸ hsingle
    refine ⟨P, ?_, hPathB⟩
    intro a
    rw [hr a]
    exact hEnd
  · intro hb
    let x : E.BoringRootTuple n := ⟨fun _ => j, hb⟩
    exact O.defaultStrongEvolution_boringTuple_node B levels hlevels n x


/-- Root-tuple boringness in the selected one-tree evolution is exactly
ambient boringness of the represented node. -/
theorem defaultStrongEvolution_boring_iff_ambient (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).RootTuple n) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let r := O.defaultStrongEvolutionRoot B levels hlevels
    RootTuple.Boring E x ↔ O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels n (x r)) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let r := O.defaultStrongEvolutionRoot B levels hlevels
  have hone : E.width 0 = 1 := O.strongEvolution_width_zero S levels hs B hlevels
  have hr : ∀ a : Fin (E.width 0), a = r := by
    intro a
    apply Fin.ext
    have ha : a.val < E.width 0 := a.isLt
    have hb : r.val < E.width 0 := r.isLt
    have hw : E.width 0 ≤ 1 := le_of_eq hone
    have ha1 : a.val < 1 := lt_of_lt_of_le ha hw
    have hb1 : r.val < 1 := lt_of_lt_of_le hb hw
    omega
  constructor
  · intro hx
    exact O.defaultStrongEvolution_boringTuple_node B levels hlevels n ⟨x, hx⟩
  · intro hx
    have hconstant := (O.defaultStrongEvolution_nodeBoring_iff B levels hlevels n (x r)).1 hx
    have he : (fun _ => x r : E.RootTuple n) = x := by
      funext a
      rw [hr a]
    exact he ▸ hconstant

end OrderedForest
end BoringMilliken
