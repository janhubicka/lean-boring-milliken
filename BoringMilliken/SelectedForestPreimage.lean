import BoringMilliken.SelectedForestPaths

/-! # Pulling selected tuples back through the generating boundary paths -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (levels : Nat → Nat) (hlevels : StrictMono levels)
  (root : O.BoringProductTuple B (levels 0))
  (P : ∀ n, ((O.toLevelEvolution B).tail (levels n + 1)).PathFamily)
  (hP : ∀ n, (P n).Boring (fun _ => True) (strongGap levels n))

private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq z (O.castLevel he z) := by
  cases he
  rfl

include hP in
/-- Every boring tuple on a later selected level is the image of a jointly
boring ambient tuple under the corresponding boundary path. Each source
coordinate is also above the selected root of its own tree. -/
theorem selectedForestPaths_boring_preimage (n : Nat)
    (x : (O.strongEvolution B (O.selectedForestPaths B levels hlevels root P) levels
      (O.selectedForestPaths_levels B levels hlevels root P) hlevels).BoringRootTuple (n + 1)) :
    let S := O.selectedForestPaths B levels hlevels root P
    let hs := O.selectedForestPaths_levels B levels hlevels root P
    let G := O.toLevelEvolution B
    let gap := strongGap levels n
    ∃ y : G.BoringRootTuple (levels n + 1),
      HEq (fun b => (P n).node (y.1 b) gap : G.RootTuple ((levels n + 1) + gap))
        (O.strongRootTupleToAmbient B S levels hs hlevels (n + 1) x.1) ∧
      ∀ b, T.Ancestor (O.enum (levels 0)
        (O.strongAmbientRootTuple B S levels hs hlevels b))
        (O.enum (levels n + 1) (y.1 b)) := by
  let S := O.selectedForestPaths B levels hlevels root P
  let hs := O.selectedForestPaths_levels B levels hlevels root P
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let G := O.toLevelEvolution B
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let e := O.selectedSublevel S levels n
  let gap := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let w : G.RootTuple (levels n + 1) := fun b =>
    let a := roots.symm b
    let j := x.1 a
    (G.tail (levels n)).target 0 (e.index (D.parent n j)) (D.child n j)
  have htuple : HEq (fun b => (P n).node (w b) gap : G.RootTuple ((levels n + 1) + gap))
      (O.strongRootTupleToAmbient B S levels hs hlevels (n + 1) x.1) := by
    apply Function.hfunext rfl
    intro b c hbc
    cases hbc
    let a := roots.symm b
    let j := x.1 a
    let i := D.parent n j
    let v := D.child n j
    let z := O.strongChildIndex B S levels hs n gap hh i v
    have hz : (O.strongBoundaryMap B S levels hs n gap hh).endpoint (w b) = some z :=
      O.strongChildIndex_spec B S levels hs n gap hh i v
    have hp := O.selectedForestPaths_boundary_endpoint B levels hlevels root P n (w b) z hz
    have hi := O.strongEvolutionTarget_index B S levels hs hlevels n i v
    have ht := D.target_eq n j
    have he : HEq ((P n).node (w b) gap)
        ((O.selectedSublevel S levels (n + 1)).index j) := by
      have h := (heq_of_eq hp).trans ((O.castLevel_heq hh z).trans (heq_of_eq hi.symm))
      change E.target n i v = j at ht
      change HEq ((P n).node (w b) gap)
        ((O.selectedSublevel S levels (n + 1)).index (E.target n i v)) at h
      rw [ht] at h
      exact h
    exact he
  have hS := O.selectedForestPaths_boring B levels hlevels root P hP
  have hxambient := (O.strongRootTuple_boring_iff_ambient B S levels hs hlevels
    hS.ambient_root_boring hS.boundary_boring (n + 1) x.1).1 x.2
  have himage := (RootTuple.boring_heq rfl hh htuple).2 hxambient
  have hw : w.Boring := (RootTuple.boring_image_iff G (O.parentEdges B) w (P n)
    (fun _ => True) (hP n) (fun _ => trivial)).1 himage
  refine ⟨⟨w, hw⟩, htuple, ?_⟩
  obtain ⟨Q, hQend, _⟩ := x.2
  intro b
  let a := roots.symm b
  let j := x.1 a
  let i := D.parent n j
  let v := D.child n j
  have hprev : i = Q.node a n := by
    change D.parent n (x.1 a) = Q.node a n
    rw [← hQend a, Q.step, D.parent_target]
  have ha := O.strongEvolution_path_ancestor B S levels hs hlevels Q a 0 n (Nat.zero_le _)
  rw [Q.start, ← hprev] at ha
  have hnext := T.ancestor_next (O.enum (levels n) (e.index i)) v
  have htarget := O.target_node B (levels n) (e.index i) v
  change O.enum (levels n + 1) (w b) = T.nextNode (O.enum (levels n) (e.index i)) v at htarget
  rw [← htarget] at hnext
  exact T.ancestor_trans ha hnext

end OrderedForest
end BoringMilliken
