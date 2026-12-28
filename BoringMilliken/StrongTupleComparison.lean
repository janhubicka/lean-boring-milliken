import BoringMilliken.StrongPathGeometry
import BoringMilliken.StrongFullLift
import BoringMilliken.ProductAssembly

/-! # Comparing selected and ambient boring product tuples -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem selectedIndex_heq {s t : Nat} (he : s = t)
    (i : Fin (O.selectedNodes S levels s).card) (j : Fin (O.selectedNodes S levels t).card)
    (hij : HEq i j) : HEq ((O.selectedSublevel S levels s).index i)
      ((O.selectedSublevel S levels t).index j) := by
  cases he
  cases hij
  rfl

/-- Decoding a selected node to its selected root preserves its original
forest coordinate. -/
theorem strongEvolution_decodedRoot_coord (n : Nat)
    (j : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :
    let D := O.strongEvolutionParentEdges B S levels hs hlevels
    O.strongRootCoord S levels (D.root n j) =
      (O.enum (levels n) ((O.selectedSublevel S levels n).index j)).1 := by
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let a := D.root n j
  let f : Fin (E.width 0) → Option (Fin (E.width n)) := fun _ => some j
  let P := D.endpointPaths n f
  have hend : P.node a n = j := D.endpointPaths_spec n f a j rfl rfl
  have hanc := O.strongEvolution_path_ancestor B S levels hs hlevels P a 0 n (Nat.zero_le _)
  rw [P.start, hend] at hanc
  exact hanc.1

/-- Read selected root indices as the corresponding original roots and
selected nodes as their original ambient level indices. -/
noncomputable def strongRootTupleToAmbient (n : Nat)
    (x : (O.strongEvolution B S levels hs hlevels).RootTuple n) :
    (O.toLevelEvolution B).RootTuple (levels n) :=
  fun a => (O.selectedSublevel S levels n).index
    (x ((O.strongRootToAmbient S levels hs B hlevels).symm a))

@[simp] theorem strongRootTupleToAmbient_apply (n : Nat)
    (x : (O.strongEvolution B S levels hs hlevels).RootTuple n)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0)) :
    O.strongRootTupleToAmbient B S levels hs hlevels n x
      (O.strongRootToAmbient S levels hs B hlevels a) =
      (O.selectedSublevel S levels n).index (x a) := by
  change (O.selectedSublevel S levels n).index
    (x ((O.strongRootToAmbient S levels hs B hlevels).symm
      (O.strongRootToAmbient S levels hs B hlevels a))) = _
  rw [Equiv.symm_apply_apply]

/-- An ambient-boring tuple of selected nodes is boring in the selected
evolution. The argument retains the joint prescription at each level and
does not assume the strong-subtree boundary maps are boring. -/
theorem strongRootTuple_boring_of_ambient (n : Nat)
    (x : (O.strongEvolution B S levels hs hlevels).RootTuple n)
    (hx : (O.strongRootTupleToAmbient B S levels hs hlevels n x).Boring) :
    x.Boring := by
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let roots := O.strongRootToAmbient S levels hs B hlevels
  obtain ⟨Q, hQend, hQbor⟩ := hx
  have hend (a : Fin (E.width 0)) :
      (O.selectedSublevel S levels n).index (x a) = Q.node (roots a) (levels n) := by
    have h := hQend (roots a)
    change Q.node (roots a) (levels n) =
      O.strongRootTupleToAmbient B S levels hs hlevels n x (roots a) at h
    rw [O.strongRootTupleToAmbient_apply B S levels hs hlevels n x a] at h
    exact h.symm
  have hroot (a : Fin (E.width 0)) : D.root n (x a) = a := by
    apply (O.strongRootCoord_bijective S levels hs).1
    have hc := O.strongEvolution_decodedRoot_coord B S levels hs hlevels n (x a)
    have ha := O.ambient_path_ancestor B Q (roots a) 0 (levels n) (Nat.zero_le _)
    rw [Q.start, ← hend a] at ha
    have hr : (O.enum 0 (roots a)).1 = O.strongRootCoord S levels a := by
      change O.rootIndexEquiv (roots a) = _
      exact O.strongRootToAmbient_coord S levels hs B hlevels a
    exact hc.trans (ha.1.symm.trans hr)
  let f : Fin (E.width 0) → Option (Fin (E.width n)) := fun a => some (x a)
  let P := D.endpointPaths n f
  have hp (a : Fin (E.width 0)) : P.node a n = x a :=
    D.endpointPaths_spec n f a (x a) rfl (hroot a)
  have hpend (a : Fin (E.width 0)) :
      (O.selectedSublevel S levels n).index (P.node a n) = Q.node (roots a) (levels n) := by
    rw [hp a]
    exact hend a
  exact ⟨P, hp, O.strongEvolution_path_boring_of_endpoints B S levels hs hlevels P Q roots n hpend hQbor⟩

/-- The original ambient tuple consisting of all selected subtree roots. -/
noncomputable def strongAmbientRootTuple :
    (O.toLevelEvolution B).RootTuple (levels 0) :=
  O.strongRootTupleToAmbient B S levels hs hlevels 0 (fun a => a)

/-- For boring boundary maps and a boring selected-root tuple, any boring
selected tuple is also boring in the original forest. -/
theorem strongRootTuple_ambient_boring_of_boring
    (hroot : (O.strongAmbientRootTuple B S levels hs hlevels).Boring)
    (hbound : ∀ n, let h := strongGap levels n
      let hh := strongGap_eq levels hlevels n
      (O.strongBoundaryMap B S levels hs n h hh).Boring B)
    (n : Nat) (x : (O.strongEvolution B S levels hs hlevels).RootTuple n)
    (hx : x.Boring) : (O.strongRootTupleToAmbient B S levels hs hlevels n x).Boring := by
  let E := O.strongEvolution B S levels hs hlevels
  let G := O.toLevelEvolution B
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let root := O.strongAmbientRootTuple B S levels hs hlevels
  obtain ⟨P, hPend, hPbor⟩ := hx
  let he : E.tail 0 = E := E.tail_zero
  let Q : (E.tail 0).PathFamily := he.symm ▸ P
  have hQbor : Q.Boring (fun _ => True) n := transport_path_boring_full he P n hPbor
  obtain ⟨R, hRbor, hRend⟩ := O.strongEvolution_fullLift B S levels hs hlevels hbound 0 Q n hQbor
  let off := strongOffset levels 0 n
  let z : G.RootTuple (levels 0 + off) := fun a => R.node (root a) off
  have hz : z.Boring := RootTuple.boring_image G hroot R hRbor
  have hlev : levels 0 + off = levels n := by
    simpa only [off, Nat.zero_add] using strongOffset_level levels hlevels 0 n
  have htuple : HEq z (O.strongRootTupleToAmbient B S levels hs hlevels n x) := by
    apply Function.hfunext rfl
    intro a b hab
    cases hab
    let i := roots.symm a
    have hrootidx : root a = (O.selectedSublevel S levels 0).index i := rfl
    change HEq (R.node (root a) off) ((O.selectedSublevel S levels n).index (x i))
    rw [hrootidx]
    have hR := hRend i
    have hQ := transport_path_node he P i i HEq.rfl n
    have hQ' : HEq (Q.node i n) (x i) := hQ.trans (heq_of_eq (hPend i))
    have heidx := O.selectedIndex_heq S levels (Nat.zero_add n) (Q.node i n) (x i) hQ'
    exact hR.trans heidx
  exact (RootTuple.boring_heq rfl hlev htuple).1 hz

/-- The induced and ambient notions of a boring product tuple agree on
every selected level of a boring synchronized strong product subtree. -/
theorem strongRootTuple_boring_iff_ambient
    (hroot : (O.strongAmbientRootTuple B S levels hs hlevels).Boring)
    (hbound : ∀ n, let h := strongGap levels n
      let hh := strongGap_eq levels hlevels n
      (O.strongBoundaryMap B S levels hs n h hh).Boring B)
    (n : Nat) (x : (O.strongEvolution B S levels hs hlevels).RootTuple n) :
    x.Boring ↔ (O.strongRootTupleToAmbient B S levels hs hlevels n x).Boring :=
  ⟨O.strongRootTuple_ambient_boring_of_boring B S levels hs hlevels hroot hbound n x,
    O.strongRootTuple_boring_of_ambient B S levels hs hlevels n x⟩

end OrderedForest
end BoringMilliken
