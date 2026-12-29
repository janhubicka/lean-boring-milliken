import BoringMilliken.IndependentEdges

/-! # Complete a strong tree of good nodes in the whole ambient tree

Keep every prescribed continuation in the pruned kernel and choose
allowed paths in all other child cones. A continuation outside the
kernel cannot enter it later. -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree

namespace IndependentEdges
variable {U : AmbientTree} (A : IndependentEdges U)
  (S : StrongSubtree A.kernel.ambient)

def Kept (q : ℕ) (z : U) : Prop :=
  ∃ w : A.kernel.ambient, w ∈ S.sourceLevel q ∧ w.val = z

theorem kept_good {q : ℕ} {z : U} (hz : A.Kept S q z) : A.Good z := by
  obtain ⟨w,_,rfl⟩ := hz
  exact w.property

theorem kept_level {q : ℕ} {z : U} (hz : A.Kept S q z) : U.level z = S.levels q := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact (A.kernel.ambient_level w).symm.trans hw.2

/-- Choose a continuation with the desired level and allowed segment,
and retain it inside the chosen kernel frontier whenever its parent
was retained and its endpoint is good. -/
theorem lift_next_exists (q : ℕ) (x : U) (hx : U.level x = S.levels q)
    (y : U) (hxy : x ⋖ y) :
    ∃ z, U.level z = S.levels (q+1) ∧ A.Segment y z ∧
      (A.Kept S q x → A.Good z → A.Kept S (q+1) z) := by
  classical
  by_cases h : A.Kept S q x ∧ A.Good y
  · obtain ⟨w,hw,rfl⟩ := h.1
    let v : A.kernel.ambient := ⟨y,h.2⟩
    have hc : w ⋖ v := (A.kernel.covBy_iff w v).2 hxy
    obtain ⟨z,hz,_⟩ := S.successor_unique q w hw.1 hw.2 v hc
    exact ⟨z.val,(A.kernel.ambient_level z).symm.trans hz.2.1,
      A.good_segment z.property hz.2.2,fun _ _ => ⟨z,⟨hz.1,hz.2.1⟩,rfl⟩⟩
  · have hy : U.level y ≤ S.levels (q+1) := by
      rw [U.level_covBy hxy,hx]
      exact S.levels_strictMono (Nat.lt_succ_self q)
    obtain ⟨z,hz,hseg⟩ := A.exists_segment y hy
    refine ⟨z,hz,hseg,?_⟩
    intro hk hg
    exact False.elim (h ⟨hk,A.good_down hg hseg.1⟩)

noncomputable def liftSelection : SelectedStrongTree U where
  levels := S.levels
  levels_strict := S.levels_strictMono
  root := S.root.val
  root_level := (A.kernel.ambient_level S.root).symm.trans S.root_level
  next q x hx y hxy := (A.lift_next_exists S q x hx y hxy).choose
  next_level q x hx y hxy := (A.lift_next_exists S q x hx y hxy).choose_spec.1
  next_above q x hx y hxy := (A.lift_next_exists S q x hx y hxy).choose_spec.2.1.1

theorem liftSelection_next_segment (q : ℕ) (x : U) (hx : U.level x = S.levels q)
    (y : U) (hxy : x ⋖ y) :
    A.Segment y ((A.liftSelection S).next q x hx y hxy) :=
  (A.lift_next_exists S q x hx y hxy).choose_spec.2.1

theorem liftSelection_frontier_good (q : ℕ) {z : U}
    (hz : z ∈ (A.liftSelection S).frontier q) (hg : A.Good z) :
    A.Kept S q z := by
  induction q generalizing z with
  | zero =>
    rw [SelectedStrongTree.frontier_zero] at hz
    have he : z = S.root.val := hz
    exact ⟨S.root,⟨S.root_mem,S.root_level⟩,he.symm⟩
  | succ q ih =>
    obtain ⟨x,hx,y,hxy,rfl⟩ := ((A.liftSelection S).frontier_succ_iff q z).1 hz
    have hs := (A.lift_next_exists S q x ((A.liftSelection S).frontier_level q hx) y hxy).choose_spec.2
    exact hs.2 (ih hx (A.good_down hg (hxy.le.trans hs.1.1))) hg

/-- The completed actual strong tree. -/
noncomputable def liftStrong : StrongSubtree U := (A.liftSelection S).toStrongSubtree

theorem liftStrong_good (q : ℕ) {z : U}
    (hz : z ∈ (A.liftStrong S).sourceLevel q) (hg : A.Good z) :
    A.Kept S q z := by
  rw [liftStrong,SelectedStrongTree.toStrongSubtree_sourceLevel] at hz
  exact A.liftSelection_frontier_good S q hz hg

/-- Each child-continuation segment of the completed strong tree is
admissible, not just those emanating from good nodes. -/
theorem liftStrong_segment (q : ℕ) {x y z : U}
    (hx : x ∈ (A.liftStrong S).sourceLevel q) (hxy : x ⋖ y)
    (hz : z ∈ (A.liftStrong S).sourceLevel (q+1)) (hyz : y ≤ z) :
    A.Segment y z := by
  let C := A.liftSelection S
  have hx' : x ∈ C.frontier q := by rwa [liftStrong,SelectedStrongTree.toStrongSubtree_sourceLevel] at hx
  have hz' : z ∈ C.frontier (q+1) := by rwa [liftStrong,SelectedStrongTree.toStrongSubtree_sourceLevel] at hz
  let w := C.next q x (C.frontier_level q hx') y hxy
  have hw : w ∈ C.frontier (q+1) := (C.frontier_succ_iff q w).2 ⟨x,hx',y,hxy,rfl⟩
  obtain ⟨v,hv,hu⟩ := C.frontier_successor_unique q hx' y hxy
  have hzw := (hu z ⟨hz',hyz⟩).trans (hu w ⟨hw,C.next_above q x (C.frontier_level q hx') y hxy⟩).symm
  rw [hzw]
  exact A.liftSelection_next_segment S q x (C.frontier_level q hx') y hxy

end IndependentEdges
end BoringMilliken
