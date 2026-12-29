import BoringMilliken.SelectedStrongTree
import BoringMilliken.DensityForestWalk
import Milliken.GeneralTree.Ancestry

/-! # Moving the last frontier of a strong prefix

An arbitrary extension of each last-level node to a common later level
preserves the strong prefix, and the altered finite prefix can be
extended to an infinite strong tree. -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree
open Density

attribute [local instance] Classical.propDecidable

/-- Preserve the first r levels and move the frontier with index r to n. -/
def terminalLevels (l : ℕ → ℕ) (r n : ℕ) (q : ℕ) : ℕ :=
  if q < r then l q else n + (q-r)

theorem terminalLevels_strict {l : ℕ → ℕ} (hl : StrictMono l)
    {r n : ℕ} (hn : l r ≤ n) : StrictMono (terminalLevels l r n) := by
  intro a b hab
  unfold terminalLevels
  split_ifs with ha hb hb
  · exact hl hab
  · have h := hl ha
    omega
  · omega
  · omega

/-- Every node has a continuation to any later level. -/
theorem exists_nodeContinuation (U : AmbientTree) (y : U) {n : ℕ} (hy : U.level y ≤ n) :
    ∃ z : U, U.level z = n ∧ y ≤ z := by
  induction n, hy using Nat.le_induction with
  | base => exact ⟨y,rfl,le_rfl⟩
  | succ n _ ih =>
    obtain ⟨z,hz,hyz⟩ := ih
    obtain ⟨w,hw⟩ := U.has_child z
    exact ⟨w,(U.level_covBy hw).trans (congrArg (·+1) hz),hyz.trans hw.le⟩

variable {U : AmbientTree} (S : StrongSubtree U) (l : ℕ → ℕ)
    (hs : S.levels = l) (r n : ℕ)
    (hn : l r ≤ n) (f : NodeLevel U (l r) → NodeLevel U n)
    (hf : ∀ x, x.val ≤ (f x).val)

/-- The target frontier at or before r: the earlier frontiers are
unchanged and the terminal one is the image of the original frontier. -/
def terminalTarget (q : ℕ) : Set U :=
  if q < r then S.sourceLevel q
  else {z | ∃ x : NodeLevel U (l r), x.val ∈ S.sourceLevel r ∧ z = (f x).val}

include hs in
theorem terminalTarget_root_exists :
    ∃ z : U, U.level z = terminalLevels l r n 0 ∧ z ∈ terminalTarget S l r n f 0 := by
  by_cases hr : 0 < r
  · refine ⟨S.root,?_,?_⟩
    · simpa [terminalLevels,hr,← hs] using S.root_level
    · simp [terminalTarget,hr,StrongSubtree.sourceLevel_zero_eq_singleton]
  · have he : r = 0 := by omega
    subst r
    let x : NodeLevel U (l 0) := ⟨S.root,S.root_level.trans (congrFun hs 0)⟩
    refine ⟨(f x).val,by simpa [terminalLevels] using (f x).property,?_⟩
    simp only [terminalTarget,lt_self_iff_false,ite_false,Set.mem_ofPred_eq]
    exact ⟨x,by simp [x,StrongSubtree.sourceLevel_zero_eq_singleton],rfl⟩

include hs hn hf in
/-- A suitable successor is always available, and at the protected
frontiers it can be chosen in the prescribed target. -/
theorem terminalTarget_next_exists (q : ℕ) (x : U)
    (hx : U.level x = terminalLevels l r n q) (y : U) (hxy : x ⋖ y) :
    ∃ z : U, U.level z = terminalLevels l r n (q+1) ∧ y ≤ z ∧
      (q+1 ≤ r → x ∈ terminalTarget S l r n f q →
        z ∈ terminalTarget S l r n f (q+1)) := by
  by_cases hq : q+1 ≤ r ∧ x ∈ terminalTarget S l r n f q
  · have hqr : q < r := by omega
    have hmem : x ∈ S.sourceLevel q := by simpa [terminalTarget,hqr] using hq.2
    obtain ⟨v,hv,_⟩ := S.successor_unique q x hmem.1 hmem.2 y hxy
    by_cases hlt : q+1 < r
    · refine ⟨v,?_,hv.2.2,?_⟩
      · simpa [terminalLevels,hlt,← hs] using hv.2.1
      · intro _ _
        simpa [terminalTarget,hlt] using (show v ∈ S.sourceLevel (q+1) from ⟨hv.1,hv.2.1⟩)
    · have he : q+1 = r := by omega
      let a : NodeLevel U (l r) := ⟨v,hv.2.1.trans ((congrFun hs (q+1)).trans (congrArg l he))⟩
      refine ⟨(f a).val,?_,hv.2.2.trans (hf a),?_⟩
      · simp [terminalLevels,he,(f a).property]
      · intro _ _
        simp only [terminalTarget,hlt,ite_false,Set.mem_ofPred_eq]
        exact ⟨a,he ▸ (show v ∈ S.sourceLevel (q+1) from ⟨hv.1,hv.2.1⟩),rfl⟩
  · have hy : U.level y ≤ terminalLevels l r n (q+1) := by
      rw [U.level_covBy hxy,hx]
      exact (terminalLevels_strict (hs ▸ S.levels_strictMono) hn) (Nat.lt_succ_self q)
    obtain ⟨z,hz,hyz⟩ := exists_nodeContinuation U y hy
    exact ⟨z,hz,hyz,fun a b => False.elim (hq ⟨a,b⟩)⟩

noncomputable def terminalSelection : SelectedStrongTree U where
  levels := terminalLevels l r n
  levels_strict := terminalLevels_strict (hs ▸ S.levels_strictMono) hn
  root := (terminalTarget_root_exists S l hs r n f).choose
  root_level := (terminalTarget_root_exists S l hs r n f).choose_spec.1
  next q x hx y hxy := (terminalTarget_next_exists S l hs r n hn f hf q x hx y hxy).choose
  next_level q x hx y hxy := (terminalTarget_next_exists S l hs r n hn f hf q x hx y hxy).choose_spec.1
  next_above q x hx y hxy := (terminalTarget_next_exists S l hs r n hn f hf q x hx y hxy).choose_spec.2.1

theorem terminalSelection_frontier_subset (q : ℕ) (hq : q ≤ r) :
    (terminalSelection S l hs r n hn f hf).frontier q ⊆ terminalTarget S l r n f q := by
  induction q with
  | zero =>
    intro z hz
    rw [SelectedStrongTree.frontier_zero] at hz
    have he : z = (terminalSelection S l hs r n hn f hf).root := hz
    rw [he]
    exact (terminalTarget_root_exists S l hs r n f).choose_spec.2
  | succ q ih =>
    intro z hz
    obtain ⟨x,hx,y,hxy,rfl⟩ := ((terminalSelection S l hs r n hn f hf).frontier_succ_iff q z).1 hz
    exact (terminalTarget_next_exists S l hs r n hn f hf q x
      ((terminalSelection S l hs r n hn f hf).frontier_level q hx) y hxy).choose_spec.2.2 hq
      (ih (Nat.le_of_succ_le hq) hx)

end BoringMilliken
