import BoringMilliken.RootBranchConditioning
import BoringMilliken.Examples

/-! A coupled two-root level system.  A fixed right-going edge at the first
root makes the right-going edge at the second root inadmissible. -/
namespace BoringMilliken.Examples

private abbrev coupledEvolution : LevelEvolution where
  width := fun _ => 2
  child := fun _ _ => Bool
  target := fun _ x _ => x
  target_order := by intro _ _ _ h _ _; exact h
  safety := fun _ => oneRight 2

private def coupledParents : coupledEvolution.ParentEdges where
  parent := fun _ y => y
  child := fun _ _ => false
  target_eq := by intro _ _; rfl

private def coupledPaths : coupledEvolution.PathFamily where
  node := fun x _ => x
  child := fun x _ => decide (x = 0)
  start := by intro _; rfl
  step := by intro _ _; rfl

private theorem coupledBranchBoring (k : Nat) :
    (coupledEvolution.safety k).boring
      (Prescription.empty.insert (coupledPaths.node 0 k) (coupledPaths.child 0 k)) := by
  intro x y hx hy
  have h (x : Fin 2) (hx : ((Prescription.empty : Prescription (fun _ : Fin 2 => Bool)).insert 0 true) x = some true) : x = 0 := by
    by_contra hn
    have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin 2 => Bool))
      0 x true (Ne.symm hn)
    have hz : ((Prescription.empty : Prescription (fun _ : Fin 2 => Bool)).insert 0 true) x = none := by
      simpa [Prescription.empty] using he
    rw [hz] at hx
    cases hx
  exact (h x hx).trans (h y hy).symm

private noncomputable def C : coupledEvolution.BranchConditioning :=
  coupledParents.branchConditioning coupledPaths 0 coupledBranchBoring

/-- The selected free root cannot take the right child, because the fixed
branch already takes it. -/
example : ∃ i : Fin (C.freeWidth 0),
    ¬ (C.freeEvolution.safety 0).boring
      ((Prescription.empty : Prescription (C.freeEvolution.child 0)).insert i true) := by
  have hm : (1 : Fin 2) ∈ coupledParents.rightRootNodes 0 0 := by
    apply (coupledParents.mem_rightRootNodes 0 0 1).2
    decide
  obtain ⟨i, hi⟩ :=
    (OrderedSublevel.mem_range_ofFinset (coupledParents.rightRootNodes 0 0) 1).2 hm
  change Fin (C.freeWidth 0) at i
  have hi' : (C.freeIndex 0).index i = (1 : Fin 2) := hi
  refine ⟨i, ?_⟩
  intro hf
  let f : Prescription (C.freeEvolution.child 0) := Prescription.empty.insert i true
  have hf' : (C.freeEvolution.safety 0).boring f := hf
  have hjoint := (C.freeEvolution_boring_iff 0 f).1 hf'
  let joint := (C.branchMap 0).overlay (f.liftSublevel (C.freeIndex 0))
  have hzero : joint 0 = some true := by
    apply Prescription.overlay_some
    exact C.branchMap_node 0
  have hone : joint 1 = some true := by
    rw [← hi']
    dsimp [joint]
    rw [Prescription.overlay_none (C.branchMap_free 0 i)]
    let g : Prescription (fun _ : Fin (C.freeWidth 0) => Bool) := f
    change @Prescription.liftSublevel (C.freeWidth 0) 2 (fun _ => Bool)
      (C.freeIndex 0) g ((C.freeIndex 0).index i) = some true
    rw [Prescription.liftSublevel_selected]
    exact Prescription.insert_self _ _ _
  exact no_two_rights joint hjoint (x := 0) (y := 1) (by decide) hzero hone

/-- The completion theorem applies after a nonzero starting level and for a
nontrivial length, simultaneously retaining the branch and free paths. -/
example :
    ∃ Q : (coupledEvolution.tail 2).PathFamily,
      Q.Boring (fun _ => True) 3 ∧
      (∀ k ≤ 3, Q.node (C.node 2) k = C.node (2 + k)) ∧
      (∀ a, ∀ k ≤ 3, Q.node ((C.freeIndex 2).index a) k =
        (C.freeIndex (2 + k)).index ((C.freeEvolution.tail 2).defaultPathFamily.node a k)) := by
  let F := C.freeEvolution.tail 2
  obtain ⟨Q, hQ, hb, hf, _⟩ := C.exists_full_ambient_with_branch_and_defaults
    2 F.defaultPathFamily (fun _ => True) 3 (F.defaultPathFamily_boring (fun _ => True) 3)
  exact ⟨Q, hQ, hb, fun a k hk => hf a trivial k hk⟩

end BoringMilliken.Examples
