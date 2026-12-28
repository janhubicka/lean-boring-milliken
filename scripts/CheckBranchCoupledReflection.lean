import BoringMilliken.BranchReflect
import BoringMilliken.RootBranchConditioning
import BoringMilliken.Examples

/-! A genuinely branching, two-root ordered evolution with a coupled safety
rule. The fixed branch goes right at level zero. If the other root also goes
right, the conditioned and ambient tuples are both non-boring. -/
namespace BoringMilliken.BranchCoupledReflectionExample
open LevelEvolution Examples

private abbrev E : LevelEvolution where
  width := fun k => 2 ^ (k + 1)
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := fun k => oneRight (2 ^ (k + 1))

private def D : E.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 2 ^ ((k + 1) + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 2 ^ (k + 1)
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [E, h]; omega
    · simp [E, h]; omega

private theorem target_injective (k : Nat) (i : Fin (E.width k)) :
    Function.Injective (E.target k i) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [E]

private def leftmost (k : Nat) : Fin (E.width k) :=
  ⟨0, by change 0 < 2 ^ (k + 1); exact Nat.pow_pos (by decide : 0 < 2)⟩

private theorem singleton_boring (n : Nat) (i : Fin n) (v : Bool) :
    (oneRight n).boring (Prescription.empty.insert i v) := by
  intro x y hx hy
  have h (z : Fin n) (hz : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = some true) : z = i := by
    by_contra hn
    have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin n => Bool))
      i z v (Ne.symm hn)
    have hz0 : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = none := by simpa [Prescription.empty] using he
    rw [hz0] at hz
    cases hz
  exact (h x hx).trans (h y hy).symm

private def maps : E.Maps := fun k =>
  Prescription.empty.insert (leftmost k) (decide (k = 0))

private noncomputable def P : E.PathFamily := E.completedPaths maps

private theorem P_boring (h : Nat) : P.Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths maps).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _
    (singleton_boring _ (leftmost k) (decide (k = 0)))) _

private theorem edge_boring (k : Nat) :
    (E.safety k).boring (Prescription.empty.insert (P.node 0 k) (P.child 0 k)) :=
  ParentEdges.path_edge_boring P 0 P_boring k

private noncomputable def C : E.BranchConditioning := D.branchConditioning P 0 edge_boring

private def y : E.RootTuple 1 := fun r => E.target 0 r true
private noncomputable def x : C.freeEvolution.RootTuple 1 := fun i => C.freeTarget 0 i true

private theorem cover : ∀ r : Fin (E.width 0),
    r = C.node 0 ∨ ∃ i, (C.freeIndex 0).index i = r := by
  intro r
  by_cases hr : r = 0
  · left
    exact hr
  · right
    have hlt : (0 : Fin (E.width 0)) < r := by
      have hn : r.val ≠ 0 := by intro h; exact hr (Fin.ext h)
      change 0 < r.val
      omega
    have hm : r ∈ D.rightRootNodes 0 0 := (D.mem_rightRootNodes 0 0 r).2 hlt
    exact (OrderedSublevel.mem_range_ofFinset (D.rightRootNodes 0 0) r).2 hm

private theorem branch_endpoint : y (C.node 0) = C.node 1 := by
  have hv : maps 0 0 = some true := by simp [maps, leftmost]
  have hc := (E.safety 0).completedChild_agrees (maps 0) 0 true hv
  change E.target 0 0 true = E.target 0 0 ((E.safety 0).completedChild (maps 0) 0)
  exact congrArg (E.target 0 0) hc.symm

private theorem free_endpoint (i : Fin (C.freeWidth 0)) :
    y ((C.freeIndex 0).index i) = (C.freeIndex 1).index (x i) :=
  (C.freeTarget_index 0 i true).symm

private theorem y_not_boring : ¬ y.Boring := by
  rintro ⟨Q, hQ, hbor⟩
  have hc0 : Q.child 0 0 = true := by
    apply target_injective 0 0
    have he := (Q.step 0 0).symm.trans (hQ 0)
    simpa [y, Q.start] using he
  have hc1 : Q.child 1 0 = true := by
    apply target_injective 0 1
    have he := (Q.step 1 0).symm.trans (hQ 1)
    simpa [y, Q.start] using he
  have h0 := Q.induced_selected (fun _ => True) 0 trivial 0
  have h1 := Q.induced_selected (fun _ => True) 1 trivial 0
  rw [Q.start, hc0] at h0
  rw [Q.start, hc1] at h1
  exact no_two_rights _ (hbor 0 (by omega)) (x := 0) (y := 1) (by decide) h0 h1

/-- The selected free right edge is rejected because of the branch edge. -/
example : ¬ x.Boring := by
  intro hx
  apply y_not_boring
  exact (C.free_boring_iff_ambient D target_injective 1 x y cover branch_endpoint free_endpoint).1 hx

/-- Conversely, any boring ambient tuple with this branch endpoint gives a
boring conditioned tuple, so the equivalence works in both directions. -/
example (z : E.RootTuple 1) (w : C.freeEvolution.RootTuple 1)
    (hb : z (C.node 0) = C.node 1)
    (hf : ∀ i, z ((C.freeIndex 0).index i) = (C.freeIndex 1).index (w i)) :
    w.Boring ↔ z.Boring :=
  C.free_boring_iff_ambient D target_injective 1 w z cover hb hf

end BoringMilliken.BranchCoupledReflectionExample
