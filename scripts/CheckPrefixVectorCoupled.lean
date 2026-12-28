import BoringMilliken.PrefixConeVector
import BoringMilliken.Examples

/-! A genuinely coupled binary system with two different boring original
prefixes. The two entries of the original colour vector need not agree.
This checks the dependence of the vector on each branch's own prefix. -/
namespace BoringMilliken.PrefixVectorCoupledCheck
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

private def leftmost (k : Nat) : Fin (E.width k) :=
  ⟨0, by change 0 < 2 ^ (k + 1); exact Nat.pow_pos (by decide : 0 < 2)⟩

private theorem singleton_boring (n : Nat) (i : Fin n) (v : Bool) :
    (oneRight n).boring (Prescription.empty.insert i v) := by
  intro x y hx hy
  have h (z : Fin n) (hz : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = some true) : z = i := by
    by_contra hn
    have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin n => Bool))
      i z v (Ne.symm hn)
    have hz0 : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = none := by
      simpa [Prescription.empty] using he
    rw [hz0] at hz
    cases hz
  exact (h x hx).trans (h y hy).symm

private def maps (i : Fin 2) : E.Maps := fun k =>
  Prescription.empty.insert (leftmost k) (decide (i.val = 1 ∧ k = 0))

private noncomputable def P (i : Fin 2) : E.PathFamily := E.completedPaths (maps i)

private theorem P_boring (i : Fin 2) (h : Nat) : (P i).Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths (maps i)).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _
    (singleton_boring _ (leftmost k) (decide (i.val = 1 ∧ k = 0)))) _

private noncomputable def bases (i : Fin 2) : E.BoringRootTuple 1 :=
  ⟨fun a => (P i).node a 1, P i, (fun _ => rfl), P_boring i 1⟩

private def branches (i : Fin 2) : Fin ((E.tail 1).width 0) := ⟨i.val, by
  have hi := i.isLt
  change i.val < 4
  omega⟩

private theorem base_branch (i : Fin 2) : (bases i).1 0 = branches i := by
  have hv : maps i 0 0 = some (decide (i.val = 1)) := by simp [maps, leftmost]
  have hc := (E.safety 0).completedChild_agrees (maps i 0) 0 (decide (i.val = 1)) hv
  change E.target 0 0 ((E.safety 0).completedChild (maps i 0) 0) = branches i
  rw [hc]
  apply Fin.ext
  change 2 * 0 + (if decide (i.val = 1) then 1 else 0) = i.val
  simp only [Nat.mul_zero, Nat.zero_add]
  by_cases hi : i.val = 1
  · simp [hi]
  · have hb := i.isLt
    simp [hi]
    omega

private theorem base_free (i : Fin 2) : (bases i).1 1 = 2 := by
  have hn : maps i 0 1 = none := by simp [maps, leftmost, Prescription.insert, Prescription.empty]
  have hh := (E.safety 0).complete_missing (maps i 0) 1 hn
  rw [(E.safety 0).completedChild_spec] at hh
  have hc : (E.safety 0).completedChild (maps i 0) 1 = false := by
    exact Option.some.inj hh
  change E.target 0 1 ((E.safety 0).completedChild (maps i 0) 1) = 2
  rw [hc]
  rfl

private def rootTwo : Fin ((E.tail 1).width 0) := ⟨2, by change 2 < 4; decide⟩
private def roots : Finset (Fin ((E.tail 1).width 0)) := {rootTwo}

private theorem branch_left (i : Fin 2) : ∀ r ∈ roots, branches i < r := by
  intro r hr
  have he : r = rootTwo := by simpa [roots] using hr
  subst r
  change i.val < 2
  exact i.isLt

private def colour (h : Nat) (x : E.BoringRootTuple h) : Bool :=
  decide ((x.1 0).val % 2 = 1)

/-- Both prefixes have the same free coordinate and different distinguished
nodes; the color vector has distinct components even with coupled safety. -/
example (x : ((D.tail 1).rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple 0) :
    (∀ i, (bases i).1 1 = 2) ∧
    (E.rootSetPrefixColourVector (D.tail 1) bases roots branches branch_left colour 0 x) 0 = false ∧
    (E.rootSetPrefixColourVector (D.tail 1) bases roots branches branch_left colour 0 x) 1 = true := by
  have h0 := RootTuple.rootSetPrefixTuple_branch E (D.tail 1) (bases 0) roots (branches 0)
    (branch_left 0) 0 (base_branch 0) 0 x
  have h1 := RootTuple.rootSetPrefixTuple_branch E (D.tail 1) (bases 1) roots (branches 1)
    (branch_left 1) 0 (base_branch 1) 0 x
  refine ⟨base_free, ?_, ?_⟩
  · change decide (((RootTuple.rootSetPrefixTuple E (D.tail 1) (bases 0) roots (branches 0)
      (branch_left 0) 0 x).1 0).val % 2 = 1) = false
    rw [h0]
    rfl
  · change decide (((RootTuple.rootSetPrefixTuple E (D.tail 1) (bases 1) roots (branches 1)
      (branch_left 1) 0 x).1 0).val % 2 = 1) = true
    rw [h1]
    rfl

end BoringMilliken.PrefixVectorCoupledCheck
