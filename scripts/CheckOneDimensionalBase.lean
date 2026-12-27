import BoringMilliken.OneDimensionalBase
import BoringMilliken.Examples

namespace BoringMilliken.OneDimensionalExample
open LevelEvolution

/-- A binary tree with at most one right-going choice per level. -/
abbrev E : LevelEvolution where
  width := fun k => 2 ^ k
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := fun k => Examples.oneRight (2 ^ k)

def D : E.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 2 ^ (k + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 2 ^ k
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [E, h]; omega
    · simp [E, h]; omega

example : ¬ (Examples.oneRight 2).Independent := Examples.oneRight_not_independent

def colour (n : Nat) (x : E.BoringRootTuple n) : Bool :=
  decide ((x.1 (0 : Fin (E.width 0))).val = 0)

theorem default_zero_iff (n : Nat) (x : Fin (E.width n)) (h : Nat) :
    ((E.tail n).defaultPath x h).val = 0 ↔ x.val = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
      let F := E.tail n
      have hs := F.defaultPath_step (show Fin (F.width 0) from x) h
      change ((F.defaultPath x (h + 1)).val = 0 ↔ x.val = 0)
      rw [hs]
      change 2 * ((E.tail n).defaultPath x h).val + 0 = 0 ↔ x.val = 0
      omega

theorem default_stable : ∀ n (x : E.BoringRootTuple n) h,
    colour (n + h) (RootTuple.defaultImage E (h := h) x) = colour n x := by
  intro n x h
  change decide (((E.tail n).defaultPath (x.1 0) h).val = 0) = decide ((x.1 0).val = 0)
  by_cases hx : (x.1 0).val = 0
  · simp [hx, (default_zero_iff n (x.1 0) h).2 hx]
  · have hy : ((E.tail n).defaultPath (x.1 0) h).val ≠ 0 := by
      intro hz
      exact hx ((default_zero_iff n (x.1 0) h).1 hz)
    simp [hx, hy]

noncomputable def rootTuple : E.BoringRootTuple 0 :=
  ⟨fun a => a, E.defaultPathFamily, (by intro a; rfl), (by intro k hk; omega)⟩

noncomputable def leftTuple : E.BoringRootTuple 1 :=
  RootTuple.defaultImage E (h := 1) rootTuple

def rightMaps : E.Maps := fun _ _ => some true
noncomputable def rightPaths : E.PathFamily := E.completedPaths rightMaps

theorem right_first : rightPaths.node 0 1 = (1 : Fin (E.width 1)) := by
  have hc : rightPaths.child 0 0 = true := by
    change (E.safety 0).completedChild (rightMaps 0) (E.walk rightMaps 0 0) = true
    exact (E.safety 0).completedChild_agrees (rightMaps 0) 0 true rfl
  have hs := rightPaths.step 0 0
  rw [rightPaths.start, hc] at hs
  exact hs

theorem right_boring : rightPaths.Boring (fun _ => True) 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  change Examples.AtMostOneRight (rightPaths.induced (fun _ => True) 0)
  intro a b ha hb
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  change a.val < 1 at ha
  change b.val < 1 at hb
  omega

noncomputable def rightTuple : E.BoringRootTuple 1 :=
  ⟨fun a => rightPaths.node a 1, rightPaths, (by intro a; rfl), right_boring⟩

example : colour 1 leftTuple = true := by
  change decide (((E.tail 0).defaultPath (0 : Fin (E.width 0)) 1).val = 0) = true
  have hz := (default_zero_iff 0 (0 : Fin (E.width 0)) 1).2 rfl
  simp [hz]

example : colour 1 rightTuple = false := by
  change decide ((rightPaths.node 0 1).val = 0) = false
  rw [right_first]
  decide

/-- The checked base-case construction applies to a coupled safety system
and a nontrivial, default-stable colouring. -/
example : ∃ (m : Nat) (base : E.BoringRootTuple m) (c : Bool),
    RootTuple.HasHomogeneous E D m base colour 1 c :=
  E.one_dimensional_somewhereDense_of_defaultStep D rfl colour (fun n x => default_stable n x 1)

end BoringMilliken.OneDimensionalExample
