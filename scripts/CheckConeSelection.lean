import BoringMilliken.RootSetDefaultVector
import BoringMilliken.ForestConeSelection
import BoringMilliken.Examples

/-! Three genuinely branching roots with coupled at-most-one-right safety.
Two default branches to the left share exactly the same right-hand cone. -/
namespace BoringMilliken.ConeSelectionCheck
open LevelEvolution Examples

private abbrev E : LevelEvolution where
  width := fun k => 3 * 2 ^ k
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := fun k => oneRight (3 * 2 ^ k)

private def D : E.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 3 * 2 ^ (k + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 3 * 2 ^ k
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [E, h]; omega
    · simp [E, h]; omega

private def rootTwo : Fin (E.width 0) := ⟨2, by decide⟩
private def roots : Finset (Fin (E.width 0)) := {rootTwo}
private def branch (i : Fin 2) : Fin (E.width 0) := ⟨i.val, by
  change i.val < 3
  have := i.isLt
  omega⟩
private theorem branch_left (i : Fin 2) : ∀ r ∈ roots, branch i < r := by
  intro r hr
  have hr' : r = rootTwo := by simpa [roots] using hr
  subst r
  change i.val < 2
  exact i.isLt

/-- The selected roots consist of the third root alone. -/
example (z : Fin (E.width 0)) : z ∈ D.rootSetNodes roots 0 ↔ z = rootTwo := by
  constructor
  · intro hz
    have hz' := (D.mem_rootSetNodes roots 0 z).1 hz
    change z ∈ roots at hz'
    simpa [roots] using hz'
  · intro hz
    apply (D.mem_rootSetNodes roots 0 z).2
    change z ∈ roots
    simpa [roots] using hz

/-- Both branches, despite having different roots, share the exact same
unconditioned free cone evolution. -/
example (i j : Fin 2) :
    (D.rootSetDefaultBranch roots (branch i) (branch_left i)).unconditionedFreeEvolution =
      (D.rootSetDefaultBranch roots (branch j) (branch_left j)).unconditionedFreeEvolution := by
  exact (D.rootSetDefaultBranch_unconditioned roots (branch i) (branch_left i)).trans
    (D.rootSetDefaultBranch_unconditioned roots (branch j) (branch_left j)).symm

/-- Every boring tuple on that common cone has a well-defined two-component
colour vector, even in this coupled safety system. -/
noncomputable example (colour : (n : Nat) → E.BoringRootTuple n → Bool) (n : Nat)
    (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple n) : Fin 2 → Bool :=
  D.rootSetDefaultColourVector roots branch (fun i r hr => branch_left i r hr) colour n x

/-- An actual cone product has exactly the original coordinatewise descendant
property, for arbitrary finitely branching ambient trees. -/
example {d : Nat} (T : Forest d) (n : Nat) (base : T.ProductLevel n) (k : Nat)
    (v : (T.coneForest n base).ProductLevel k) :
    ∀ i, (base i).1 ≤ (((T.coneProductLevelEquiv n base k) v).1 i).1 :=
  ((T.coneProductLevelEquiv n base k) v).2

end BoringMilliken.ConeSelectionCheck
