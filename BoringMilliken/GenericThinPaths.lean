import BoringMilliken.ForestThinning
import BoringMilliken.RootTuples

/-! # Thinning a parent-decoded level evolution

The gap construction works for any ordered evolution with uniquely named
edges. It is independent of the ambient forest presentation.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution) (D : E.ParentEdges)

/-- Retain all endpoints at the levels determined by a sequence of gaps. -/
noncomputable def gapEvolution
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) (jump : Nat → Nat) : LevelEvolution where
  width := fun k => E.width (retainedLevel 0 jump k)
  child := fun k x => (D.tail (retainedLevel 0 jump k)).GapChild (jump k) x
  target := fun _ _ z => z.1
  target_order := by
    intro k x y h a b
    exact (D.tail (retainedLevel 0 jump k)).gapChild_order h a b
  safety := fun k => (D.tail (retainedLevel 0 jump k)).gapOrderedSafety (jump k)
    (fun j => hE (retainedLevel 0 jump k + j))

/-- A finite boring family in a generic gap evolution lifts to a boring
family of original paths with the same selected endpoints. -/
theorem gapEvolution_lift
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) (jump : Nat → Nat)
    (Q : (E.gapEvolution D hE jump).PathFamily) (active : Fin (E.width 0) → Prop) :
    ∀ n, Q.Boring active n → ∃ P : E.PathFamily,
      P.Boring active (retainedLevel 0 jump n) ∧
      ∀ a, active a → P.node a (retainedLevel 0 jump n) = Q.node a n := by
  intro n
  induction n with
  | zero =>
      intro hQ
      let P := E.completedPaths (fun _ => Prescription.empty)
      refine ⟨P, ?_, ?_⟩
      · intro k hk
        change k < 0 at hk
        omega
      · intro a ha
        exact (P.start a).trans (Q.start a).symm
  | succ n ih =>
      intro hQ
      have hQn : Q.Boring active n := by
        intro k hk
        exact hQ k (by omega)
      obtain ⟨P, hP, hp⟩ := ih hQn
      let s := retainedLevel 0 jump n
      let D' := D.tail s
      let f := Q.induced active n
      let R := D'.gapPaths f
      have hR : R.Boring (D'.gapActive f) (jump n) := hQ n (by omega)
      have hselected (a : Fin (E.width 0)) (ha : active a) :
          f (Q.node a n) = some (Q.child a n) := Q.induced_selected active a ha n
      have hdom (a : Fin (E.width 0)) (ha : active a) : D'.gapActive f (P.node a s) := by
        rw [hp a ha]
        intro hn
        rw [hselected a ha] at hn
        cases hn
      have hcomp : E.compDomain P s active (D'.gapActive f) = active := by
        funext a
        apply propext
        constructor
        · intro h; exact h.1
        · intro ha; exact ⟨ha, hdom a ha⟩
      obtain ⟨S, hS, hSend⟩ := E.compose_paths P s R active (D'.gapActive f) (jump n) hP hR
      refine ⟨S, ?_, ?_⟩
      · rw [← hcomp]
        exact hS
      · intro a ha
        have he := hSend a ⟨ha, hdom a ha⟩
        rw [hp a ha] at he
        have hf := D'.gapPaths_agree f (Q.node a n) (Q.child a n) (hselected a ha)
        exact he.trans (hf.trans (Q.step a n).symm)

end LevelEvolution

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Actual forest edge targets have unique dependent edge names. -/
theorem edge_targets_injective (k : Nat) :
    Function.Injective (fun p : Σ x : Fin ((O.toLevelEvolution B).width k),
      (O.toLevelEvolution B).child k x => (O.toLevelEvolution B).target k p.1 p.2) := by
  intro p q h
  exact (O.stageEquiv k).injective h

/-- The forest's zero-based thinned evolution is the generic gap evolution. -/
theorem thinEvolution_eq_gapEvolution (jump : Nat → Nat) :
    O.thinEvolution B 0 jump = (O.toLevelEvolution B).gapEvolution (O.parentEdges B)
      (O.edge_targets_injective B) jump := by
  rfl

end OrderedForest
end BoringMilliken
