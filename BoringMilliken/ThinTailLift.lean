import BoringMilliken.ThinTail

/-! # Lifting paths starting at an arbitrary retained level -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem pathBoring_cast {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (Q : E₁.PathFamily) (A₁ : Fin (E₁.width 0) → Prop) (A₂ : Fin (E₂.width 0) → Prop)
    (hA : HEq A₁ A₂) (h : Nat) (hq : Q.Boring A₁ h) :
    (he ▸ Q).Boring A₂ h := by
  cases he
  cases hA
  exact hq

private theorem pathNode_cast {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (Q : E₁.PathFamily) (a₁ : Fin (E₁.width 0)) (a₂ : Fin (E₂.width 0))
    (ha : HEq a₁ a₂) (k : Nat) : HEq ((he ▸ Q).node a₂ k) (Q.node a₁ k) := by
  cases he
  cases ha
  rfl

/-- Every finite boring path family starting at a retained level lifts to
original paths starting at that actual level, with the same endpoints. -/
theorem thinTail_lift (jump : Nat → Nat) (b : Nat)
    (Q : ((O.thinEvolution B 0 jump).tail b).PathFamily)
    (active : Fin (O.width (retainedLevel 0 jump b)) → Prop) (h : Nat)
    (hQ : Q.Boring active h) :
    ∃ P : ((O.toLevelEvolution B).tail (retainedLevel 0 jump b)).PathFamily,
      P.Boring active (retainedLevel 0 (fun k => jump (b + k)) h) ∧
      ∀ a, active a → HEq (P.node a (retainedLevel 0 (fun k => jump (b + k)) h)) (Q.node a h) := by
  let s := retainedLevel 0 jump b
  let J := fun k => jump (b + k)
  let E := (O.toLevelEvolution B).tail s
  let D := O.shiftedEdges B s
  let hE := O.shifted_edges_injective B s
  let F := (O.thinEvolution B 0 jump).tail b
  let G := E.gapEvolution D hE J
  have he : F = G := (O.thinEvolution_tail B 0 jump b).trans
    (O.thinEvolution_eq_gapEvolution_tail B s J)
  let Q' : G.PathFamily := he ▸ Q
  have hQ' : Q'.Boring active h := pathBoring_cast he Q active active HEq.rfl h hQ
  obtain ⟨P, hP, hp⟩ := E.gapEvolution_lift D hE J Q' active h hQ'
  refine ⟨P, hP, ?_⟩
  intro a ha
  exact (heq_of_eq (hp a ha)).trans (pathNode_cast he Q a a HEq.rfl h)

end OrderedForest
end BoringMilliken
