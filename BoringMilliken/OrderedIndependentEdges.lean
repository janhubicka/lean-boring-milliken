import BoringMilliken.DensityIndependentTransfer
import BoringMilliken.DefaultBranchConditioning
import BoringMilliken.NodeBoringReflect

/-! # The singleton-edge representation of ordered independent safety -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree LevelEvolution

namespace Forest
variable {d : ℕ} (T : Forest d)

/-- Forget the level proof but retain the tree coordinate. -/
def ungraded {k : ℕ} (x : T.Level k) : Σ i, T i := ⟨x.1,x.2.val⟩

theorem ungraded_injective (k : ℕ) : Function.Injective (T.ungraded (k := k)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  obtain ⟨hi,hxy⟩ := Sigma.mk.inj h
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq hxy))

theorem ungraded_level_eq {k l : ℕ} (x : T.Level k) (y : T.Level l)
    (h : T.ungraded x = T.ungraded y) : k = l := by
  have he := congrArg (fun z : Σ i, T i => (T z.1).level z.2) h
  exact x.2.property.symm.trans (he.trans y.2.property)

end Forest

namespace OrderedForest
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- An actual edge is allowed precisely when its singleton prescription
is boring in the ordered system. The universal formulation avoids
choosing a dependent child label. -/
def edgeAllowed (i : Fin d) (x y : T i) : Prop :=
  ∀ k (a : Fin (O.width k)) (v : O.Child k a),
    T.ungraded (O.enum k a) = ⟨i,x⟩ →
    T.ungraded (T.nextNode (O.enum k a) v) = ⟨i,y⟩ →
    (B k).boring (Prescription.empty.insert a v)

theorem edgeAllowed_indexed (k : ℕ) (a : Fin (O.width k)) (v : O.Child k a) :
    O.edgeAllowed B (O.enum k a).1 (O.enum k a).2.val v.val ↔
      (B k).boring (Prescription.empty.insert a v) := by
  constructor
  · intro h
    exact h k a v rfl rfl
  · intro hv l b w hb hw
    have he : T.ungraded (O.enum l b) = T.ungraded (O.enum k a) := hb
    have hl := T.ungraded_level_eq _ _ he
    subst l
    have ha := (O.enum k).injective (T.ungraded_injective k he)
    subst b
    have he' : T.ungraded (T.nextNode (O.enum k a) w) =
        T.ungraded (T.nextNode (O.enum k a) v) := hw
    have hchild := T.nextNode_injective (O.enum k a) (T.ungraded_injective (k+1) he')
    subst w
    exact hv

/-- Every ambient node admits at least one individually allowed edge. -/
theorem edgeAllowed_exists (i : Fin d) (x : T i) :
    ∃ y, x ⋖ y ∧ O.edgeAllowed B i x y := by
  let k := (T i).level x
  let a := (O.enum k).symm ⟨i,⟨x,rfl⟩⟩
  let v := (B k).defaultChild a
  have hv : (B k).boring (Prescription.empty.insert a v) :=
    (B k).boring_insert_default_before _ (B k).boring_empty a rfl (fun _ _ => rfl)
  have he := (O.enum k).apply_symm_apply (⟨i,⟨x,rfl⟩⟩ : T.Level k)
  have hh : ∃ y : T (O.enum k a).1, (O.enum k a).2.val ⋖ y ∧
      O.edgeAllowed B (O.enum k a).1 (O.enum k a).2.val y :=
    ⟨v.val,v.property,(O.edgeAllowed_indexed B k a v).2 hv⟩
  rw [he] at hh
  exact hh

def singletonEdges (i : Fin d) : IndependentEdges (T i) where
  allowed := O.edgeAllowed B i
  has_allowed := O.edgeAllowed_exists B i

end OrderedForest

namespace LevelEvolution
variable {E : LevelEvolution}

/-- For independent basic systems a finite path family is boring exactly
when each edge along each active path is singleton-allowed. -/
theorem PathFamily.boring_iff_singletons (P : E.PathFamily)
    (hI : ∀ k, (E.safety k).Independent) (active : Fin (E.width 0) → Prop) (h : ℕ) :
    P.Boring active h ↔ ∀ a, active a → ∀ k < h,
      (E.safety k).boring (Prescription.empty.insert (P.node a k) (P.child a k)) := by
  classical
  constructor
  · intro hp a ha k hk
    exact OrderedSafety.boring_singleton_of_some (E.safety k) (P.induced active k)
      (hp k hk) _ _ (P.induced_selected active a ha k)
  · intro hp k hk
    apply (hI k _).2
    intro x
    by_cases hx : P.induced active k x = none
    · have he : (P.induced active k).restrict (fun y => decide (y = x)) = Prescription.empty := by
        funext y
        by_cases hy : y = x
        · subst y; simp [Prescription.restrict,hx,Prescription.empty]
        · simp [Prescription.restrict,hy,Prescription.empty]
      rw [he]
      exact (E.safety k).boring_empty
    · obtain ⟨a,ha,hay⟩ := (P.induced_domain active k x).1 hx
      subst x
      have he : (P.induced active k).restrict (fun y => decide (y = P.node a k)) =
          Prescription.empty.insert (P.node a k) (P.child a k) := by
        funext y
        by_cases hy : y = P.node a k
        · subst y; simp [Prescription.restrict,P.induced_selected active a ha k]
        · simp [Prescription.restrict,hy,Ne.symm hy,Prescription.empty,Prescription.insert]
      rw [he]
      exact hp a ha k hk

end LevelEvolution
end BoringMilliken
