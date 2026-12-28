import BoringMilliken.DimensionInduction
import BoringMilliken.DenseImpliesStrong
import BoringMilliken.NestedLevelFusion

/-! Integration checks for the finite dimension-induction conclusion.
The colour records whether the distinguished coordinate has always followed
its default path. It is stable but need not be constant on a branching tree.
-/
namespace BoringMilliken.DimensionInductionCheck
open LevelEvolution

variable (E : LevelEvolution) (D : E.ParentEdges) (a : Fin (E.width 0))

noncomputable def defaultOriginColour (n : Nat) (x : E.BoringRootTuple n) : Bool :=
  decide (x.1 a = E.defaultPath a n)

private theorem decide_bool_eq {p q : Prop} [Decidable p] [Decidable q] (he : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq := he.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun h => hp (he.mpr h)
    simp [hp, hq]

include D in
/-- The nonconstant-on-branching-systems colour really has the default
stability required by the finite induction. -/
theorem defaultOriginColour_stable : E.DefaultStableColour a (defaultOriginColour E a) := by
  intro n h x Q hQ hdef
  have heq : (Q.node (x.1 a) h = E.defaultPath a (n + h)) ↔ x.1 a = E.defaultPath a n := by
    rw [hdef, E.defaultPath_add]
    constructor
    · intro he
      have hx := (D.tail n).root_node (E.tail n).defaultPathFamily (x.1 a) h
      have hy := (D.tail n).root_node (E.tail n).defaultPathFamily (E.defaultPath a n) h
      change (D.tail n).root h ((E.tail n).defaultPath (x.1 a) h) = _ at hx
      change (D.tail n).root h ((E.tail n).defaultPath (E.defaultPath a n) h) = _ at hy
      exact hx.symm.trans ((congrArg ((D.tail n).root h) he).trans hy)
    · intro he
      exact congrArg (fun z => (E.tail n).defaultPath z h) he
  exact decide_bool_eq heq

example : E.DefaultTupleStableColour D a (defaultOriginColour E a) :=
  (E.defaultStableColour_iff_tuples D a (defaultOriginColour E a)).1 (defaultOriginColour_stable E D a)

/-- Instantiate the induction result for any two-tree forest and arbitrary
jointly constrained boring system. The lower-dimensional dense theorem is
the already established one-dimensional theorem. -/
example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (a : Fin (O.width 0)) (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b) :
    let χ : (n : Nat) → O.BoringProductTuple B n → Bool := fun n v =>
      defaultOriginColour (O.toLevelEvolution B) a n (O.boringProductRootEquiv B n v)
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : Bool),
      O.ProductEndpointHasHomogeneous B m base χ 1 c := by
  let E := O.toLevelEvolution B
  let χ : (n : Nat) → O.BoringProductTuple B n → Bool := fun n v =>
    defaultOriginColour E a n (O.boringProductRootEquiv B n v)
  have hc : O.productColourToRoots B χ = defaultOriginColour E a := by
    funext n x
    change defaultOriginColour E a n
      (O.boringProductRootEquiv B n ((O.boringProductRootEquiv B n).symm x)) = _
    rw [Equiv.apply_symm_apply]
  have hs : E.DefaultStableColour a (O.productColourToRoots B χ) := by
    rw [hc]
    exact defaultOriginColour_stable E (O.parentEdges B) a
  exact O.product_oneLevel_of_dense_and_defaultStable B a hfirst productDense_one χ hs

end BoringMilliken.DimensionInductionCheck
