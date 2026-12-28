import BoringMilliken.SelectedForestInduction
import BoringMilliken.Examples

/-! Check the selected-forest induction in dimension two, and check the
relabelled default and coupled safety on a genuinely branching evolution. -/
namespace BoringMilliken.SelectedForestInductionCheck
open LevelEvolution Examples

/-- The selected-product bridge needs no separate conditioned-density
hypothesis in the two-tree case. -/
example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
    (hS : O.BoringStrongProduct B S levels hs hlevels)
    (colour : (n : Nat) → O.BoringProductTuple B n → Fin 3)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (hfirst : ∀ b, b ≠ a → a < b)
    (hstable : (O.strongEvolution B S levels hs hlevels).DefaultStableColour a
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour))) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : Fin 3),
      O.ProductEndpointHasHomogeneous B m base colour 1 c :=
  O.strongProduct_oneLevel_of_dense_and_defaultStable B S levels hs hlevels
    hS colour a hfirst hstable productDense_one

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

private def edgeFlip (k : Nat) (i : Fin (E.width k)) : E.child k i ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private abbrev F := E.relabel (fun _ _ => Bool) edgeFlip
private def rootZero : Fin (E.width 0) := ⟨0, by decide⟩

/-- The relabelled default child is `true`: it is not assumed to be the
least Boolean label or a universal zero. -/
example : (F.safety 0).defaultChild rootZero = true := rfl

/-- Although its name changed, the default path has the same actual nodes. -/
example (h : Nat) : F.defaultPath rootZero h = E.defaultPath rootZero h :=
  E.relabel_defaultPath (fun _ _ => Bool) edgeFlip rootZero h

/-- Two simultaneously selected `false` labels are forbidden after flipping;
the original coupled safety predicate has not become independent. -/
example : ¬ (F.safety 0).boring (fun _ => some false) := by
  intro h
  have h' : (oneRight 2).boring (fun _ => some true) := by
    exact h
  exact no_two_rights (fun _ => some true) h' (x := 0) (y := 1) (by decide) rfl rfl

end BoringMilliken.SelectedForestInductionCheck
