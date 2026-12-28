import BoringMilliken.AllLevelConeModel
import BoringMilliken.RelabelFreeCones

/-! # Free cones inside the forest of all cones

Move any selected free-cone evolution above an ambient level to the actual
forest of all cones above that level, keeping its chosen nodes and geometry.
This is the geometric bridge needed before grafting the completed product
back below the protected level.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private def modelCast {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    (h ▸ F).ForestModel q := by
  cases h
  exact M

private theorem modelCast_forest_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    HEq (modelCast h F M).forest M.forest := by
  cases h
  rfl

private theorem modelCast_ordered_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    HEq (modelCast h F M).ordered M.ordered := by
  cases h
  rfl

private theorem modelCast_boringSystem_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    HEq (modelCast h F M).boringSystem M.boringSystem := by
  cases h
  rfl

private theorem modelCast_enum_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) {q : Nat} (M : F.ForestModel q) (k : Nat) :
    HEq ((modelCast h F M).enum k) (M.enum k) := by
  cases h
  rfl

private theorem selectionCast_index_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) (k : Nat) : HEq ((h ▸ F).index k) (F.index k) := by
  cases h
  rfl

private theorem selectionCast_width {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (F : E₁.FreeConeSelection) (k : Nat) : (h ▸ F).width k = F.width k := by
  cases h
  rfl

private theorem finCast_heq {m n : Nat} (h : m = n) (i : Fin m) : HEq (Fin.cast h i) i := by
  cases h
  rfl

private theorem sublevel_apply_heq {m n m' n' : Nat} (hm : m = m') (hn : n = n')
    (p : OrderedSublevel m n) (p' : OrderedSublevel m' n') (hp : HEq p p')
    (i : Fin m) (i' : Fin m') (hi : HEq i i') : HEq (p.index i) (p'.index i') := by
  cases hm
  cases hn
  cases hp
  cases hi
  rfl

private theorem equiv_apply_heq {α α' β β' : Type} (ha : α = α') (hb : β = β')
    (f : α ≃ β) (g : α' ≃ β') (hfg : HEq f g) (x : α) (y : α') (hxy : HEq x y) :
    HEq (f x) (g y) := by
  cases ha
  cases hb
  cases hfg
  cases hxy
  rfl

/-- Regard arbitrary free cones of the original tail as free cones of the
actual forest containing all cones above the specified ambient level. -/
noncomputable def allLevelFreeSelection (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) :
    ((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).FreeConeSelection := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  exact A.evolution_eq_relabel.symm ▸ F₀.relabelSelection D e

/-- The moved selection has exactly the original number of nodes at every
level. -/
theorem allLevelFreeSelection_width (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) (k : Nat) :
    (O.allLevelFreeSelection B n F).width k = F.width k := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := selectionCast_width A.evolution_eq_relabel.symm (F₀.relabelSelection D e) k
  have hi := selectionCast_width h.symm F k
  exact ho.trans hi

/-- Its selected ambient level indices are the original selected indices,
up to the explicit dependent type transports. -/
theorem allLevelFreeSelection_index_heq (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) (k : Nat) :
    HEq ((O.allLevelFreeSelection B n F).index k) (F.index k) := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := selectionCast_index_heq A.evolution_eq_relabel.symm (F₀.relabelSelection D e) k
  have hi := selectionCast_index_heq h.symm F k
  exact ho.trans hi

/-- After the necessary finite-index cast, the moved and original selected
indices are equal, not merely order-isomorphic. -/
theorem allLevelFreeSelection_index (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) (k : Nat) (i : Fin (F.width k)) :
    ((O.allLevelFreeSelection B n F).index k).index
      (Fin.cast (O.allLevelFreeSelection_width B n F k).symm i) = (F.index k).index i := by
  have hw := O.allLevelFreeSelection_width B n F k
  apply eq_of_heq
  exact sublevel_apply_heq hw rfl _ _ (O.allLevelFreeSelection_index_heq B n F k)
    _ _ (finCast_heq hw.symm i)

/-- The original actual free forest realizes the moved selection as well. -/
noncomputable def allLevelFreeModel (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    (O.allLevelFreeSelection B n F).ForestModel q := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let M₀ := modelCast h.symm F M
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  exact modelCast A.evolution_eq_relabel.symm (F₀.relabelSelection D e)
    (FreeConeSelection.ForestModel.relabel F₀ D e M₀)

/-- No cone is replaced during the transport: the actual free forest is
literally the same forest. -/
theorem allLevelFreeModel_forest (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    (O.allLevelFreeModel B n F M).forest = M.forest := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let M₀ := modelCast h.symm F M
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := modelCast_forest_heq A.evolution_eq_relabel.symm (F₀.relabelSelection D e)
    (FreeConeSelection.ForestModel.relabel F₀ D e M₀)
  have hi := modelCast_forest_heq h.symm F M
  exact eq_of_heq (ho.trans hi)

/-- The moved free forest uses the same level enumerations. -/
theorem allLevelFreeModel_enum_heq (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q)
    (k : Nat) : HEq ((O.allLevelFreeModel B n F M).enum k) (M.enum k) := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let M₀ := modelCast h.symm F M
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := modelCast_enum_heq A.evolution_eq_relabel.symm (F₀.relabelSelection D e)
    (FreeConeSelection.ForestModel.relabel F₀ D e M₀) k
  have hi := modelCast_enum_heq h.symm F M k
  exact ho.trans hi

/-- At corresponding free indices the moved and original enumerations
represent the very same node. -/
theorem allLevelFreeModel_enum_apply_heq (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q)
    (k : Nat) (i : Fin (F.width k)) :
    HEq ((O.allLevelFreeModel B n F M).enum k
      (Fin.cast (O.allLevelFreeSelection_width B n F k).symm i)) (M.enum k i) := by
  let hw := O.allLevelFreeSelection_width B n F k
  let hf := O.allLevelFreeModel_forest B n F M
  exact equiv_apply_heq (congrArg Fin hw) (congrArg (fun U : Forest q => U.Level k) hf)
    _ _ (O.allLevelFreeModel_enum_heq B n F M k) _ _ (finCast_heq hw.symm i)

/-- The moved selected index represents the same original ambient node. -/
theorem allLevelFreeSelection_value (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) (k : Nat) (i : Fin (F.width k)) :
    O.allLevelConeValue n k
      ((O.allLevelConeModel B n).enum k
        (((O.allLevelFreeSelection B n F).index k).index
          (Fin.cast (O.allLevelFreeSelection_width B n F k).symm i))) =
      O.enum (n + k) ((F.index k).index i) := by
  change O.allLevelConeValue n k (O.allLevelConeEnum B n k
    (((O.allLevelFreeSelection B n F).index k).index
      (Fin.cast (O.allLevelFreeSelection_width B n F k).symm i))) = _
  let j : Fin (O.width (n + k)) := ((O.allLevelFreeSelection B n F).index k).index
    (Fin.cast (O.allLevelFreeSelection_width B n F k).symm i)
  exact (O.allLevelConeEnum_value B n k j).trans
    (congrArg (O.enum (n + k)) (O.allLevelFreeSelection_index B n F k i))

/-- Transport keeps the realized free forest's original node order. -/
theorem allLevelFreeModel_ordered_heq (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    HEq (O.allLevelFreeModel B n F M).ordered M.ordered := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let M₀ := modelCast h.symm F M
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := modelCast_ordered_heq A.evolution_eq_relabel.symm (F₀.relabelSelection D e)
    (FreeConeSelection.ForestModel.relabel F₀ D e M₀)
  have hr := FreeConeSelection.ForestModel.relabel_ordered F₀ D e M₀
  have hi := modelCast_ordered_heq h.symm F M
  exact ho.trans ((heq_of_eq hr).trans hi)

/-- Transport keeps the original free forest's ordered-safety system and
safe-choice operation. -/
theorem allLevelFreeModel_boringSystem_heq (n : Nat)
    (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) {q : Nat} (M : F.ForestModel q) :
    HEq (O.allLevelFreeModel B n F M).boringSystem M.boringSystem := by
  let A := O.allLevelConeModel B n
  let h := O.fullTailSelection_evolution B n
  let F₀ := h.symm ▸ F
  let M₀ := modelCast h.symm F M
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ho := modelCast_boringSystem_heq A.evolution_eq_relabel.symm (F₀.relabelSelection D e)
    (FreeConeSelection.ForestModel.relabel F₀ D e M₀)
  have hr := FreeConeSelection.ForestModel.relabel_boringSystem F₀ D e M₀
  have hi := modelCast_boringSystem_heq h.symm F M
  exact ho.trans ((heq_of_eq hr).trans hi)

end OrderedForest
end BoringMilliken
