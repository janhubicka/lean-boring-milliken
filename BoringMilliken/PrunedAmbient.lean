import BoringMilliken.StrongTerminalFrontier
import Mathlib.Order.SuccPred.Archimedean

/-! # Downward-closed pruned subtrees as ambient trees

This reusable interface lets density and ordinary Ramsey theorems be
applied to a subtree which retains only some immediate children.
The level function agrees with the original level function. -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree

/-- A nonempty downward-closed pruned subtree of an ambient tree. -/
structure PrunedKernel (U : AmbientTree) where
  nodes : Set U
  root_mem : (⊥ : U) ∈ nodes
  down : ∀ {x y : U}, y ∈ nodes → x ≤ y → x ∈ nodes
  child : ∀ x ∈ nodes, ∃ y ∈ nodes, x ⋖ y

namespace PrunedKernel
variable {U : AmbientTree} (P : PrunedKernel U)

instance : P.nodes.OrdConnected where
  out' := by
    intro x hx y hy z hz
    exact P.down hy hz.2

instance : SemilatticeInf P.nodes where
  inf x y := ⟨x.val ⊓ y.val, P.down x.property inf_le_left⟩
  inf_le_left _ _ := inf_le_left (α := U)
  inf_le_right _ _ := inf_le_right (α := U)
  le_inf _ _ _ h₁ h₂ := le_inf (α := U) h₁ h₂

instance : OrderBot P.nodes where
  bot := ⟨⊥,P.root_mem⟩
  bot_le _ := bot_le (α := U)

noncomputable instance : PredOrder P.nodes := Set.OrdConnected.predOrder
instance : IsPredArchimedean P.nodes := Set.OrdConnected.isPredArchimedean _

theorem covBy_iff (x y : P.nodes) : x ⋖ y ↔ x.val ⋖ y.val := by
  constructor
  · intro h
    refine ⟨h.lt,?_⟩
    intro z hxz hzy
    exact h.2 (c := ⟨z,P.down y.property hzy.le⟩) hxz hzy
  · intro h
    exact ⟨h.lt,fun z hxz hzy => h.2 (c := z.val) hxz hzy⟩

noncomputable abbrev ambient : AmbientTree where
  toRootedTree := { α := P.nodes }
  finite_children x := by
    apply ((U.finite_children x.val).preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact (P.covBy_iff x y).1 hy
  has_child x := by
    obtain ⟨y,hy,hxy⟩ := P.child x.val x.property
    exact ⟨⟨y,hy⟩,(P.covBy_iff x ⟨y,hy⟩).2 hxy⟩

theorem pred_val (x : P.nodes) : (Order.pred x).val = Order.pred x.val := by
  classical
  change (if h : Order.pred x.val ∈ P.nodes then (⟨Order.pred x.val,h⟩ : P.nodes)
    else x).val = _
  rw [dite_eq_left (P.down x.property (Order.pred_le x.val))]

theorem iterate_pred_val (x : P.nodes) (n : ℕ) :
    ((Order.pred^[n]) x).val = (Order.pred^[n]) x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,P.pred_val]

theorem ambient_level (x : P.ambient) : P.ambient.level x = U.level x.val := by
  apply le_antisymm
  · apply P.ambient.level_minimal
    apply Subtype.ext
    change ((Order.pred^[U.level x.val]) x).val = (⊥ : U)
    rw [P.iterate_pred_val,U.pred_iterate_level]
  · apply U.level_minimal
    rw [← P.iterate_pred_val]
    exact congrArg Subtype.val (P.ambient.pred_iterate_level x)

end PrunedKernel
end BoringMilliken
