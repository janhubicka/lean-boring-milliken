import BoringMilliken.DefaultStrongAncestor
import BoringMilliken.ForestBase

/-! # Original root tuples and boring nodes in one coordinate -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem singleton_product_index (x : U)
    (a : Fin (((O.toLevelEvolution B).tail 0).width 0)) :
    HEq (O.productToRoot B (h := U.level x) (singletonProduct U x) a)
      (O.nodeIndex B x) := by
  have hi : O.rootIndexEquiv a = 0 := by
    apply Fin.ext
    have h := (O.rootIndexEquiv a).isLt
    omega
  change HEq ((O.enum (0 + U.level x)).symm
    ⟨O.rootIndexEquiv a, (singletonProduct U x) (O.rootIndexEquiv a)⟩)
    ((O.enum (0 + (U.level x + 0))).symm ⟨0, ⟨x, by simp [singletonForest]⟩⟩)
  rw [hi]
  have he : 0 + U.level x = 0 + (U.level x + 0) := by omega
  cases he
  rfl

/-- A node named by an ambient index is boring exactly when the corresponding
constant one-coordinate root tuple is boring. -/
theorem nodeBoring_enum_iff (s : Nat) (a : Fin (O.width s)) :
    O.NodeBoring B (O.enum s a).2.1 ↔
      RootTuple.Boring (O.toLevelEvolution B) (fun _ => a : (O.toLevelEvolution B).RootTuple s) := by
  let E := O.toLevelEvolution B
  let x := (O.enum s a).2.1
  have hx : U.level x = s := (O.enum s a).2.2
  have htuple : HEq (O.productToRoot B (h := U.level x) (singletonProduct U x))
      (fun _ => a : E.RootTuple s) := by
    apply Function.hfunext rfl
    intro i j hij
    exact (O.singleton_product_index B x i).trans (O.nodeIndex_enum B s a)
  exact RootTuple.boring_heq E.tail_zero hx htuple

/-- With one coordinate, every root tuple is the constant tuple given by
its value at the unique root. -/
theorem rootTuple_eq_const (s : Nat) (r : Fin ((O.toLevelEvolution B).width 0))
    (x : (O.toLevelEvolution B).RootTuple s) : (fun _ => x r) = x := by
  have hone : (O.toLevelEvolution B).width 0 = 1 := O.singleton_width_zero
  funext a
  have he : a = r := by
    apply Fin.ext
    have ha := a.isLt
    have hr := r.isLt
    omega
  rw [he]


/-- The unique root index in a one-coordinate ambient forest. -/
noncomputable def originalSingleRoot : Fin ((O.toLevelEvolution B).width 0) := by
  have hone : (O.toLevelEvolution B).width 0 = 1 := O.singleton_width_zero
  exact ⟨0, by omega⟩

/-- The root tuple corresponding to a boring ambient node at a given level. -/
noncomputable def boringNodeRootTuple (s : Nat) (a : Fin (O.width s))
    (ha : O.NodeBoring B (O.enum s a).2.1) : (O.toLevelEvolution B).BoringRootTuple s :=
  ⟨fun _ => a, (O.nodeBoring_enum_iff B s a).1 ha⟩

/-- An original boring root tuple denotes an ambient boring node. -/
theorem boringRootTuple_node (s : Nat) (x : (O.toLevelEvolution B).BoringRootTuple s) :
    O.NodeBoring B (O.enum s (x.1 (O.originalSingleRoot B))).2.1 := by
  apply (O.nodeBoring_enum_iff B s (x.1 (O.originalSingleRoot B))).2
  have he := O.rootTuple_eq_const B s (O.originalSingleRoot B) x.1
  exact he.symm ▸ x.2

/-- Read an original boring root tuple as its unique ambient boring node. -/
noncomputable def originalBoringRootColour {κ : Type u} (colour : O.BoringNode B → κ)
    (s : Nat) (x : (O.toLevelEvolution B).BoringRootTuple s) : κ :=
  colour ⟨(O.enum s (x.1 (O.originalSingleRoot B))).2.1, O.boringRootTuple_node B s x⟩

/-- The original root-tuple colouring recovers the node colouring. -/
theorem originalBoringRootColour_node {κ : Type u} (colour : O.BoringNode B → κ)
    (s : Nat) (a : Fin (O.width s)) (ha : O.NodeBoring B (O.enum s a).2.1) :
    O.originalBoringRootColour B colour s (O.boringNodeRootTuple B s a ha) =
      colour ⟨(O.enum s a).2.1, ha⟩ := rfl

end OrderedForest
end BoringMilliken
