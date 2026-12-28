import BoringMilliken.RootTuples

/-! # Prepending a boring root tuple to a shifted tuple

The shifted forest has a root at every node of the original starting level.
Restricting a full boring shifted tuple to an original boring prefix produces
an original boring tuple, independently of any choices of witnessing paths.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Restrict a full shifted boring tuple to the nodes of a boring prefix. -/
def RootTuple.prependTail {m h : Nat} (base : E.BoringRootTuple m)
    (tail : (E.tail m).BoringRootTuple h) : E.BoringRootTuple (m + h) := by
  refine ⟨fun a => tail.1 (base.1 a), ?_⟩
  obtain ⟨P, hp, hb⟩ := tail.2
  have hbor := RootTuple.boring_image E base.2 P hb
  have he : (fun a => P.node (base.1 a) h) = (fun a => tail.1 (base.1 a)) := by
    funext a
    exact hp (base.1 a)
  exact he ▸ hbor

@[simp] theorem RootTuple.prependTail_apply {m h : Nat} (base : E.BoringRootTuple m)
    (tail : (E.tail m).BoringRootTuple h) (a : Fin (E.width 0)) :
    (RootTuple.prependTail E base tail).1 a = tail.1 (base.1 a) := rfl

/-- The result really extends its original prefix at every root. -/
theorem RootTuple.prependTail_extends (D : E.ParentEdges) {m h : Nat}
    (base : E.BoringRootTuple m) (tail : (E.tail m).BoringRootTuple h) :
    RootTuple.Extends E D base.1 (RootTuple.prependTail E base tail).1 := by
  obtain ⟨P, hp, hb⟩ := tail.2
  intro a
  change (D.tail m).root h (tail.1 (base.1 a)) = base.1 a
  rw [← hp (base.1 a)]
  exact (D.tail m).root_node P (base.1 a) h

/-- A shifted coloring may depend on the particular boring prefix. -/
def RootTuple.prefixColour {κ : Type u} {m : Nat} (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (h : Nat) (tail : (E.tail m).BoringRootTuple h) : κ :=
  colour (m + h) (RootTuple.prependTail E base tail)

end LevelEvolution
end BoringMilliken
