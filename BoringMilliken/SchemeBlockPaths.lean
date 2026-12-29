import BoringMilliken.SchemeRangeOrder
import BoringMilliken.StrongEvolution

/-! # Traversing an ambient extension block

The range comparison of two blocks is equivalent to the prescribed
map equation along the unique ancestor routes of the final nodes. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

include B in
theorem exists_ancestorIndex (s t : Nat) (h : s ≤ t) (y : Fin (O.width t)) :
    ∃ x : Fin (O.width s), T.Ancestor (O.enum s x) (O.enum t y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(O.shiftedEdges B s).root k y,O.shifted_root_ancestor B s k y⟩

/-- The unique index of the ancestor on an earlier absolute level. -/
noncomputable def ancestorIndex (s t : Nat) (h : s ≤ t) (y : Fin (O.width t)) :
    Fin (O.width s) :=
  Classical.choose (O.exists_ancestorIndex B s t h y)

theorem ancestorIndex_spec (s t : Nat) (h : s ≤ t) (y : Fin (O.width t)) :
    T.Ancestor (O.enum s (O.ancestorIndex B s t h y)) (O.enum t y) :=
  Classical.choose_spec (O.exists_ancestorIndex B s t h y)

theorem ancestorIndex_unique (s t : Nat) (h : s ≤ t) (y : Fin (O.width t))
    (x : Fin (O.width s)) (hx : T.Ancestor (O.enum s x) (O.enum t y)) :
    O.ancestorIndex B s t h y = x :=
  (O.enum s).injective (T.ancestor_unique _ _ _ (O.ancestorIndex_spec B s t h y) hx)

variable {O B}
namespace ExtensionBlock

/-- Follow the unique ancestor of a final node of a block. -/
noncomputable def pathAt (g : O.ExtensionBlock B) (a : Fin (O.width g.source))
    (t : Nat) (ht : t ≤ g.finish) : Fin (O.width t) :=
  O.ancestorIndex B t g.finish ht (g.map.image a)

theorem pathAt_ancestor (g : O.ExtensionBlock B) (a : Fin (O.width g.source))
    (t : Nat) (ht : t ≤ g.finish) :
    T.Ancestor (O.enum t (g.pathAt a t ht)) (O.enum g.finish (g.map.image a)) :=
  O.ancestorIndex_spec B t g.finish ht (g.map.image a)

theorem respects_iff_traverses {g f : O.ExtensionBlock B} (ht : f.finish ≤ g.finish) :
    g.Respects f ↔ ∀ a : Fin (O.width g.source),
      f.map.image (g.pathAt a f.source (by
        have h : f.source ≤ f.finish := by
          change f.source ≤ f.source + f.gap
          omega
        omega)) = g.pathAt a f.finish ht := by
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h a
    have hsource := T.ancestor_trans (f.map.image_descends b) hb
    have hs : f.source ≤ g.finish := by
      have hf : f.source ≤ f.finish := by
        change f.source ≤ f.source + f.gap
        omega
      omega
    have h₁ := O.ancestorIndex_unique B _ _ hs _ _ hsource
    have h₂ := O.ancestorIndex_unique B _ _ ht _ _ hb
    exact (congrArg f.map.image h₁).trans h₂.symm
  · intro h a
    refine ⟨g.pathAt a f.source (by
      have h : f.source ≤ f.finish := by
        change f.source ≤ f.source + f.gap
        omega
      omega), ?_⟩
    rw [h a]
    exact g.pathAt_ancestor a f.finish ht

end ExtensionBlock
end OrderedForest
end BoringMilliken
