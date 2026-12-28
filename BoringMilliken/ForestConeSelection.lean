import BoringMilliken.FreeConeSelection
import BoringMilliken.ConeForestGeometry
import BoringMilliken.ForestEndpoints

/-! # Selected root sets are actual ambient cones

A finite set of nodes at any ambient level selects exactly the union of
their descendant cones. The result uses the actual forest ancestor relation,
not an abstract independent-coordinate assumption.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- On every later level, the root-set sublevel is exactly the union of
actual descendant cones of its chosen starting nodes. -/
theorem rootSetNodes_iff_ambient_cones (s k : Nat) (roots : Finset (Fin (O.width s)))
    (z : Fin (O.width (s + k))) :
    z ∈ (O.shiftedEdges B s).rootSetNodes roots k ↔
      ∃ x ∈ roots, T.Ancestor (O.enum s x) (O.enum (s + k) z) := by
  constructor
  · intro hz
    have hroot := ((O.shiftedEdges B s).mem_rootSetNodes roots k z).1 hz
    exact ⟨(O.shiftedEdges B s).root k z, hroot, O.shifted_root_ancestor B s k z⟩
  · rintro ⟨x, hx, hanc⟩
    apply ((O.shiftedEdges B s).mem_rootSetNodes roots k z).2
    rw [O.shifted_root_eq_of_ancestor B s k x z hanc]
    exact hx

/-- The selected indices of the roots of a synchronized ambient product. -/
def productLevelRootIndices (n : Nat) (base : T.ProductLevel n) : Finset (Fin (O.width n)) :=
  Finset.univ.image (fun i : Fin d => (O.enum n).symm ⟨i, base i⟩)

@[simp] theorem productLevelRootIndices_mem (n : Nat) (base : T.ProductLevel n) (i : Fin d) :
    (O.enum n).symm ⟨i, base i⟩ ∈ O.productLevelRootIndices n base := by
  simp [productLevelRootIndices]

/-- At each later level, nodes in all the full product cones are exactly the
root-set nodes selected by their original base tuple. -/
theorem fullCone_selectedNodes_eq_rootSet (n : Nat) (base : T.ProductLevel n) (k : Nat) :
    O.selectedNodes (T.fullConeStrong n base) (fun k => n + k) k =
      (O.shiftedEdges B n).rootSetNodes (O.productLevelRootIndices n base) k := by
  classical
  ext z
  constructor
  · intro hz
    have hz' := (O.selectedNodes_mem (T.fullConeStrong n base) (fun k => n + k) k z).1 hz
    apply (O.rootSetNodes_iff_ambient_cones B n k (O.productLevelRootIndices n base) z).2
    let y := O.enum (n + k) z
    let i := y.1
    let x := (O.enum n).symm ⟨i, base i⟩
    have hx : x ∈ O.productLevelRootIndices n base := O.productLevelRootIndices_mem n base i
    refine ⟨x, hx, ?_⟩
    have hex : O.enum n x = ⟨i, base i⟩ := (O.enum n).apply_symm_apply _
    rw [hex]
    change T.Ancestor ⟨y.1, base y.1⟩ y
    exact ⟨rfl, hz'.2⟩
  · intro hz
    apply (O.selectedNodes_mem (T.fullConeStrong n base) (fun k => n + k) k z).2
    obtain ⟨x, hx, hanc⟩ := (O.rootSetNodes_iff_ambient_cones B n k (O.productLevelRootIndices n base) z).1 hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    subst x
    rw [(O.enum n).apply_symm_apply] at hanc
    let y := O.enum (n + k) z
    change T.Ancestor ⟨i, base i⟩ y at hanc
    rcases hanc with ⟨he, hle⟩
    cases he
    exact ⟨Set.mem_univ _, hle⟩

end OrderedForest
end BoringMilliken
