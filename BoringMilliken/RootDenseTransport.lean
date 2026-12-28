import BoringMilliken.RelabelHasHomogeneous
import BoringMilliken.CompressedOriginalHomogeneous

/-! # Dense conclusions for root-indexed level evolutions -/

namespace BoringMilliken
namespace LevelEvolution

/-- The dense homogeneous conclusion for a parent-decoded level system. -/
def RootDenseStatement (E : LevelEvolution) (κ : Type u) : Prop :=
  ∀ (D : E.ParentEdges) (colour : (n : Nat) → E.BoringRootTuple n → κ),
    ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
      ∀ t, 0 < t → RootTuple.HasHomogeneous E D m base colour t c

/-- Dense root statements are invariant under equality of evolutions. -/
theorem rootDenseStatement_transport {E F : LevelEvolution} (h : E = F)
    {κ : Type u} : RootDenseStatement E κ ↔ RootDenseStatement F κ := by
  cases h
  rfl

/-- A dense root statement survives any dependent relabelling of the edges. -/
theorem rootDenseStatement_of_relabel (E : LevelEvolution)
    (C : (k : Nat) → Fin (E.width k) → Type u)
    (e : ∀ k i, E.child k i ≃ C k i) {κ : Type v}
    (hd : RootDenseStatement (E.relabel C e) κ) : RootDenseStatement E κ := by
  intro D colour
  obtain ⟨m, base, c, hdense⟩ := hd (D.relabel E C e) (RootTuple.relabelColour E C e colour)
  let original := (RootTuple.relabelEquiv E C e m).symm base
  refine ⟨m, original, c, ?_⟩
  intro t ht
  have hh := hdense t ht
  have hb : RootTuple.relabelEquiv E C e m original = base :=
    (RootTuple.relabelEquiv E C e m).apply_symm_apply base
  rw [← hb] at hh
  exact (RootTuple.relabel_hasHomogeneous_iff E C e D m original colour t c).1 hh

end LevelEvolution

namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Product-density for a fixed forest yields the same conclusion for all
root-indexed colourings and any parent decoder. -/
theorem rootDenseStatement_of_productDense {κ : Type u}
    (hd : ∀ colour : (n : Nat) → O.BoringProductTuple B n → κ,
      O.ProductDenseConclusion B colour) :
    RootDenseStatement (O.toLevelEvolution B) κ := by
  intro D colour
  let E := O.toLevelEvolution B
  let cp : (n : Nat) → O.BoringProductTuple B n → κ :=
    fun n v => colour n (O.boringProductRootEquiv B n v)
  obtain ⟨m, base, c, hdense⟩ := hd cp
  refine ⟨m, O.boringProductRootEquiv B m base, c, ?_⟩
  intro t ht
  have hp := (O.productEndpointHasHomogeneous_iff_root B m base cp t c).1 (hdense t ht)
  have hh := (O.endpointHasHomogeneous_iff B m (O.boringProductRootEquiv B m base)
    (O.productColourToRoots B cp) t c).1 hp
  have hcolour : O.productColourToRoots B cp = colour := by
    funext n x
    change colour n (O.boringProductRootEquiv B n ((O.boringProductRootEquiv B n).symm x)) = colour n x
    rw [Equiv.apply_symm_apply]
  rw [hcolour] at hh
  obtain ⟨h, Q, hQ, hhom⟩ := hh
  refine ⟨h, Q, hQ, ?_⟩
  intro y hy
  apply hhom y
  exact (RootTuple.extends_decoder_iff E (O.parentEdges B) D _ _).2 hy

end OrderedForest
end BoringMilliken
