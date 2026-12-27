import BoringMilliken.ProductColourTransport
import BoringMilliken.ForestHomogeneousRestriction

/-! # Homogeneous restriction for actual boring products

The full default-path restriction and the cofinal fixed-color consequence
are stated using actual product tuples and coordinatewise extension.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Reindex a boring product tuple across equality of level indices. -/
def castBoringProduct {m n : Nat} (he : m = n) (v : O.BoringProductTuple B m) :
    O.BoringProductTuple B n := he ▸ v

theorem boringProductRootEquiv_symm_cast {m n : Nat} (he : m = n)
    (z : (O.toLevelEvolution B).BoringRootTuple m) :
    (O.boringProductRootEquiv B n).symm (RootTuple.castBoringLevel he z) =
      O.castBoringProduct B he ((O.boringProductRootEquiv B m).symm z) := by
  cases he
  rfl

/-- On every root coordinate, the product image is the actual endpoint
selected by the full forest map. -/
theorem boringProductImage_endpoint_root_spec (m h : Nat)
    (v : O.BoringProductTuple B m) (F : O.EndpointMap m h) (hf : ∀ a, F.active a) (hF : F.Boring B)
    (a : Fin (O.width 0)) :
    F.endpoint ((O.boringProductRootEquiv B m v).1 a) =
      some ((O.boringProductRootEquiv B (m + h)
        (O.boringProductImage B m h v (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF))).1 a) := by
  rw [O.boringProductImage_root_spec B m h v (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF)]
  exact EndpointMap.full_endpoint_spec O B F hf _

private theorem some_heq {α β : Type u} {a : α} {b : β} (hab : HEq a b) :
    HEq (some a) (some b) := by
  cases hab
  rfl

/-- In each tree coordinate, the product image is the actual endpoint
selected by the full forest map. -/
theorem boringProductImage_endpoint_component (m h : Nat)
    (v : O.BoringProductTuple B m) (F : O.EndpointMap m h) (hf : ∀ a, F.active a) (hF : F.Boring B)
    (i : Fin d) :
    HEq (F.endpoint (castIndex (O.toLevelEvolution B) (Nat.zero_add m)
        ((O.enum (0 + m)).symm ⟨i, v.1 i⟩)))
      (some ((O.enum (0 + (m + h))).symm
        ⟨i, (O.boringProductImage B m h v (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF)).1 i⟩)) := by
  let a := O.rootIndexEquiv.symm i
  have hsrc : (O.boringProductRootEquiv B m v).1 a =
      castIndex (O.toLevelEvolution B) (Nat.zero_add m) ((O.enum (0 + m)).symm ⟨i, v.1 i⟩) := by
    apply eq_of_heq
    exact (O.boringProductRootEquiv_component B m v i).trans
      (castIndex_heq (O.toLevelEvolution B) (Nat.zero_add m) ((O.enum (0 + m)).symm ⟨i, v.1 i⟩)).symm
  rw [← hsrc, O.boringProductImage_endpoint_root_spec B m h v F hf hF a]
  exact some_heq (O.boringProductRootEquiv_component B (m + h)
    (O.boringProductImage B m h v (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF)) i)

/-- The default-path restriction for actual endpoint maps, expressed
with product tuples and coordinatewise extension. -/
theorem productEndpoint_homogeneous_restrict_default {κ : Type u} (m s t h : Nat)
    (base : O.BoringProductTuple B m)
    (F : O.EndpointMap (m + (s + t)) h) (hf : ∀ a, F.active a) (hF : F.Boring B)
    (colour : O.BoringProductTuple B ((m + (s + t)) + h) → κ) (c : κ)
    (hh : O.ProductHomogeneous B m (s + t) h base (F.paths B)
      (EndpointMap.fullPaths_boring O B F hf hF) colour c) :
    ∃ (G : O.EndpointMap (m + s) (t + h)) (hG : G.Boring B) (hg : ∀ a, G.active a),
      (∀ a : Fin (O.width (m + s)),
        HEq (G.endpoint a)
          (F.endpoint (castIndex (O.toLevelEvolution B) (Nat.add_assoc m s t)
            (((O.toLevelEvolution B).tail (m + s)).defaultPath a t)))) ∧
      O.ProductHomogeneous B m s (t + h) base (G.paths B)
        (EndpointMap.fullPaths_boring O B G hg hG)
        (fun z => colour (O.castBoringProduct B (by omega) z)) c := by
  have hr := (O.productHomogeneous_iff_root B m (s + t) h base (F.paths B)
    (EndpointMap.fullPaths_boring O B F hf hF) colour c).1 hh
  obtain ⟨G, hG, hg, hends, hhom⟩ := O.endpoint_homogeneous_restrict_default B m s t h
    (O.boringProductRootEquiv B m base) F hf hF
    (fun z => colour ((O.boringProductRootEquiv B ((m + (s + t)) + h)).symm z)) c hr
  refine ⟨G, hG, hg, hends, ?_⟩
  apply (O.productHomogeneous_iff_root B m s (t + h) base (G.paths B)
    (EndpointMap.fullPaths_boring O B G hg hG)
    (fun z => colour (O.castBoringProduct B (by omega) z)) c).2
  intro y hy
  have hc := hhom y hy
  simpa only [O.boringProductRootEquiv_symm_cast B] using hc

/-- A homogeneous full endpoint map at a prescribed product source level. -/
def ProductEndpointHasHomogeneous {κ : Type u} (m : Nat) (base : O.BoringProductTuple B m)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) (t : Nat) (c : κ) : Prop :=
  ∃ (h : Nat) (F : O.EndpointMap (m + t) h) (hF : F.Boring B) (hf : ∀ a, F.active a),
    O.ProductHomogeneous B m t h base (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF)
      (colour ((m + t) + h)) c

theorem productEndpointHasHomogeneous_iff_root {κ : Type u} (m : Nat)
    (base : O.BoringProductTuple B m)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) (t : Nat) (c : κ) :
    O.ProductEndpointHasHomogeneous B m base colour t c ↔
      O.EndpointHasHomogeneous B m (O.boringProductRootEquiv B m base)
        (O.productColourToRoots B colour) t c := by
  constructor
  · rintro ⟨h, F, hF, hf, hh⟩
    refine ⟨h, F, hF, hf, ?_⟩
    exact (O.productHomogeneous_iff_root B m t h base (F.paths B)
      (EndpointMap.fullPaths_boring O B F hf hF) (colour ((m + t) + h)) c).1 hh
  · rintro ⟨h, F, hF, hf, hh⟩
    refine ⟨h, F, hF, hf, ?_⟩
    exact (O.productHomogeneous_iff_root B m t h base (F.paths B)
      (EndpointMap.fullPaths_boring O B F hf hF) (colour ((m + t) + h)) c).2 hh

/-- Product-homogeneous endpoint maps restrict to earlier source levels. -/
theorem productEndpointHasHomogeneous_down {κ : Type u} (m : Nat)
    (base : O.BoringProductTuple B m)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    {s t : Nat} (hst : s ≤ t) (c : κ) (hh : O.ProductEndpointHasHomogeneous B m base colour t c) :
    O.ProductEndpointHasHomogeneous B m base colour s c := by
  apply (O.productEndpointHasHomogeneous_iff_root B m base colour s c).2
  exact O.endpointHasHomogeneous_down B m (O.boringProductRootEquiv B m base)
    (O.productColourToRoots B colour) hst c
    ((O.productEndpointHasHomogeneous_iff_root B m base colour t c).1 hh)

/-- The fixed-color conclusion for actual boring product tuples. -/
theorem productEndpoint_cofinal_homogeneous_one_colour {κ : Type u} [Fintype κ]
    (m : Nat) (base : O.BoringProductTuple B m)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hcof : ∀ t, ∃ t', t ≤ t' ∧ ∃ c, O.ProductEndpointHasHomogeneous B m base colour t' c) :
    ∃ c, ∀ t, O.ProductEndpointHasHomogeneous B m base colour t c := by
  apply HLDiagonal.cofinal_one_colour (fun t c => O.ProductEndpointHasHomogeneous B m base colour t c)
  · intro s t c hst hh
    exact O.productEndpointHasHomogeneous_down B m base colour hst c hh
  · exact hcof

end OrderedForest
end BoringMilliken
