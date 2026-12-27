import BoringMilliken.ProductAssembly

/-! # Colorings and extensions of boring products

Actual synchronized level products and root-indexed tuples have equivalent
boring subtypes. Colorings, coordinatewise extensions and homogeneous path
maps agree under this correspondence.
-/

namespace BoringMilliken
namespace LevelEvolution

/-- The parent of any next-level node is independent of the decoder. -/
theorem ParentEdges.parent_unique {E : LevelEvolution} (D₁ D₂ : E.ParentEdges)
    (k : Nat) (z : Fin (E.width (k + 1))) : D₁.parent k z = D₂.parent k z := by
  have h := D₁.parent_target k (D₂.parent k z) (D₂.child k z)
  rw [D₂.target_eq k z] at h
  exact h

/-- Parent decoding is independent of the decoder. -/
theorem ParentEdges.root_unique {E : LevelEvolution} (D₁ D₂ : E.ParentEdges)
    (h : Nat) (z : Fin (E.width h)) : D₁.root h z = D₂.root h z := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change D₁.root h (D₁.parent h z) = D₂.root h (D₂.parent h z)
      rw [D₁.parent_unique D₂]
      exact ih _

/-- Tuple extension depends only on the underlying level evolution. -/
theorem RootTuple.extends_decoder_iff (E : LevelEvolution) (D₁ D₂ : E.ParentEdges)
    {m h : Nat} (x : E.RootTuple m) (y : E.RootTuple (m + h)) :
    RootTuple.Extends E D₁ x y ↔ RootTuple.Extends E D₂ x y := by
  constructor
  · intro hx a
    have he := (D₁.tail m).root_unique (D₂.tail m) h (y a)
    exact he.symm.trans (hx a)
  · intro hx a
    have he := (D₁.tail m).root_unique (D₂.tail m) h (y a)
    exact he.trans (hx a)

def RootTuple.transportEvolution {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    {h : Nat} (x : E₁.RootTuple h) : E₂.RootTuple h := he ▸ x

def ParentEdges.transportEvolution {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D : E₁.ParentEdges) : E₂.ParentEdges := he ▸ D

/-- Tuple extension is preserved across equality of level evolutions. -/
theorem RootTuple.extends_transport {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D : E₁.ParentEdges) {m h : Nat} (x : E₁.RootTuple m) (y : E₁.RootTuple (m + h)) :
    RootTuple.Extends E₁ D x y ↔ RootTuple.Extends E₂ (he ▸ D) (he ▸ x) (he ▸ y) := by
  cases he
  rfl

private theorem cast_boring_val {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    {h : Nat} (x : E₁.BoringRootTuple h) :
    ((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple h) he)) x).1 =
      (he ▸ x.1) := by
  cases he
  rfl

private theorem transport_root_apply_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    {h : Nat} (x : E₁.RootTuple h) (a₁ : Fin (E₁.width 0)) (a₂ : Fin (E₂.width 0))
    (ha : HEq a₁ a₂) : HEq ((RootTuple.transportEvolution he x) a₂) (x a₁) := by
  cases he
  cases ha
  rfl

end LevelEvolution
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Actual product tuples whose joint root-to-endpoint map is boring. -/
abbrev BoringProductTuple (h : Nat) :=
  {v : T.ProductLevel (0 + h) // (O.productToRoot B v).Boring}

/-- At any level, actual boring product tuples are exactly boring root tuples
for the zero-shifted evolution. -/
noncomputable def boringProductTailEquiv (h : Nat) :
    O.BoringProductTuple B h ≃ ((O.toLevelEvolution B).tail 0).BoringRootTuple h where
  toFun v := ⟨O.productToRoot B v.1, v.2⟩
  invFun x := by
    let hf := O.boring_rootTuple_components B x.2
    refine ⟨O.rootToProduct B x.1 hf, ?_⟩
    rw [O.productToRoot_rootToProduct B x.1 hf]
    exact x.2
  left_inv v := by
    apply Subtype.ext
    exact O.rootToProduct_productToRoot B v.1
  right_inv x := by
    apply Subtype.ext
    exact O.productToRoot_rootToProduct B x.1 (O.boring_rootTuple_components B x.2)

/-- The same bijection using the unshifted evolution. -/
noncomputable def boringProductRootEquiv (h : Nat) :
    O.BoringProductTuple B h ≃ (O.toLevelEvolution B).BoringRootTuple h :=
  (O.boringProductTailEquiv B h).trans
    (Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple h)
      (O.toLevelEvolution B).tail_zero))

/-- At each coordinate the root-tuple representation names exactly the
corresponding actual product node. -/
theorem boringProductRootEquiv_component (h : Nat) (v : O.BoringProductTuple B h) (i : Fin d) :
    HEq ((O.boringProductRootEquiv B h v).1 (O.rootIndexEquiv.symm i))
      ((O.enum (0 + h)).symm ⟨i, v.1 i⟩) := by
  let E := O.toLevelEvolution B
  let he : E.tail 0 = E := E.tail_zero
  have hv : (O.boringProductRootEquiv B h v).1 = RootTuple.transportEvolution he (O.productToRoot B v.1) := by
    exact cast_boring_val he ⟨O.productToRoot B v.1, v.2⟩
  rw [hv]
  have ht := transport_root_apply_heq he (O.productToRoot B v.1)
    (O.rootIndexEquiv.symm i) (O.rootIndexEquiv.symm i) HEq.rfl
  have hp : O.productToRoot B v.1 (O.rootIndexEquiv.symm i) =
      (O.enum (0 + h)).symm ⟨i, v.1 i⟩ := by
    change (O.enum (0 + h)).symm ⟨O.rootIndexEquiv (O.rootIndexEquiv.symm i),
      v.1 (O.rootIndexEquiv (O.rootIndexEquiv.symm i))⟩ = _
    exact congrArg (O.enum (0 + h)).symm
      (congrArg (fun j : Fin d => (⟨j, v.1 j⟩ : T.Level (0 + h)))
        (O.rootIndexEquiv.apply_symm_apply i))
  exact ht.trans (heq_of_eq hp)

/-- Every coloring of actual boring products induces a coloring of exactly
the corresponding boring root tuples. -/
noncomputable def productColourToRoots {κ : Type u}
    (colour : (h : Nat) → O.BoringProductTuple B h → κ) (h : Nat)
    (x : (O.toLevelEvolution B).BoringRootTuple h) : κ :=
  colour h ((O.boringProductRootEquiv B h).symm x)

theorem productColourToRoots_apply {κ : Type u}
    (colour : (h : Nat) → O.BoringProductTuple B h → κ) (h : Nat)
    (v : O.BoringProductTuple B h) :
    O.productColourToRoots B colour h (O.boringProductRootEquiv B h v) = colour h v := by
  simp [productColourToRoots]

/-- A path in the zero-shifted evolution follows actual forest ancestry. -/
theorem zeroShift_path_ancestor (P : ((O.toLevelEvolution B).tail 0).PathFamily)
    (a : Fin (((O.toLevelEvolution B).tail 0).width 0)) (k l : Nat) (hkl : k ≤ l) :
    T.Ancestor (O.enum (0 + k) (P.node a k)) (O.enum (0 + l) (P.node a l)) := by
  induction l, hkl using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ l hkl ih =>
      have he : O.enum (0 + (l + 1)) (P.node a (l + 1)) =
          T.nextNode (O.enum (0 + l) (P.node a l)) (P.child a l) := by
        rw [P.step]
        exact O.target_node B (0 + l) _ _
      apply T.ancestor_trans ih
      rw [he]
      exact T.ancestor_next _ _

/-- Coordinatewise extension of actual products agrees with the decoded
extension relation of their boring root tuples. -/
theorem boringProduct_extends_iff (m s : Nat)
    (v : O.BoringProductTuple B m) (w : O.BoringProductTuple B (m + s)) :
    (∀ i : Fin d, (v.1 i).1 ≤ (w.1 i).1) ↔
      RootTuple.Extends ((O.toLevelEvolution B).tail 0) ((O.parentEdges B).tail 0)
        (O.productToRoot B v.1) (O.productToRoot B w.1) := by
  obtain ⟨P, hp, _⟩ := w.2
  constructor
  · intro h a
    have hseg := ((O.parentEdges B).tail 0).root_segment P a m s
    rw [hp a] at hseg
    change (((O.parentEdges B).tail 0).tail m).root s (O.productToRoot B w.1 a) =
      O.productToRoot B v.1 a
    rw [hseg]
    apply (O.enum (0 + m)).injective
    apply T.ancestor_unique _ _ (O.enum (0 + (m + s)) (O.productToRoot B w.1 a))
    · have ha := O.zeroShift_path_ancestor B P a m (m + s) (Nat.le_add_right _ _)
      rw [hp a] at ha
      exact ha
    · simp only [productToRoot, Equiv.apply_symm_apply]
      exact ⟨rfl, h (O.rootIndexEquiv a)⟩
  · intro h i
    let a := O.rootIndexEquiv.symm i
    have hseg := ((O.parentEdges B).tail 0).root_segment P a m s
    rw [hp a] at hseg
    have hpre : P.node a m = O.productToRoot B v.1 a := hseg.symm.trans (h a)
    have ha := O.zeroShift_path_ancestor B P a m (m + s) (Nat.le_add_right _ _)
    rw [hpre, hp a] at ha
    simp only [productToRoot, Equiv.apply_symm_apply] at ha
    rcases ha with ⟨he, hle⟩
    cases he
    have hidx : O.rootIndexEquiv a = i := O.rootIndexEquiv.apply_symm_apply i
    rw [← hidx]
    exact hle

/-- The unshifted product/root equivalence also preserves componentwise
extension, independently of the chosen parent decoder. -/
theorem boringProduct_extends_iff_root (m s : Nat)
    (v : O.BoringProductTuple B m) (w : O.BoringProductTuple B (m + s)) :
    (∀ i : Fin d, (v.1 i).1 ≤ (w.1 i).1) ↔
      RootTuple.Extends (O.toLevelEvolution B) (O.parentEdges B)
        (O.boringProductRootEquiv B m v).1 (O.boringProductRootEquiv B (m + s) w).1 := by
  let E := O.toLevelEvolution B
  let he : E.tail 0 = E := E.tail_zero
  have hv : (O.boringProductRootEquiv B m v).1 = RootTuple.transportEvolution he (O.productToRoot B v.1) := by
    exact cast_boring_val he ⟨O.productToRoot B v.1, v.2⟩
  have hw : (O.boringProductRootEquiv B (m + s) w).1 = RootTuple.transportEvolution he (O.productToRoot B w.1) := by
    exact cast_boring_val he ⟨O.productToRoot B w.1, w.2⟩
  rw [hv, hw]
  calc
    (∀ i : Fin d, (v.1 i).1 ≤ (w.1 i).1) ↔
        RootTuple.Extends (E.tail 0) ((O.parentEdges B).tail 0)
          (O.productToRoot B v.1) (O.productToRoot B w.1) := O.boringProduct_extends_iff B m s v w
    _ ↔ RootTuple.Extends E (ParentEdges.transportEvolution he ((O.parentEdges B).tail 0))
          (RootTuple.transportEvolution he (O.productToRoot B v.1)) (RootTuple.transportEvolution he (O.productToRoot B w.1)) :=
      RootTuple.extends_transport he ((O.parentEdges B).tail 0) _ _
    _ ↔ RootTuple.Extends E (O.parentEdges B)
          (RootTuple.transportEvolution he (O.productToRoot B v.1)) (RootTuple.transportEvolution he (O.productToRoot B w.1)) :=
      RootTuple.extends_decoder_iff E (ParentEdges.transportEvolution he ((O.parentEdges B).tail 0)) (O.parentEdges B) _ _

/-- Apply a full boring path map to an actual boring product tuple. -/
noncomputable def boringProductImage (m h : Nat) (v : O.BoringProductTuple B m)
    (Q : ((O.toLevelEvolution B).tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    O.BoringProductTuple B (m + h) :=
  (O.boringProductRootEquiv B (m + h)).symm
    (RootTuple.image (O.toLevelEvolution B) (O.boringProductRootEquiv B m v) Q hQ)

/-- The product image has exactly the root-indexed endpoints of the path map. -/
theorem boringProductImage_root_spec (m h : Nat) (v : O.BoringProductTuple B m)
    (Q : ((O.toLevelEvolution B).tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    O.boringProductRootEquiv B (m + h) (O.boringProductImage B m h v Q hQ) =
      RootTuple.image (O.toLevelEvolution B) (O.boringProductRootEquiv B m v) Q hQ := by
  simp [boringProductImage]

/-- Homogeneity written with actual product tuples and coordinatewise
extension. -/
def ProductHomogeneous {κ : Type u} (m t h : Nat) (base : O.BoringProductTuple B m)
    (Q : ((O.toLevelEvolution B).tail (m + t)).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (colour : O.BoringProductTuple B ((m + t) + h) → κ) (c : κ) : Prop :=
  ∀ y : O.BoringProductTuple B (m + t), (∀ i : Fin d, (base.1 i).1 ≤ (y.1 i).1) →
    colour (O.boringProductImage B (m + t) h y Q hQ) = c

/-- Product homogeneity, with coordinatewise extension, is exactly the
homogeneity of the corresponding root-indexed tuples. -/
theorem productHomogeneous_iff_root {κ : Type u} (m t h : Nat) (base : O.BoringProductTuple B m)
    (Q : ((O.toLevelEvolution B).tail (m + t)).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (colour : O.BoringProductTuple B ((m + t) + h) → κ) (c : κ) :
    O.ProductHomogeneous B m t h base Q hQ colour c ↔
      RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m t h
        (O.boringProductRootEquiv B m base) Q hQ
        (fun z => colour ((O.boringProductRootEquiv B ((m + t) + h)).symm z)) c := by
  constructor
  · intro hh y hy
    let v := (O.boringProductRootEquiv B (m + t)).symm y
    have hv : ∀ i : Fin d, (base.1 i).1 ≤ (v.1 i).1 := by
      apply (O.boringProduct_extends_iff_root B m t base v).2
      simpa [v] using hy
    have hc := hh v hv
    change colour ((O.boringProductRootEquiv B ((m + t) + h)).symm
      (RootTuple.image (O.toLevelEvolution B) (O.boringProductRootEquiv B (m + t) v) Q hQ)) = c at hc
    simpa [v] using hc
  · intro hh y hy
    have he := (O.boringProduct_extends_iff_root B m t base y).1 hy
    exact hh (O.boringProductRootEquiv B (m + t) y) he

end OrderedForest
end BoringMilliken
