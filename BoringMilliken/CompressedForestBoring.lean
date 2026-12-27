import BoringMilliken.CompressedForestTuples
import BoringMilliken.ThinPaths
import BoringMilliken.ProductColourTransport

/-! # Original boring tuples at retained levels

An original root tuple is boring exactly when it is boring in the actual
compressed forest. The transfer of arbitrary multi-gap witnesses remains open.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

theorem compressedRootTuple_boring_of_original (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) (x : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump n))
    (hx : RootTuple.Boring (O.toLevelEvolution B) x) :
    RootTuple.Boring
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)) x := by
  apply (O.compressedRootTuple_boring_iff B jump hj x).2
  exact O.thinRootTuple_boring_of_original B jump hj n x hx

/-- The original and compressed boring predicates agree on retained levels. -/
theorem compressedRootTuple_boring_iff_original (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) (x : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump n)) :
    RootTuple.Boring
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)) x ↔
    RootTuple.Boring (O.toLevelEvolution B) x := by
  rw [O.compressedRootTuple_boring_iff B jump hj x]
  exact O.thinRootTuple_boring_iff_original B jump hj n x

/-- Compressed tuple extension is exactly ancestry in the original forest. -/
theorem compressedRootTuple_extends_iff_original_ancestor (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n) {m t : Nat}
    (x : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump m))
    (y : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump (m + t))) :
    RootTuple.Extends
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj))
      ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj)) x y ↔
    ∀ a, T.Ancestor (O.enum (retainedLevel 0 jump m) (x a))
      (O.enum (retainedLevel 0 jump (m + t)) (y a)) := by
  let L := retainedLevel 0 jump
  let hs : StrictMono L := retainedLevel_strict 0 jump hj
  let C := T.compressed L rfl hs
  let O' := O.compressedOrdered B jump hj
  let B' := O.compressedBoringSystem B jump hj
  let e (k : Nat) := T.compressedLevelEquiv L rfl hs k
  have he (k : Nat) (z : Fin (O'.width k)) : (e k) (O'.enum k z) = O.enum (L k) z :=
    (e k).apply_symm_apply _
  constructor
  · intro h a
    have ha := O'.shifted_root_ancestor B' m t (y a)
    change C.Ancestor (O'.enum m (((O'.parentEdges B').tail m).root t (y a)))
      (O'.enum (m + t) (y a)) at ha
    rw [h a] at ha
    have hb := (T.compressedLevelEquiv_ancestor_iff L rfl hs (O'.enum m (x a))
      (O'.enum (m + t) (y a))).1 ha
    change T.Ancestor ((e m) (O'.enum m (x a)))
      ((e (m + t)) (O'.enum (m + t) (y a))) at hb
    rw [he m (x a), he (m + t) (y a)] at hb
    exact hb
  · intro h a
    apply O'.shifted_root_eq_of_ancestor B' m t (x a) (y a)
    apply (T.compressedLevelEquiv_ancestor_iff L rfl hs (O'.enum m (x a))
      (O'.enum (m + t) (y a))).2
    change T.Ancestor ((e m) (O'.enum m (x a)))
      ((e (m + t)) (O'.enum (m + t) (y a)))
    rw [he m (x a), he (m + t) (y a)]
    exact h a

/-- Actual boring root tuples at a retained level correspond bijectively. -/
noncomputable def originalCompressedRootTupleEquiv (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) : (O.toLevelEvolution B).BoringRootTuple (retainedLevel 0 jump n) ≃
      ((O.compressedOrdered B jump hj).toLevelEvolution
        (O.compressedBoringSystem B jump hj)).BoringRootTuple n where
  toFun x := ⟨x.1, (O.compressedRootTuple_boring_iff_original B jump hj n x.1).2 x.2⟩
  invFun x := ⟨x.1, (O.compressedRootTuple_boring_iff_original B jump hj n x.1).1 x.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- Restrict an original colouring to actual compressed boring tuples. -/
noncomputable def compressedOriginalRootColour {κ : Type u} (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (n : Nat) (x : ((O.compressedOrdered B jump hj).toLevelEvolution
      (O.compressedBoringSystem B jump hj)).BoringRootTuple n) : κ :=
  colour (retainedLevel 0 jump n) ((O.originalCompressedRootTupleEquiv B jump hj n).symm x)

/-- Boring product tuples correspond between the original and compressed
forests at every retained level. -/
noncomputable def originalCompressedBoringProductEquiv (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n) (n : Nat) :
    O.BoringProductTuple B (retainedLevel 0 jump n) ≃
      (O.compressedOrdered B jump hj).BoringProductTuple
        (O.compressedBoringSystem B jump hj) n :=
  (O.boringProductRootEquiv B (retainedLevel 0 jump n)).trans
    ((O.originalCompressedRootTupleEquiv B jump hj n).trans
      ((O.compressedOrdered B jump hj).boringProductRootEquiv
        (O.compressedBoringSystem B jump hj) n).symm)

/-- Compression preserves the enumeration of the original tree roots. -/
theorem compressedRootIndexEquiv_apply (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (a : Fin (O.width 0)) :
    (O.compressedOrdered B jump hj).rootIndexEquiv a = O.rootIndexEquiv a := by
  calc
    (O.compressedOrdered B jump hj).rootIndexEquiv a =
        ((O.compressedOrdered B jump hj).enum 0 a).1 :=
      (O.compressedOrdered B jump hj).rootIndexEquiv_apply a
    _ = (O.enum 0 a).1 := rfl
    _ = O.rootIndexEquiv a := (O.rootIndexEquiv_apply a).symm

/-- The boring-product equivalence preserves every root-indexed endpoint. -/
theorem originalCompressedBoringProductEquiv_root (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n) (n : Nat)
    (v : O.BoringProductTuple B (retainedLevel 0 jump n)) :
    ((O.compressedOrdered B jump hj).boringProductRootEquiv
      (O.compressedBoringSystem B jump hj) n
      (O.originalCompressedBoringProductEquiv B jump hj n v)).1 =
      (O.boringProductRootEquiv B (retainedLevel 0 jump n) v).1 := by
  simp [originalCompressedBoringProductEquiv, originalCompressedRootTupleEquiv]
  rfl

/-- Restrict a colouring of original boring products to compressed levels. -/
noncomputable def compressedOriginalProductColour {κ : Type u} (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (n : Nat) (v : (O.compressedOrdered B jump hj).BoringProductTuple
      (O.compressedBoringSystem B jump hj) n) : κ :=
  colour (retainedLevel 0 jump n) ((O.originalCompressedBoringProductEquiv B jump hj n).symm v)

theorem compressedOriginalProductColour_apply {κ : Type u} (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n) (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (n : Nat) (v : O.BoringProductTuple B (retainedLevel 0 jump n)) :
    O.compressedOriginalProductColour B jump hj colour n
      (O.originalCompressedBoringProductEquiv B jump hj n v) =
        colour (retainedLevel 0 jump n) v := by
  simp [compressedOriginalProductColour]

end OrderedForest
end BoringMilliken
