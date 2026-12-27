import BoringMilliken.CompressedForestBoring

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem enum_component_cast {s t : Nat} (h : s = t) (i : Fin d)
    (z : {x : T i // (T i).level x = s}) :
    HEq ((O.enum t).symm ⟨i, h ▸ z⟩) ((O.enum s).symm ⟨i, z⟩) := by
  cases h
  rfl

private theorem product_cast_apply {s t : Nat} (h : s = t)
    (v : T.ProductLevel s) (i : Fin d) : ((h ▸ v) : T.ProductLevel t) i = h ▸ v i := by
  cases h
  rfl

/-- The boring-product correspondence sends each actual compressed node
to the same original node under the ambient level equivalence. -/
theorem originalCompressedBoringProductEquiv_nodes (jump : Nat → Nat)
    (hj : ∀ n, 0 < jump n) (n : Nat)
    (v : O.BoringProductTuple B (retainedLevel 0 jump n)) :
    T.compressedProductEquiv (retainedLevel 0 jump) rfl (retainedLevel_strict 0 jump hj) n
      ((Nat.zero_add n) ▸ (O.originalCompressedBoringProductEquiv B jump hj n v).1) =
        (Nat.zero_add (retainedLevel 0 jump n)) ▸ v.1 := by
  let L := retainedLevel 0 jump
  let hs := retainedLevel_strict 0 jump hj
  let O' := O.compressedOrdered B jump hj
  let B' := O.compressedBoringSystem B jump hj
  let v' := O.originalCompressedBoringProductEquiv B jump hj n v
  have hr : O'.rootIndexEquiv = O.rootIndexEquiv := by
    apply Equiv.ext
    intro a
    exact O.compressedRootIndexEquiv_apply B jump hj a
  funext i
  have hc := O'.boringProductRootEquiv_component B' n v' i
  rw [hr] at hc
  have ho := O.boringProductRootEquiv_component B (L n) v i
  have hr' := congrFun (O.originalCompressedBoringProductEquiv_root B jump hj n v)
    (O.rootIndexEquiv.symm i)
  have hi : HEq ((O'.enum (0 + n)).symm ⟨i, v'.1 i⟩)
      ((O.enum (0 + L n)).symm ⟨i, v.1 i⟩) :=
    hc.symm.trans ((heq_of_eq hr').trans ho)
  have hi' : (O'.enum n).symm ⟨i, (Nat.zero_add n) ▸ v'.1 i⟩ =
      (O.enum (L n)).symm ⟨i, (Nat.zero_add (L n)) ▸ v.1 i⟩ := by
    apply eq_of_heq
    exact (O'.enum_component_cast (Nat.zero_add n) i (v'.1 i)).trans
      (hi.trans (O.enum_component_cast (Nat.zero_add (L n)) i (v.1 i)).symm)
  change (O.enum (L n)).symm
    ((T.compressedLevelEquiv L rfl hs n) ⟨i, (Nat.zero_add n) ▸ v'.1 i⟩) =
      (O.enum (L n)).symm ⟨i, (Nat.zero_add (L n)) ▸ v.1 i⟩ at hi'
  have hsigma := (O.enum (L n)).symm.injective hi'
  change CompressedSourceBridge.ambientLevelEquiv (U := T i) (Forest.retention L rfl hs) n
    (((Nat.zero_add n) ▸ v'.1 : (T.compressed L rfl hs).ProductLevel n) i) =
      (((Nat.zero_add (L n)) ▸ v.1 : T.ProductLevel (L n)) i)
  rw [product_cast_apply, product_cast_apply]
  exact eq_of_heq (Sigma.mk.inj hsigma).2

end OrderedForest
end BoringMilliken
