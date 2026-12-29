import BoringMilliken.StrongProductFactor
import BoringMilliken.ProtectedDensityComposition

/-! # Exact factorization of synchronized strong products -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree
variable {d : Nat} {T : Forest d} (S U : StrongVectorSubtree T)

/-- A contained synchronized vector strong tree factors through the
selected forest. One coordinate determines the common relative levels,
which are then valid in every coordinate. -/
theorem exists_composeVector_eq (hsub : U.Refines S) :
    ∃ Q : StrongVectorSubtree (T.selectedStrongForest S.coordinate), composeVector S Q = U := by
  let i₀ : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨K,hK,hL⟩ := StrongComposition.exists_levelFactor (S.coordinate i₀)
    (U.coordinate i₀) (hsub i₀)
  rw [U.synchronized i₀,S.synchronized i₀] at hL
  have he (i : Fin d) : (U.coordinate i).levels = (S.coordinate i).levels ∘ K := by
    rw [U.synchronized i,S.synchronized i,hL]
  let Q : StrongVectorSubtree (T.selectedStrongForest S.coordinate) :=
    ⟨fun i => StrongComposition.factor (S.coordinate i) (U.coordinate i) K hK (he i) (hsub i),
      K,hK,fun _ => rfl,S.dimension_pos⟩
  refine ⟨Q,?_⟩
  apply StrongVectorSubtree.ext_coordinate
  intro i
  exact StrongComposition.compose_factor (S.coordinate i) (U.coordinate i) K hK (he i) (hsub i)

variable (O : OrderedForest T) (B : O.BoringSystem)
variable (Q : StrongVectorSubtree (T.selectedStrongForest S.coordinate))
local notation "A" => O.selectedStrongOrdered B S.coordinate S.levels S.synchronized S.levels_strictMono
local notation "D" => O.selectedStrongBoringSystem B S.coordinate S.levels S.synchronized S.levels_strictMono

/-- Root boringness reflects from the geometric composite to the actual
selected forest. This uses the exact root-tuple preimage, not a
coordinatewise sufficient condition. -/
theorem composeVector_root_boring_reflect
    (hS : O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono)
    (hU : O.BoringStrongProduct B (composeVector S Q).coordinate (composeVector S Q).levels
      (composeVector S Q).synchronized (composeVector S Q).levels_strictMono) :
    ((A).rootTupleEndpoint D ((A).productToRoot D
      (strongRootProduct Q.coordinate Q.levels Q.synchronized))
      ((A).productToRoot_follows D (strongRootProduct Q.coordinate Q.levels Q.synchronized))).Boring D := by
  apply ((A).product_boring_iff_endpoint D _).1
  let V := composeVector S Q
  let v : O.BoringProductTuple B (S.levels (Q.levels 0)) :=
    ⟨strongRootProduct V.coordinate V.levels V.synchronized,
      (O.product_boring_iff_endpoint B _).2 hU.root_boring⟩
  obtain ⟨w,hw⟩ := O.selectedProductLift_surjective B S.coordinate S.levels S.synchronized
    S.levels_strictMono hS (Q.levels 0) v
    (fun i => StrongComposition.value_mem (S.coordinate i) (Q.coordinate i).root)
  have he : w.1 = strongRootProduct Q.coordinate Q.levels Q.synchronized := by
    funext i
    apply Subtype.ext
    apply StrongComposition.value_injective (S.coordinate i)
    have h := O.selectedProductLift_value B S.coordinate S.levels S.synchronized
      S.levels_strictMono hS (Q.levels 0) w i
    rw [hw] at h
    exact h.symm
  exact he ▸ w.2

end OrderedForest
end BoringMilliken
