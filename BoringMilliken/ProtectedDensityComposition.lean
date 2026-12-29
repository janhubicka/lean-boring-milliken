import BoringMilliken.RootSetDensity
import BoringMilliken.RelativeDensityLift

/-! # Protected density refinements compose into the original forest -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
variable (S : StrongVectorSubtree T)
local notation "A" => O.selectedStrongOrdered B S.coordinate S.levels S.synchronized S.levels_strictMono
local notation "D" => O.selectedStrongBoringSystem B S.coordinate S.levels S.synchronized S.levels_strictMono
variable (Q : StrongVectorSubtree (T.selectedStrongForest S.coordinate))

/-- The actual composition of synchronized strong products. -/
noncomputable def composeVector : StrongVectorSubtree T where
  coordinate := fun i => StrongComposition.compose (S.coordinate i) (Q.coordinate i)
  levels := S.levels ∘ Q.levels
  levels_strictMono := S.levels_strictMono.comp Q.levels_strictMono
  synchronized := by
    intro i
    change (S.coordinate i).levels ∘ (Q.coordinate i).levels = S.levels ∘ Q.levels
    rw [S.synchronized i,Q.synchronized i]
  dimension_pos := S.dimension_pos

theorem composeVector_subset (i : Fin d) :
    ((composeVector S Q).coordinate i).carrier ⊆ (S.coordinate i).carrier :=
  StrongComposition.compose_subset (S.coordinate i) (Q.coordinate i)

/-- Composition is boring in the original forest, including at the root. -/
theorem composeVector_boring
    (hS : O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono)
    (hQ : (A).BoringStrongProduct D Q.coordinate Q.levels Q.synchronized Q.levels_strictMono) :
    O.BoringStrongProduct B (composeVector S Q).coordinate (composeVector S Q).levels
      (composeVector S Q).synchronized (composeVector S Q).levels_strictMono := by
  let U := composeVector S Q
  constructor
  · let v : (A).BoringProductTuple D (Q.levels 0) := ⟨strongRootProduct Q.coordinate Q.levels Q.synchronized,
      ((A).product_boring_iff_endpoint D _).2 hQ.root_boring⟩
    let w := O.selectedProductLift B S.coordinate S.levels S.synchronized S.levels_strictMono hS (Q.levels 0) v
    have hw : w.1 = strongRootProduct U.coordinate U.levels U.synchronized := by
      funext i
      apply Subtype.ext
      exact O.selectedProductLift_value B S.coordinate S.levels S.synchronized S.levels_strictMono hS (Q.levels 0) v i
    exact (O.product_boring_iff_endpoint B _).1 (hw ▸ w.2)
  · intro n
    exact O.composeStrong_boundary_boring B S.coordinate S.levels S.synchronized S.levels_strictMono
      Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hS.boundary_boring hQ.boundary_boring n

/-- An induced selected node lies in the composite exactly when it lies
in the inner refinement. -/
theorem composeVector_mem_iff (i : Fin d) (x : T.selectedStrongForest S.coordinate i) :
    StrongComposition.value (S.coordinate i) x ∈ ((composeVector S Q).coordinate i).carrier ↔
      x ∈ (Q.coordinate i).carrier := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (StrongComposition.value_injective (S.coordinate i) he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- No protected source level is changed by composition. -/
theorem composeVector_sourceLevel (m : ℕ) (hlevels : ∀ k ≤ m, Q.levels k = k)
    (i : Fin d) : ((composeVector S Q).coordinate i).sourceLevel m = (S.coordinate i).sourceLevel m := by
  let R := S.coordinate i
  let V : StrongSubtree (StrongComposition.Compressed R) := Q.coordinate i
  have hf : V.sourceLevel m = {x : StrongComposition.Compressed R |
      (StrongComposition.Compressed R).level x = m} :=
    ProtectedInitialLevels.sourceLevel_eq_full V m
      (fun k hk => (congrFun (Q.synchronized i) k).trans (hlevels k hk)) m (Nat.le_refl m)
  change (StrongComposition.compose R V).sourceLevel m = R.sourceLevel m
  rw [StrongComposition.compose_sourceLevel, hf]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨StrongComposition.value_mem R x,
      (StrongComposition.value_level R x).trans (congrArg R.levels hx)⟩
  · intro hz
    let x : StrongComposition.Compressed R := ⟨m, ⟨z, hz.1, hz.2⟩⟩
    refine ⟨x, ?_, rfl⟩
    exact Milliken.GeneralTree.CompressedSourceSelection.compressedAmbient_level_eq_index R sourceIdentity x

theorem composeVector_prefix (s : ℕ) (hlevels : ∀ k < s, Q.levels k = k) (i : Fin d) :
    r s ((composeVector S Q).coordinate i) = r s (S.coordinate i) := by
  apply FiniteApprox.ext_carrier
  change ((composeVector S Q).coordinate i).initialPart s = (S.coordinate i).initialPart s
  ext x
  constructor
  · rintro ⟨hx,j,hj,hlev⟩
    have h := Set.ext_iff.mp (composeVector_sourceLevel S Q j (fun k hk => hlevels k (lt_of_le_of_lt hk hj)) i) x
    have hx' := h.mp ⟨hx,hlev⟩
    exact ⟨hx'.1,j,hj,hx'.2⟩
  · rintro ⟨hx,j,hj,hlev⟩
    have h := Set.ext_iff.mp (composeVector_sourceLevel S Q j (fun k hk => hlevels k (lt_of_le_of_lt hk hj)) i) x
    have hx' := h.mpr ⟨hx,hlev⟩
    exact ⟨hx'.1,j,hj,hx'.2⟩

/-- The exact protected-density readout in the selected forest is
equivalent to checking the ambient composite carrier. -/
theorem composeVector_protectedDensity (s : ℕ) (X : Finset (Fin ((A).width s)))
    (n : ℕ)
    (C : Finset ((goodForest (((A).rootSetConeModel D s X).ordered.singletonEdges
      ((A).rootSetConeModel D s X).boringSystem)).ProductLevel n))
    (hC : (A).ProtectedDensityAt D s X Q n C) :
    ∀ w : (goodForest (((A).rootSetConeModel D s X).ordered.singletonEdges
      ((A).rootSetConeModel D s X).boringSystem)).ProductLevel n,
      (∀ i, let y := (A).rootSetGoodValue D s X n w i
        StrongComposition.value (S.coordinate y.1) y.2.1 ∈ ((composeVector S Q).coordinate y.1).carrier) →
      w ∈ C := by
  intro w hw
  apply hC w
  intro i
  exact (composeVector_mem_iff S Q _ _).mp (hw i)

end OrderedForest
end BoringMilliken
