import BoringMilliken.RootSetConeForest
import BoringMilliken.AllLevelCompletion
import BoringMilliken.AllLevelGraftExact

/-! # Exact protected density refinement on arbitrary selected cones -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))
set_option quotPrecheck false
local notation "F" => (O.shiftedEdges B s).rootSetFreeCones X
local notation "M" => O.rootSetConeModel B s X

/-- Keep the original ambient node represented by a selected-cone node. -/
noncomputable def rootSetConeValue (k : ℕ) (x : (O.rootSetConeForest s X).Level k) :
    T.Level (s+k) := O.allLevelConeValue s k (O.rootSetConeEmbed s X x)

variable (Q : StrongVectorSubtree (O.rootSetConeForest s X))
  (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono)

/-- Complete the selected vector on all cones simultaneously. -/
noncomputable def rootSetCompleted (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) :
    ∀ i, StrongSubtree (O.allLevelCones s i) :=
  O.allLevelCompletedProduct B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

theorem rootSetCompleted_levels (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) :
    ∀ i, (O.rootSetCompleted B s X Q hQ i).levels = Q.levels :=
  O.allLevelCompletedProduct_levels B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

theorem rootSetCompleted_boring (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) :
    (O.allLevelConeModel B s).ordered.BoringStrongProduct (O.allLevelConeModel B s).boringSystem
      (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono :=
  O.allLevelCompletedProduct_boring B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

/-- A boring strong product on arbitrary selected cones extends to a
protected ambient boring strong vector, retaining the chosen tail. -/
noncomputable def rootSetGraft (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) : StrongVectorSubtree T where
  coordinate := O.allConePathGraft B s (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono (O.rootSetCompleted_boring B s X Q hQ)
  levels := ProtectedInitialLevels.levels s Q.levels
  levels_strictMono := ProtectedInitialLevels.levels_strictMono s Q.levels Q.levels_strictMono
  synchronized := O.allConePathGraft_levels B s (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono (O.rootSetCompleted_boring B s X Q hQ)
  dimension_pos := hd

theorem rootSetGraft_boring (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) :
    let U : StrongVectorSubtree T := O.rootSetGraft B s X Q hQ hd
    O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono :=
  O.allConePathGraft_boring B s (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono (O.rootSetCompleted_boring B s X Q hQ)

theorem rootSetGraft_prefix (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (i : Fin d) :
    r s ((O.rootSetGraft B s X Q hQ hd).coordinate i) = r s (identityStrongSubtree (T i)) :=
  O.allConePathGraft_prefix B s (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono (O.rootSetCompleted_boring B s X Q hQ) i

/-- The selected cones of the ambient graft have exactly the prescribed
carrier, including the converse containment at every later level. -/
theorem rootSetGraft_carrier_iff (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (k : ℕ)
    (x : (O.rootSetConeForest s X).Level k) :
    let y := O.rootSetConeValue s X k x
    x.2.1 ∈ (Q.coordinate x.1).carrier ↔
      y.2.1 ∈ ((O.rootSetGraft B s X Q hQ hd).coordinate y.1).carrier := by
  let i := (O.rootSetConeEnum B s X k).symm x
  have hx : (O.rootSetConeEnum B s X k) i = x := (O.rootSetConeEnum B s X k).apply_symm_apply x
  have ha := O.allLevelCompletedProduct_original_carrier_iff B s F M Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono hQ k i
  have he := O.allLevelFreeSelection_index B s F k i
  dsimp only at ha
  rw [he] at ha
  change (O.rootSetConeEnum B s X k i).2.1 ∈ (Q.coordinate (O.rootSetConeEnum B s X k i).1).carrier ↔
    (O.allLevelConeEnum B s k (((F).index k).index i)).2.1 ∈
      (O.rootSetCompleted B s X Q hQ (O.allLevelConeEnum B s k (((F).index k).index i)).1).carrier at ha
  rw [hx] at ha
  have hg := O.allConePathGraft_tail_carrier_iff B s (O.rootSetCompleted B s X Q hQ) Q.levels (O.rootSetCompleted_levels B s X Q hQ) Q.levels_strictMono (O.rootSetCompleted_boring B s X Q hQ)
    k (((F).index k).index i)
  have hy : O.rootSetConeValue s X k x = O.enum (s+k) (((F).index k).index i) := by
    rw [← hx]
    exact O.rootSetConeEnum_ambient B s X k i
  dsimp only
  rw [hy]
  exact ha.trans hg.symm

/-- Convert a good-forest node to the corresponding actual original cone
node at precisely the same level. -/
noncomputable def rootSetGoodValue (k : ℕ)
    (w : (goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel k)
    (i : Fin X.card) : T.Level (s+k) :=
  O.rootSetConeValue s X k
    ⟨i,⟨(w i).val.val,
      (((M).ordered.singletonEdges (M).boringSystem i).kernel.ambient_level (w i).val).symm.trans (w i).property⟩⟩

/-- The actual density readout on the protected graft: if every coordinate
of a good tuple is present in the selected graft frontier, the tuple must
be one of the specified dense products. -/
theorem rootSetGraft_good (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (q : ℕ)
    (C : Finset ((goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel (Q.levels q)))
    (hC : IndependentLevelGood ((M).ordered.singletonEdges (M).boringSystem) Q q C) :
    ∀ w : (goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel (Q.levels q),
      (∀ i, let y := O.rootSetGoodValue B s X (Q.levels q) w i
        y.2.1 ∈ ((O.rootSetGraft B s X Q hQ hd).coordinate y.1).carrier) →
      w ∈ C := by
  intro w hw
  apply hC w
  intro i
  let x : (O.rootSetConeForest s X).Level (Q.levels q) :=
    ⟨i,⟨(w i).val.val,
      (((M).ordered.singletonEdges (M).boringSystem i).kernel.ambient_level (w i).val).symm.trans (w i).property⟩⟩
  have hmem := (O.rootSetGraft_carrier_iff B s X Q hQ hd _ x).2 (hw i)
  exact ⟨hmem,x.2.2.trans (congrFun (Q.synchronized i) q).symm⟩

end OrderedForest
end BoringMilliken
