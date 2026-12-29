import BoringMilliken.DensityConeTransport
import BoringMilliken.DensityForestAmplification
import BoringMilliken.DensityIndependentTransport

/-! # The split cone forest used in the density height induction -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)

/-- Each immediate successor is tagged by its original coordinate. -/
abbrev SplitChild := Σ i : Fin d, ForestChild T j x i

/-- An arbitrary enumeration of the actual finite set of tagged children. -/
noncomputable def splitEnum : Fin (Fintype.card (SplitChild T j x)) ≃ SplitChild T j x :=
  (Fintype.equivFin _).symm

/-- Repeat the original coordinates once per immediate successor. -/
noncomputable def splitAmbient : Forest (Fintype.card (SplitChild T j x)) :=
  fun q => T ((splitEnum T j x q).1)

/-- The roots of the new cone coordinates, on the original next level. -/
noncomputable def splitBase : (splitAmbient T j x).ProductLevel (j+1) :=
  fun q => (splitEnum T j x q).2.val

/-- An actual pruned ambient tree for every immediate successor. -/
noncomputable def splitConeForest : Forest (Fintype.card (SplitChild T j x)) :=
  (splitAmbient T j x).coneForest (j+1) (splitBase T j x)

/-- A split coordinate is supplied with its original coordinate's bound. -/
noncomputable def splitBounds (b : Fin d → ℕ) : Fin (Fintype.card (SplitChild T j x)) → ℕ :=
  fun q => b (splitEnum T j x q).1

theorem nodeLevel_nonempty (U : Milliken.AmbientTree) (k : ℕ) :
    Nonempty (NodeLevel U k) := by
  induction k with
  | zero => exact ⟨default⟩
  | succ k ih =>
    obtain ⟨u⟩ := ih
    obtain ⟨v,hv⟩ := treeParent_surjective U k u
    exact ⟨v⟩

/-- Forest branching bounds control every individual coordinate node:
all the other coordinates have nonempty levels. -/
theorem ForestBranchingBound.coordinate {b : Fin d → ℕ} (h : ForestBranchingBound T b)
    (k : ℕ) (i : Fin d) (u : NodeLevel (T i) k) :
    (children (treeParent (T i)) k u).card ≤ b i := by
  classical
  let v : T.ProductLevel k := fun i => Classical.choice (nodeLevel_nonempty (T i) k)
  let z : T.ProductLevel k := Function.update v i u
  simpa [z] using h k z i

theorem splitConeForest_branching (b : Fin d → ℕ) (h : ForestBranchingBound T b) :
    ForestBranchingBound (splitConeForest T j x) (splitBounds T j x b) := by
  intro k z q
  exact (cone_children_card (splitAmbient T j x) (j+1) (splitBase T j x) q k (z q)).trans_le
    (ForestBranchingBound.coordinate T h (j+1+k) (splitEnum T j x q).1 _)

theorem splitBounds_pos (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) :
    ∀ q, 0 < splitBounds T j x b q :=
  fun q => hb (splitEnum T j x q).1

/-- Map a split product tuple to its original array of continuations, with
one entry for each tagged child. -/
noncomputable def splitArray (k : ℕ) (z : (splitConeForest T j x).ProductLevel k) :
    ∀ i : Fin d, ForestChild T j x i → NodeLevel (T i) (j+1+k) :=
  Equiv.piCurry (fun i (_ : ForestChild T j x i) => NodeLevel (T i) (j+1+k))
    (Equiv.piCongrLeft (fun a : SplitChild T j x => NodeLevel (T a.1) (j+1+k))
      (splitEnum T j x) (fun q => coneNodeMap (splitAmbient T j x) (j+1) (splitBase T j x) q k (z q)))

/-- The good product in the split forest is exactly the event that
every readout of the original continuation array belongs to the event. -/
noncomputable def splitDenseEvent (k : ℕ) (D : Finset (T.ProductLevel (j+1+k))) :
    Finset ((splitConeForest T j x).ProductLevel k) :=
  Finset.univ.filter (fun z => gridGood (fun y => y ∈ D) (splitArray T j x k z))

theorem mem_splitDenseEvent (k : ℕ) (D : Finset (T.ProductLevel (j+1+k)))
    (z : (splitConeForest T j x).ProductLevel k) :
    z ∈ splitDenseEvent T j x k D ↔ gridGood (fun y => y ∈ D) (splitArray T j x k z) := by
  simp [splitDenseEvent]

end BoringMilliken.Density
