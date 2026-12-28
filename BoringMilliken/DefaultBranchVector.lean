import BoringMilliken.DefaultBranchConditioning
import BoringMilliken.DenseImpliesStrong

/-! # The finite colour vector for stabilization

For a finite family of default branches with a common free cone evolution,
all coordinates of the manuscript's vector are defined on every boring free
tuple. A strong product homogeneous for the vector makes every coordinate
constant simultaneously. The identification with the actual cones at an
arbitrary refinement stage and the refinement/fusion remain separate.
-/
namespace BoringMilliken
namespace LevelEvolution

variable {E : LevelEvolution} {ι : Type u} {κ : Type v}

/-- The finite vector of ambient colours obtained by adjoining each default
branch to the same boring tuple of the common free evolution. -/
noncomputable def defaultBranchColourVector (G : LevelEvolution)
    (C : ι → E.BranchConditioning)
    (hdefault : ∀ i k, (C i).child k = (E.safety k).defaultChild ((C i).node k))
    (hG : ∀ i, (C i).unconditionedFreeEvolution = G)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : G.BoringRootTuple n) : ι → κ :=
  fun i => (C i).defaultBranchColour (hdefault i) colour n ((hG i).symm ▸ x)

end LevelEvolution
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  {E : LevelEvolution} {ι : Type u} {κ : Type v}

/-- Applying the strong product theorem to the vector makes all of its
coordinate colourings constant on one common boring strong product. -/
theorem productStrong_defaultBranchColourVector [Fintype ι] [Fintype κ]
    (C : ι → E.BranchConditioning)
    (hdefault : ∀ i k, (C i).child k = (E.safety k).defaultChild ((C i).node k))
    (hG : ∀ i, (C i).unconditionedFreeEvolution = O.toLevelEvolution B)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : O.BoringStrongProduct B S levels hs hlevels) (c : ι → κ),
      ∀ i n (v : O.BoringProductTuple B (levels n)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        (C i).defaultBranchColour (hdefault i) colour (levels n)
          ((hG i).symm ▸ O.boringProductRootEquiv B (levels n) v) = c i := by
  let vector : (n : Nat) → O.BoringProductTuple B n → ι → κ := fun n v =>
    defaultBranchColourVector (O.toLevelEvolution B) C hdefault hG colour n (O.boringProductRootEquiv B n v)
  obtain ⟨levels, hlevels, S, hs, hS, c, hc⟩ := hstrong T O B vector
  refine ⟨levels, hlevels, S, hs, hS, c, ?_⟩
  intro i n v hv
  exact congrFun (hc n v hv) i

end OrderedForest
end BoringMilliken
