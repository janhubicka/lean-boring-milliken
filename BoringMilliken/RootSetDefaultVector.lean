import BoringMilliken.FreeConeSelection
import BoringMilliken.DefaultBranchVector

/-! # The common free-cone vector

Several default branches to the left of the same selected roots share one
unconditioned free evolution. The vector colours a boring tuple in this
common evolution by adjoining each branch. If an actual ordered forest has
the given boring tuples, the lower-dimensional strong theorem makes this
vector constant on a strong product. Identifying that forest and its tuples
with a particular manuscript cone family remains a separate obligation.
-/
namespace BoringMilliken
namespace LevelEvolution

variable {E : LevelEvolution} (D : E.ParentEdges) {ι : Type u} {κ : Type v}

/-- The colour vector for finitely many default roots and one common set of
free roots. -/
noncomputable def ParentEdges.rootSetDefaultColourVector
    (roots : Finset (Fin (E.width 0))) (branches : ι → Fin (E.width 0))
    (hleft : ∀ i r, r ∈ roots → branches i < r)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple n) : ι → κ :=
  defaultBranchColourVector (D.rootSetFreeCones roots).unconditionedEvolution
    (fun i => D.rootSetDefaultBranch roots (branches i) (hleft i))
    (fun i => D.rootSetDefaultBranch_child roots (branches i) (hleft i))
    (fun i => D.rootSetDefaultBranch_unconditioned roots (branches i) (hleft i))
    colour n x

end LevelEvolution
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  {E : LevelEvolution} (D : E.ParentEdges) {ι : Type u} {κ : Type v}

/-- A single strong product makes every colour in the shared-cone vector
constant, provided its boring tuples have been identified with the actual
lower-dimensional forest's boring tuples. -/
theorem productStrong_rootSetDefaultVector [Fintype ι] [Fintype κ]
    (roots : Finset (Fin (E.width 0))) (branches : ι → Fin (E.width 0))
    (hleft : ∀ i r, r ∈ roots → branches i < r)
    (tupleEquiv : ∀ n, (O.toLevelEvolution B).BoringRootTuple n ≃
      (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple n)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : O.BoringStrongProduct B S levels hs hlevels) (c : ι → κ),
      ∀ n (v : O.BoringProductTuple B (levels n)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        D.rootSetDefaultColourVector roots branches hleft colour (levels n)
          (tupleEquiv (levels n) (O.boringProductRootEquiv B (levels n) v)) = c := by
  let vector : (n : Nat) → O.BoringProductTuple B n → ι → κ := fun n v =>
    D.rootSetDefaultColourVector roots branches hleft colour n
      (tupleEquiv n (O.boringProductRootEquiv B n v))
  obtain ⟨levels, hlevels, S, hs, hS, c, hc⟩ := hstrong T O B vector
  exact ⟨levels, hlevels, S, hs, hS, c, fun n v hv => hc n v hv⟩

end OrderedForest
end BoringMilliken
