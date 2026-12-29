import BoringMilliken.ActualFusionGeometry

/-! # The single strong tree determined by frozen levels

The construction uses only the geometric strong-tree interface. Every
finite source level of the fusion is exactly the corresponding frozen
level, so it is suitable for the separate verification of joint boring
boundary maps and stability.
-/
namespace BoringMilliken
open Milliken Milliken.GeneralTree

namespace FrozenStrongFusion
variable {U : AmbientTree} (S : Nat → StrongSubtree U)

/-- Diagonal level numbers of a sequence of synchronized approximations. -/
def levels (n : Nat) : Nat := (S n).levels n

/-- All actual frozen nodes, with no additional nodes. -/
def carrier : Set U := {z | ∃ n, z ∈ (S n).sourceLevel n}

variable (hlevel : ∀ m n, m ≤ n → (S n).levels m = (S m).levels m)
variable (hsource : ∀ m n, m ≤ n → (S n).sourceLevel m = (S m).sourceLevel m)

include hlevel in
theorem levels_strictMono : StrictMono (levels S) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (S n).levels n < (S (n+1)).levels (n+1)
  rw [← hlevel n (n+1) (Nat.le_succ n)]
  exact (S (n+1)).levels_strictMono (Nat.lt_succ_self n)

include hlevel in
/-- At each diagonal level, membership in the union is exactly membership
in the frozen source level. -/
theorem mem_sourceLevel_iff (z : U) (n : Nat) (hz : U.level z = levels S n) :
    z ∈ carrier S ↔ z ∈ (S n).sourceLevel n := by
  constructor
  · rintro ⟨k, hk⟩
    have he : levels S k = levels S n := hk.2.symm.trans hz
    obtain rfl := (levels_strictMono S hlevel).injective he
    exact hk
  · intro hn
    exact ⟨n, hn⟩

include hlevel hsource in
/-- The diagonal of the frozen actual levels forms one strong subtree.
The successor and predecessor witnesses are taken from the finite stage
at which both adjacent levels have already frozen. -/
noncomputable def fusion : StrongSubtree U where
  carrier := carrier S
  levels := levels S
  levels_strictMono := levels_strictMono S hlevel
  root := (S 0).root
  root_mem := ⟨0, (S 0).root_mem, (S 0).root_level⟩
  root_level := (S 0).root_level
  root_below := by
    rintro z ⟨n, hz⟩
    have hr : (S 0).root ∈ (S n).sourceLevel 0 := by
      rw [hsource 0 n (Nat.zero_le n)]
      exact ⟨(S 0).root_mem, (S 0).root_level⟩
    have he : (S n).root = (S 0).root :=
      U.eq_of_le_of_level_eq ((S n).root_below _ hr.1) ((S n).root_level.trans hr.2.symm)
    rw [← he]
    exact (S n).root_below z hz.1
  carrier_levels := by
    rintro z ⟨n, hz⟩
    exact ⟨n, hz.2⟩
  predecessor_exists := by
    intro n z hz hlev
    have hz' := (mem_sourceLevel_iff S hlevel z (n+1) hlev).1 hz
    obtain ⟨x, hx, hxl, hle⟩ := (S (n+1)).predecessor_exists n z hz'.1 hz'.2
    have hmem : x ∈ (S (n+1)).sourceLevel n := ⟨hx, hxl⟩
    rw [hsource n (n+1) (Nat.le_succ n)] at hmem
    exact ⟨x, ⟨n, hmem⟩, hmem.2, hle⟩
  successor_unique := by
    intro n z hz hlev y hy
    have hz' := (mem_sourceLevel_iff S hlevel z n hlev).1 hz
    have hz'' : z ∈ (S (n+1)).sourceLevel n := by
      rw [hsource n (n+1) (Nat.le_succ n)]
      exact hz'
    obtain ⟨w, hw, hu⟩ := (S (n+1)).successor_unique n z hz''.1 hz''.2 y hy
    refine ⟨w, ⟨⟨n+1, hw.1, hw.2.1⟩, hw.2.1, hw.2.2⟩, ?_⟩
    intro v hv
    have hv' := (mem_sourceLevel_iff S hlevel v (n+1) hv.2.1).1 hv.1
    exact hu v ⟨hv'.1, hv'.2, hv.2.2⟩

/-- Every level of the single fusion is literally its frozen source level. -/
theorem fusion_sourceLevel (n : Nat) :
    (fusion S hlevel hsource).sourceLevel n = (S n).sourceLevel n := by
  ext z
  constructor
  · intro hz
    exact (mem_sourceLevel_iff S hlevel z n hz.2).1 hz.1
  · intro hz
    exact ⟨⟨n, hz⟩, hz.2⟩

/-- The diagonal fusion is contained in every stage when the sequence
is nested. Earlier frozen nodes persist by the source-level equality;
later ones persist by carrier inclusion. -/
theorem fusion_subset (hsub : ∀ n, (S (n+1)).carrier ⊆ (S n).carrier) (n : Nat) :
    (fusion S hlevel hsource).carrier ⊆ (S n).carrier := by
  have hanti : ∀ a b, a ≤ b → (S b).carrier ⊆ (S a).carrier := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ b hab ih => exact (hsub b).trans ih
  rintro z ⟨m, hm⟩
  by_cases h : n ≤ m
  · exact hanti n m h hm.1
  · have hm' : z ∈ (S n).sourceLevel m := by
      rw [hsource m n (by omega)]
      exact hm
    exact hm'.1

end FrozenStrongFusion

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- The single geometric fusion of the actual stabilization schedule in
each coordinate of the original forest. -/
noncomputable def actualFusionTrees (hstrong : VectorStrong d κ) (i : Fin (d+1)) :
    StrongSubtree (X.forest i) := by
  let S := fun n => (X.actualSchedule hstrong n).refinement.trees i
  exact FrozenStrongFusion.fusion S
    (fun m n hm => (congrFun ((X.actualSchedule hstrong n).refinement.levels_eq i) m).trans
      ((X.actualSchedule_level_frozen hstrong m n hm).trans
        (congrFun ((X.actualSchedule hstrong m).refinement.levels_eq i) m).symm))
    (fun m n hm => X.actualSchedule_sourceLevel_frozen hstrong m n hm i)

/-- All fusion trees have the same diagonal level set. -/
theorem actualFusionTrees_levels (hstrong : VectorStrong d κ) (i : Fin (d+1)) :
    (X.actualFusionTrees hstrong i).levels = fun n => (X.actualSchedule hstrong n).refinement.levels n := by
  funext n
  exact congrFun ((X.actualSchedule hstrong n).refinement.levels_eq i) n

/-- Every frozen level of each actual fusion tree is exactly the level
of the schedule at its processing frontier. -/
theorem actualFusionTrees_sourceLevel (hstrong : VectorStrong d κ) (i : Fin (d+1)) (n : Nat) :
    (X.actualFusionTrees hstrong i).sourceLevel n =
      ((X.actualSchedule hstrong n).refinement.trees i).sourceLevel n :=
  FrozenStrongFusion.fusion_sourceLevel
    (fun k => (X.actualSchedule hstrong k).refinement.trees i)
    (fun m k hm => (congrFun ((X.actualSchedule hstrong k).refinement.levels_eq i) m).trans
      ((X.actualSchedule_level_frozen hstrong m k hm).trans
        (congrFun ((X.actualSchedule hstrong m).refinement.levels_eq i) m).symm))
    (fun m k hm => X.actualSchedule_sourceLevel_frozen hstrong m k hm i) n

/-- The genuine fusion is contained in every scheduled refinement. -/
theorem actualFusionTrees_subset (hstrong : VectorStrong d κ) (i : Fin (d+1)) (n : Nat) :
    (X.actualFusionTrees hstrong i).carrier ⊆ ((X.actualSchedule hstrong n).refinement.trees i).carrier :=
  FrozenStrongFusion.fusion_subset
    (fun k => (X.actualSchedule hstrong k).refinement.trees i)
    (fun m k hm => (congrFun ((X.actualSchedule hstrong k).refinement.levels_eq i) m).trans
      ((X.actualSchedule_level_frozen hstrong m k hm).trans
        (congrFun ((X.actualSchedule hstrong m).refinement.levels_eq i) m).symm))
    (fun m k hm => X.actualSchedule_sourceLevel_frozen hstrong m k hm i)
    (fun k => X.actualSchedule_carrier_subset hstrong k i) n

/-- All levels at or below a processed frontier agree exactly with
the one actual fusion, not merely with a later scheduled state. -/
theorem actualFusionTrees_sourceLevel_prefix (hstrong : VectorStrong d κ)
    (i : Fin (d+1)) (m n : Nat) (hm : m ≤ n) :
    (X.actualFusionTrees hstrong i).sourceLevel m =
      ((X.actualSchedule hstrong n).refinement.trees i).sourceLevel m :=
  (X.actualFusionTrees_sourceLevel hstrong i m).trans
    (X.actualSchedule_sourceLevel_frozen hstrong m n hm i).symm

end StabilizationState
end BoringMilliken
