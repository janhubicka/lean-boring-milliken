import Milliken.GeneralTree.Vector
import Milliken.GeneralTree.Ancestry

/-! # Limits of coherent finite strong-subtree prefixes

A sequence of actual strong trees whose first n+1 frontiers agree with
the next approximation has a strong-tree diagonal limit. The trees need
not refine each other outside those frontiers. This construction is
independent of any Ramsey or density assumptions.
-/

namespace BoringMilliken
open Milliken Milliken.GeneralTree

/-- Two strong trees agree through the specified selected source level. -/
def StrongPrefixAgrees {U : AmbientTree} (S R : StrongSubtree U) (n : ℕ) : Prop :=
  ∀ q ≤ n, S.levels q = R.levels q ∧ S.sourceLevel q = R.sourceLevel q

variable {U : AmbientTree} (S : ℕ → StrongSubtree U)

/-- Adjacent agreement propagates to all later approximations. -/
theorem strongPrefix_stable (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n)
    (q n : ℕ) (hqn : q ≤ n) :
    (S q).levels q = (S n).levels q ∧ (S q).sourceLevel q = (S n).sourceLevel q := by
  induction n, hqn using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n hqn ih => exact ⟨ih.1.trans (h n q hqn).1,ih.2.trans (h n q hqn).2⟩

/-- The diagonal selected levels and ambient frontiers. -/
def diagonalLevels (q : ℕ) : ℕ := (S q).levels q

def diagonalFrontier (q : ℕ) : Set U := (S q).sourceLevel q

theorem diagonalLevels_strict (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n) :
    StrictMono (diagonalLevels S) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (S n).levels n < (S (n+1)).levels (n+1)
  rw [(h n n le_rfl).1]
  exact (S (n+1)).levels_strictMono (Nat.lt_succ_self n)

theorem diagonalFrontier_level (q : ℕ) {z : U} (hz : z ∈ diagonalFrontier S q) :
    U.level z = diagonalLevels S q := hz.2

theorem diagonalFrontier_above (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n)
    (q : ℕ) {z : U} (hz : z ∈ diagonalFrontier S q) : (S 0).root ≤ z := by
  obtain ⟨v,hv,hvz⟩ := (S q).exists_sourceLevel_ancestor (Nat.zero_le q) hz
  rw [← (strongPrefix_stable S h 0 q (Nat.zero_le q)).2,
    StrongSubtree.sourceLevel_zero_eq_singleton] at hv
  have he : v = (S 0).root := hv
  exact he ▸ hvz

theorem diagonalFrontier_predecessor (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n)
    (q : ℕ) {z : U} (hz : z ∈ diagonalFrontier S (q+1)) :
    ∃ v ∈ diagonalFrontier S q, v ≤ z := by
  obtain ⟨v,hv,hvl,hvz⟩ := (S (q+1)).predecessor_exists q z hz.1 hz.2
  have hh : v ∈ (S (q+1)).sourceLevel q := ⟨hv,hvl⟩
  rw [← (h q q le_rfl).2] at hh
  exact ⟨v,hh,hvz⟩

theorem diagonalFrontier_successor (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n)
    (q : ℕ) {z : U} (hz : z ∈ diagonalFrontier S q) (y : U) (hzy : z ⋖ y) :
    ∃! w : U, w ∈ diagonalFrontier S (q+1) ∧ y ≤ w := by
  have hz' : z ∈ (S (q+1)).sourceLevel q := (h q q le_rfl).2 ▸ hz
  obtain ⟨w,hw,huniq⟩ := (S (q+1)).successor_unique q z hz'.1 hz'.2 y hzy
  exact ⟨w,⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩,
    fun v hv => huniq v ⟨hv.1.1,hv.1.2,hv.2⟩⟩

/-- Realize the diagonal of coherent finite frontiers as an infinite strong tree. -/
def diagonalStrongTree (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n) :
    StrongSubtree U where
  levels := diagonalLevels S
  levels_strictMono := diagonalLevels_strict S h
  carrier := ⋃ q : ℕ, diagonalFrontier S q
  root := (S 0).root
  root_mem := Set.mem_iUnion.mpr ⟨0,(S 0).root_mem,(S 0).root_level⟩
  root_level := (S 0).root_level
  root_below z hz := by
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hz
    exact diagonalFrontier_above S h q hq
  carrier_levels z hz := by
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hz
    exact ⟨q,diagonalFrontier_level S q hq⟩
  predecessor_exists q z hz hl := by
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hz
    have he : r = q+1 := (diagonalLevels_strict S h).injective
      ((diagonalFrontier_level S r hr).symm.trans hl)
    subst r
    obtain ⟨v,hv,hvz⟩ := diagonalFrontier_predecessor S h q hr
    exact ⟨v,Set.mem_iUnion.mpr ⟨q,hv⟩,diagonalFrontier_level S q hv,hvz⟩
  successor_unique q z hz hl y hzy := by
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hz
    have he : r = q := (diagonalLevels_strict S h).injective
      ((diagonalFrontier_level S r hr).symm.trans hl)
    subst r
    obtain ⟨w,hw,huniq⟩ := diagonalFrontier_successor S h q hr y hzy
    refine ⟨w,⟨Set.mem_iUnion.mpr ⟨q+1,hw.1⟩,
      diagonalFrontier_level S (q+1) hw.1,hw.2⟩,?_⟩
    intro v hv
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hv.1
    have he : m = q+1 := (diagonalLevels_strict S h).injective
      ((diagonalFrontier_level S m hm).symm.trans hv.2.1)
    subst m
    exact huniq v ⟨hm,hv.2.2⟩

theorem diagonalStrongTree_sourceLevel
    (h : ∀ n, StrongPrefixAgrees (S n) (S (n+1)) n) (q : ℕ) :
    (diagonalStrongTree S h).sourceLevel q = (S q).sourceLevel q := by
  ext z
  constructor
  · rintro ⟨hz,hl⟩
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hz
    have he : m = q := (diagonalLevels_strict S h).injective
      ((diagonalFrontier_level S m hm).symm.trans hl)
    exact he ▸ hm
  · intro hz
    exact ⟨Set.mem_iUnion.mpr ⟨q,hz⟩,diagonalFrontier_level S q hz⟩

/-- Synchronized vector version of finite-prefix agreement. -/
def VectorPrefixAgrees {d : ℕ} {T : Fin d → AmbientTree}
    (S R : StrongVectorSubtree T) (n : ℕ) : Prop :=
  ∀ q ≤ n, S.levels q = R.levels q ∧ ∀ i,
    (S.coordinate i).sourceLevel q = (R.coordinate i).sourceLevel q

theorem VectorPrefixAgrees.coordinate {d : ℕ} {T : Fin d → AmbientTree}
    {S R : StrongVectorSubtree T} {n : ℕ} (h : VectorPrefixAgrees S R n) (i : Fin d) :
    StrongPrefixAgrees (S.coordinate i) (R.coordinate i) n := by
  intro q hq
  exact ⟨(S.coordinate_level i q).trans ((h q hq).1.trans (R.coordinate_level i q).symm),
    (h q hq).2 i⟩

/-- The diagonal of coherent synchronized strong forests. -/
def diagonalStrongForest {d : ℕ} {T : Fin d → AmbientTree}
    (S : ℕ → StrongVectorSubtree T)
    (h : ∀ n, VectorPrefixAgrees (S n) (S (n+1)) n) : StrongVectorSubtree T where
  levels q := (S q).levels q
  levels_strictMono := by
    apply strictMono_nat_of_lt_succ
    intro q
    change (S q).levels q < (S (q+1)).levels (q+1)
    rw [(h q q le_rfl).1]
    exact (S (q+1)).levels_strictMono (Nat.lt_succ_self q)
  coordinate i := diagonalStrongTree (fun n => (S n).coordinate i)
    (fun n => (h n).coordinate i)
  synchronized i := funext (fun q => (S q).coordinate_level i q)
  dimension_pos := (S 0).dimension_pos

theorem diagonalStrongForest_sourceLevel {d : ℕ} {T : Fin d → AmbientTree}
    (S : ℕ → StrongVectorSubtree T) (h : ∀ n, VectorPrefixAgrees (S n) (S (n+1)) n)
    (q : ℕ) (i : Fin d) :
    ((diagonalStrongForest S h).coordinate i).sourceLevel q = ((S q).coordinate i).sourceLevel q :=
  diagonalStrongTree_sourceLevel (fun n => (S n).coordinate i) (fun n => (h n).coordinate i) q

end BoringMilliken
