import Milliken.GeneralTree.ThinningStrong

/-! # Strong trees from chosen level-to-level continuations

Choose a root on the first selected level and, above each ambient child of
each node, choose a descendant on the next selected level. The recursively
generated carrier is an actual Milliken strong subtree. This construction
is independent of any boringness or colouring assumptions.
-/

namespace BoringMilliken
open Milliken
open Milliken.GeneralTree

/-- Choices of one actual continuation in every immediate-child cone. -/
structure SelectedStrongTree (U : AmbientTree) where
  levels : Nat → Nat
  levels_strict : StrictMono levels
  root : U
  root_level : U.level root = levels 0
  next : ∀ (n : Nat) (x : U), U.level x = levels n →
    ∀ (y : U), x ⋖ y → U
  next_level : ∀ (n : Nat) (x : U) (hx : U.level x = levels n)
    (y : U) (hxy : x ⋖ y), U.level (next n x hx y hxy) = levels (n + 1)
  next_above : ∀ (n : Nat) (x : U) (hx : U.level x = levels n)
    (y : U) (hxy : x ⋖ y), y ≤ next n x hx y hxy

namespace SelectedStrongTree

variable {U : AmbientTree} (C : SelectedStrongTree U)

/-- The selected frontiers carry their level invariant in the recursion. -/
noncomputable def frontierData (C : SelectedStrongTree U) :
    (n : Nat) → {A : Set U // ∀ x ∈ A, U.level x = C.levels n}
  | 0 => ⟨{C.root}, by intro x hx; have : x = C.root := hx; subst x; exact C.root_level⟩
  | n + 1 =>
      let prev := C.frontierData n
      ⟨{z | ∃ (x : U) (hx : x ∈ prev.1) (y : U) (hxy : x ⋖ y),
          z = C.next n x (prev.2 x hx) y hxy}, by
        intro z hz
        obtain ⟨x, hx, y, hxy, rfl⟩ := hz
        exact C.next_level n x (prev.2 x hx) y hxy⟩

noncomputable def frontier (n : Nat) : Set U := (C.frontierData n).1

theorem frontier_level (n : Nat) {x : U} (hx : x ∈ C.frontier n) :
    U.level x = C.levels n := (C.frontierData n).2 x hx

theorem frontier_zero : C.frontier 0 = {C.root} := rfl

theorem frontier_succ_iff (n : Nat) (z : U) : z ∈ C.frontier (n + 1) ↔
    ∃ (x : U) (hx : x ∈ C.frontier n) (y : U) (hxy : x ⋖ y),
      z = C.next n x (C.frontier_level n hx) y hxy := by
  rfl

noncomputable def carrier : Set U := ⋃ n : Nat, C.frontier n

theorem root_mem : C.root ∈ C.carrier := by
  exact Set.mem_iUnion.mpr ⟨0, by rw [C.frontier_zero]; rfl⟩

theorem frontier_root_below (n : Nat) {z : U} (hz : z ∈ C.frontier n) : C.root ≤ z := by
  induction n generalizing z with
  | zero =>
      rw [C.frontier_zero] at hz
      have hz' : z = C.root := hz
      subst z
      exact le_rfl
  | succ n ih =>
      obtain ⟨x, hx, y, hxy, rfl⟩ := (C.frontier_succ_iff n z).1 hz
      exact (ih hx).trans (hxy.le.trans (C.next_above n x (C.frontier_level n hx) y hxy))

theorem carrier_at_level (n : Nat) {z : U} (hz : z ∈ C.carrier)
    (hlevel : U.level z = C.levels n) : z ∈ C.frontier n := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  have he : C.levels k = C.levels n := (C.frontier_level k hk).symm.trans hlevel
  have hkn : k = n := C.levels_strict.injective he
  subst k
  exact hk

theorem frontier_predecessor (n : Nat) {z : U} (hz : z ∈ C.frontier (n + 1)) :
    ∃ x : U, x ∈ C.frontier n ∧ x ≤ z := by
  obtain ⟨x, hx, y, hxy, rfl⟩ := (C.frontier_succ_iff n z).1 hz
  exact ⟨x, hx, hxy.le.trans (C.next_above n x (C.frontier_level n hx) y hxy)⟩

/-- The next frontier has exactly the selected continuation in each child
cone. Different child cones cannot merge in an ambient rooted tree. -/
theorem frontier_successor_unique (n : Nat) {x : U} (hx : x ∈ C.frontier n)
    (y : U) (hxy : x ⋖ y) :
    ∃! z : U, z ∈ C.frontier (n + 1) ∧ y ≤ z := by
  let z := C.next n x (C.frontier_level n hx) y hxy
  have hz : z ∈ C.frontier (n + 1) :=
    (C.frontier_succ_iff n z).2 ⟨x, hx, y, hxy, rfl⟩
  refine ⟨z, ⟨hz, C.next_above n x (C.frontier_level n hx) y hxy⟩, ?_⟩
  intro w hwitness
  obtain ⟨p, hp, u, hpu, hrep⟩ := (C.frontier_succ_iff n w).1 hwitness.1
  have hpw : p ≤ w := by
    rw [hrep]
    exact hpu.le.trans (C.next_above n p (C.frontier_level n hp) u hpu)
  have hxw : x ≤ w := hxy.le.trans hwitness.2
  have hp_eq : p = x := U.eq_of_common_descendant_of_level_eq hpw hxw
    ((C.frontier_level n hp).trans (C.frontier_level n hx).symm)
  subst p
  have huw : u ≤ w := by
    rw [hrep]
    exact C.next_above n x (C.frontier_level n hp) u hpu
  have hyu : y = u := StrongSubtree.immediateChildren_eq_of_common_descendant U hxy hpu hwitness.2 huw
  subst u
  exact hrep

/-- The chosen root and continuations form a genuine ambient strong tree. -/
noncomputable def toStrongSubtree : StrongSubtree U where
  carrier := C.carrier
  levels := C.levels
  levels_strictMono := C.levels_strict
  root := C.root
  root_mem := C.root_mem
  root_level := C.root_level
  root_below := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact C.frontier_root_below n hn
  carrier_levels := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, C.frontier_level n hn⟩
  predecessor_exists := by
    intro n z hz hlevel
    have hfront := C.carrier_at_level (n + 1) hz hlevel
    obtain ⟨x, hx, hxz⟩ := C.frontier_predecessor n hfront
    exact ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, C.frontier_level n hx, hxz⟩
  successor_unique := by
    intro n x hx hlevel y hxy
    have hxfront := C.carrier_at_level n hx hlevel
    obtain ⟨z, hz, hunique⟩ := C.frontier_successor_unique n hxfront y hxy
    refine ⟨z, ⟨Set.mem_iUnion.mpr ⟨n + 1, hz.1⟩, C.frontier_level (n + 1) hz.1, hz.2⟩, ?_⟩
    intro w hw
    exact hunique w ⟨C.carrier_at_level (n + 1) hw.1 hw.2.1, hw.2.2⟩

/-- Its source levels are exactly the recursively generated frontiers. -/
theorem toStrongSubtree_sourceLevel (n : Nat) :
    C.toStrongSubtree.sourceLevel n = C.frontier n := by
  ext z
  constructor
  · intro hz
    exact C.carrier_at_level n hz.1 hz.2
  · intro hz
    exact ⟨Set.mem_iUnion.mpr ⟨n, hz⟩, C.frontier_level n hz⟩

end SelectedStrongTree
end BoringMilliken
