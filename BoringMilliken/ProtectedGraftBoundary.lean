import BoringMilliken.ProtectedPathGraft

/-! # The protected graft's frontier

Before the grafting level all ambient nodes are retained, so the final
protected boundary contains every node of the original frontier.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (tail : Nat → Nat) (htail : StrictMono tail)
  (root : ((O.toLevelEvolution B).tail n).BoringRootTuple (tail 0))
  (P : ∀ j, ((O.toLevelEvolution B).tail (n + (tail j + 1))).PathFamily)

private theorem target_cast (k : Nat) {a b : Fin (O.width k)} (h : a = b)
    (v : O.Child k b) :
    (O.toLevelEvolution B).target k a (h.symm ▸ v) =
      (O.toLevelEvolution B).target k b v := by
  cases h
  rfl

private theorem path_node_heq {E : LevelEvolution} (Q : E.PathFamily)
    (a : Fin (E.width 0)) {k l : Nat} (h : k = l) : HEq (Q.node a k) (Q.node a l) := by
  cases h
  rfl

/-- A node belongs to a strong-product boundary exactly when its original
parent belongs to the preceding selected level. -/
theorem strongBoundary_iff_parent_selected
    (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat) (m : Nat)
    (a : Fin (O.width (levels m + 1))) :
    O.strongBoundary B S levels m a ↔
      (O.parentEdges B).parent (levels m) a ∈ O.selectedNodes S levels m := by
  let D := O.parentEdges B
  constructor
  · rintro ⟨i, v, hv⟩
    have he : D.parent (levels m) a = (O.selectedSublevel S levels m).index i :=
      (congrArg (D.parent (levels m)) hv.symm).trans
        (D.parent_target (levels m) ((O.selectedSublevel S levels m).index i) v)
    rw [he]
    exact (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels m) _).1 ⟨i, rfl⟩
  · intro hp
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels m)
      (D.parent (levels m) a)).2 hp
    change (O.selectedSublevel S levels m).index i = D.parent (levels m) a at hi
    let v : O.Child (levels m) ((O.selectedSublevel S levels m).index i) := hi.symm ▸ D.child (levels m) a
    refine ⟨i, v, ?_⟩
    change (O.toLevelEvolution B).target (levels m) ((O.selectedSublevel S levels m).index i)
      (hi.symm ▸ D.child (levels m) a) = a
    exact (O.target_cast B (levels m) hi (D.child (levels m) a)).trans (D.target_eq (levels m) a)

/-- Every ambient node on a level below the grafting level is selected. -/
theorem protectedPathGraft_selected_full (m : Nat) (hm : m < n)
    (a : Fin (O.width (ProtectedInitialLevels.levels n tail m))) :
    a ∈ O.selectedNodes (O.protectedPathGraft B n tail htail root P)
      (ProtectedInitialLevels.levels n tail) m := by
  let G := O.protectedPathGraft B n tail htail root P
  let levs := ProtectedInitialLevels.levels n tail
  let x := O.enum (levs m) a
  apply (O.selectedNodes_mem G levs m a).2
  have hlevels : ∀ k ≤ m, (G x.1).levels k = k := by
    intro k hk
    rw [O.protectedPathGraft_levels B n tail htail root P x.1]
    exact ProtectedInitialLevels.levels_before n tail (by omega)
  have hfull := ProtectedInitialLevels.sourceLevel_eq_full (G x.1) m hlevels m (le_refl m)
  have hxlevel : (T x.1).level x.2.1 = m := by
    exact x.2.2.trans (ProtectedInitialLevels.levels_before n tail hm)
  have hx : x.2.1 ∈ (G x.1).sourceLevel m := by
    rw [hfull]
    exact hxlevel
  exact hx.1

/-- The boundary above any protected level contains every ambient child. -/
theorem protectedPathGraft_fullBoundary (m : Nat) (hm : m < n)
    (a : Fin (O.width (ProtectedInitialLevels.levels n tail m + 1))) :
    O.strongBoundary B (O.protectedPathGraft B n tail htail root P)
      (ProtectedInitialLevels.levels n tail) m a := by
  let G := O.protectedPathGraft B n tail htail root P
  let levs := ProtectedInitialLevels.levels n tail
  let D := O.parentEdges B
  let p := D.parent (levs m) a
  have hp := O.protectedPathGraft_selected_full B n tail htail root P m hm p
  obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes G levs m) p).2 hp
  change (O.selectedSublevel G levs m).index i = p at hi
  let v : O.Child (levs m) ((O.selectedSublevel G levs m).index i) := hi.symm ▸ D.child (levs m) a
  refine ⟨i, v, ?_⟩
  change (O.toLevelEvolution B).target (levs m) ((O.selectedSublevel G levs m).index i)
    (hi.symm ▸ D.child (levs m) a) = a
  exact (O.target_cast B (levs m) hi (D.child (levs m) a)).trans (D.target_eq (levs m) a)

/-- The graft's crossing boundary map reaches exactly the prescribed root
tuple of the cone product. -/
theorem protectedPathGraft_cross_endpoint (m : Nat) (hm : m + 1 = n)
    (a : Fin (O.width (ProtectedInitialLevels.levels n tail m + 1)))
    (b : Fin (O.width n)) (hab : HEq a b) :
    ∃ z : Fin (O.width ((ProtectedInitialLevels.levels n tail m + 1) +
        strongGap (ProtectedInitialLevels.levels n tail) m)),
      (O.strongBoundaryMap B (O.protectedPathGraft B n tail htail root P)
        (ProtectedInitialLevels.levels n tail) (O.protectedPathGraft_levels B n tail htail root P) m
        (strongGap (ProtectedInitialLevels.levels n tail) m)
        (strongGap_eq (ProtectedInitialLevels.levels n tail) (ProtectedInitialLevels.levels_strictMono n tail htail) m)).endpoint a = some z ∧
      HEq z (root.1 b) := by
  let levs := ProtectedInitialLevels.levels n tail
  let G := O.protectedPathGraft B n tail htail root P
  let hg := strongGap levs m
  let hh := strongGap_eq levs (ProtectedInitialLevels.levels_strictMono n tail htail) m
  let E := O.strongBoundaryMap B G levs (O.protectedPathGraft_levels B n tail htail root P) m hg hh
  have ha := O.protectedPathGraft_fullBoundary B n tail htail root P m (by omega) a
  have hactive := (O.strongBoundaryMap_active B G levs (O.protectedPathGraft_levels B n tail htail root P)
    m hg hh a).2 ha
  cases hz : E.endpoint a with
  | none => exact False.elim (hactive hz)
  | some z =>
      refine ⟨z, rfl, ?_⟩
      have hpath := O.selectedForestPaths_boundary_endpoint B levs
        (ProtectedInitialLevels.levels_strictMono n tail htail) (O.protectedGraftRoot B n tail root)
        (O.protectedGraftPaths B n tail root P) m a z hz
      have hcross := O.protectedGraftPaths_cross_node B n tail root P m hm a b hab hg
      have hgap : hg = tail 0 := ProtectedInitialLevels.gap_cross n tail m hm
      have hend := path_node_heq (O.protectedRootPaths B n tail root) b hgap
      exact (heq_of_eq hpath.symm).trans (hcross.trans
        (hend.trans (heq_of_eq (O.protectedRootPaths_endpoint B n tail root b))))

end OrderedForest
end BoringMilliken
