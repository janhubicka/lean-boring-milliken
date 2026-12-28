import BoringMilliken.AllLevelGraft
import BoringMilliken.ProtectedGraftBoundary

/-! # The root indices of an all-cone graft

The coordinate for each cone is exactly the original node on the protected
level; its chosen root is reached by the original root-tuple path.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem cast_boring_val_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (k : Nat) (x : E₁.BoringRootTuple k) :
    HEq ((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple k) h)) x).1 x.1 := by
  cases h
  rfl

private theorem path_node_heq {E : LevelEvolution} (Q : E.PathFamily)
    (a : Fin (E.width 0)) {k l : Nat} (h : k = l) : HEq (Q.node a k) (Q.node a l) := by
  cases h
  rfl

private theorem parent_heq {E : LevelEvolution} (D : E.ParentEdges) {s t : Nat} (h : s = t)
    (a : Fin (E.width (s + 1))) (b : Fin (E.width (t + 1))) (hab : HEq a b) :
    HEq (D.parent s a) (D.parent t b) := by
  cases h
  cases hab
  rfl

/-- At cone level zero, the enumeration uses the original node itself as
the cone coordinate. -/
theorem allLevelConeEnum_rootIndex (n : Nat) (a : Fin (O.width n)) :
    (O.allLevelConeEnum B n 0 a).1 = a := by
  let x := O.allLevelConeEnum B n 0 a
  have ha := O.allLevelConeValue_ancestor n 0 x
  have hv := O.allLevelConeEnum_value B n 0 a
  change T.Ancestor (O.enum n x.1) (O.allLevelConeValue n 0 x) at ha
  rw [hv] at ha
  apply (O.enum n).injective
  exact T.ancestor_unique (O.enum n x.1) (O.enum n a) (O.enum n a) ha
    (T.ancestor_refl (O.enum n a))

/-- The root-index equivalence of the all-cone model is the identity. -/
theorem allLevelConeModel_rootIndexEquiv (n : Nat) (a : Fin (O.width n)) :
    (O.allLevelConeModel B n).ordered.rootIndexEquiv a = a := by
  exact O.allLevelConeEnum_rootIndex B n a

/-- The parent in the all-cone forest is exactly the original ambient
parent, at the same level index. -/
theorem allLevelConeModel_parent (n s : Nat) (a : Fin (O.width (n + (s + 1)))) :
    ((O.allLevelConeModel B n).ordered.parentEdges (O.allLevelConeModel B n).boringSystem).parent s a =
      (O.parentEdges B).parent (n + s) a := by
  let A := O.allLevelConeModel B n
  let F := O.fullTailSelection B n
  let D := A.ordered.parentEdges A.boringSystem
  let p := D.parent s a
  let v := D.child s a
  have ht := A.ordered_target s p v
  have hf := F.target_index s p ((A.childEquiv s p).symm v)
  have he : ((O.toLevelEvolution B).tail n).target s p ((A.childEquiv s p).symm v) = a := by
    exact hf.symm.trans (ht.symm.trans (D.target_eq s a))
  exact ((O.parentEdges B).parent_target (n + s) p ((A.childEquiv s p).symm v)).symm.trans
    (congrArg ((O.parentEdges B).parent (n + s)) he)

variable (n : Nat) (R : ∀ i, StrongSubtree (O.allLevelCones n i))
  (levels : Nat → Nat) (hr : ∀ i, (R i).levels = levels) (hl : StrictMono levels)

/-- Each all-cone root-tuple entry is the selected root of that same cone. -/
theorem allConeStrongAmbientRootTuple_index (a : Fin (O.width n)) :
    (O.allLevelConeModel B n).ordered.strongAmbientRootTuple (O.allLevelConeModel B n).boringSystem
      R levels hr hl a = (O.allLevelConeModel B n).ordered.strongRootIndex R levels hr a := by
  let A := O.allLevelConeModel B n
  let roots := A.ordered.strongRootToAmbient R levels hr A.boringSystem hl
  let j := roots.symm a
  have hc : A.ordered.strongRootCoord R levels j = a := by
    have h := A.ordered.strongRootToAmbient_coord R levels hr A.boringSystem hl j
    rw [roots.apply_symm_apply a, O.allLevelConeModel_rootIndexEquiv B n a] at h
    exact h.symm
  have h := A.ordered.selectedRoot_index_eq R levels hr j
  rw [hc] at h
  change (A.ordered.selectedSublevel R levels 0).index j = A.ordered.strongRootIndex R levels hr a
  exact h

variable (hR : (O.allLevelConeModel B n).ordered.BoringStrongProduct
    (O.allLevelConeModel B n).boringSystem R levels hr hl)

/-- Reading the cone root tuple in the original forest retains each chosen
cone root, with the original level index. -/
theorem allConeOriginalRootTuple_index (a : Fin (O.width n)) :
    HEq ((O.allConeOriginalRootTuple B n R levels hr hl hR).1 a)
      ((O.allLevelConeModel B n).ordered.strongRootIndex R levels hr a) := by
  let A := O.allLevelConeModel B n
  let E := A.ordered.toLevelEvolution A.boringSystem
  let x := O.allConeStrongRootTuple B n R levels hr hl hR
  have hcast : HEq x.1 (A.ordered.productToRoot A.boringSystem (strongRootProduct R levels hr)) := by
    change HEq (((Equiv.cast (congrArg (fun G : LevelEvolution => G.BoringRootTuple (levels 0)) E.tail_zero))
      ⟨A.ordered.productToRoot A.boringSystem (strongRootProduct R levels hr), _⟩).1) _
    exact cast_boring_val_heq E.tail_zero (levels 0) _
  have hprod := A.ordered.strongRootProduct_toRoot_heq A.boringSystem R levels hr hl
  have htuple : x.1 = A.ordered.strongAmbientRootTuple A.boringSystem R levels hr hl :=
    eq_of_heq (hcast.trans hprod)
  have he := O.allLevelUnlabelRootTuple_node B n (levels 0) x a
  exact he.trans (heq_of_eq ((congrFun htuple a).trans
    (O.allConeStrongAmbientRootTuple_index B n R levels hr hl a)))

/-- At the protected frontier, the ambient graft reaches the corresponding
actual cone-product root. -/
theorem allConePathGraft_cross_endpoint (m : Nat) (hm : m + 1 = n)
    (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
    (b : Fin (O.width n)) (hab : HEq a b) :
    ∃ z : Fin (O.width ((ProtectedInitialLevels.levels n levels m + 1) +
        strongGap (ProtectedInitialLevels.levels n levels) m)),
      (O.strongBoundaryMap B (O.allConePathGraft B n R levels hr hl hR)
        (ProtectedInitialLevels.levels n levels) (O.allConePathGraft_levels B n R levels hr hl hR) m
        (strongGap (ProtectedInitialLevels.levels n levels) m)
        (strongGap_eq (ProtectedInitialLevels.levels n levels) (ProtectedInitialLevels.levels_strictMono n levels hl) m)).endpoint a = some z ∧
      HEq z ((O.allLevelConeModel B n).ordered.strongRootIndex R levels hr b) := by
  obtain ⟨z, hz, he⟩ := O.protectedPathGraft_cross_endpoint B n levels hl
    (O.allConeOriginalRootTuple B n R levels hr hl hR) (O.allConeOriginalBoundaryPaths B n R levels hr hl)
    m hm a b hab
  exact ⟨z, hz, he.trans (O.allConeOriginalRootTuple_index B n R levels hr hl hR b)⟩

/-- On every later selected boundary already present in the graft, its
endpoint is exactly the corresponding chosen cone-product endpoint. -/
theorem allConePathGraft_tail_endpoint (m : Nat) (hm : n ≤ m)
    (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
    (b : Fin ((O.allLevelConeModel B n).ordered.width (levels (m - n) + 1))) (hab : HEq a b)
    (z : Fin ((O.allLevelConeModel B n).ordered.width
      ((levels (m - n) + 1) + strongGap levels (m - n))))
    (hz : ((O.allLevelConeModel B n).ordered.strongBoundaryMap (O.allLevelConeModel B n).boringSystem
      R levels hr (m - n) (strongGap levels (m - n)) (strongGap_eq levels hl (m - n))).endpoint b = some z)
    (ha : O.strongBoundary B (O.allConePathGraft B n R levels hr hl hR)
      (ProtectedInitialLevels.levels n levels) m a) :
    ∃ w : Fin (O.width ((ProtectedInitialLevels.levels n levels m + 1) +
        strongGap (ProtectedInitialLevels.levels n levels) m)),
      (O.strongBoundaryMap B (O.allConePathGraft B n R levels hr hl hR)
        (ProtectedInitialLevels.levels n levels) (O.allConePathGraft_levels B n R levels hr hl hR) m
        (strongGap (ProtectedInitialLevels.levels n levels) m)
        (strongGap_eq (ProtectedInitialLevels.levels n levels) (ProtectedInitialLevels.levels_strictMono n levels hl) m)).endpoint a = some w ∧
      HEq w z := by
  let levs := ProtectedInitialLevels.levels n levels
  let G := O.allConePathGraft B n R levels hr hl hR
  let root := O.allConeOriginalRootTuple B n R levels hr hl hR
  let P := O.allConeOriginalBoundaryPaths B n R levels hr hl
  let gap := strongGap levs m
  let hh := strongGap_eq levs (ProtectedInitialLevels.levels_strictMono n levels hl) m
  let E := O.strongBoundaryMap B G levs (O.allConePathGraft_levels B n R levels hr hl hR) m gap hh
  have hactive := (O.strongBoundaryMap_active B G levs (O.allConePathGraft_levels B n R levels hr hl hR)
    m gap hh a).2 ha
  cases hw : E.endpoint a with
  | none => exact False.elim (hactive hw)
  | some w =>
      refine ⟨w, rfl, ?_⟩
      have hpath := O.selectedForestPaths_boundary_endpoint B levs
        (ProtectedInitialLevels.levels_strictMono n levels hl) (O.protectedGraftRoot B n levels root)
        (O.protectedGraftPaths B n levels root P) m a w hw
      have htail := O.protectedGraftPaths_tail_node B n levels root P m hm a b hab gap
      have hgap : gap = strongGap levels (m - n) := ProtectedInitialLevels.gap_tail n levels m hm
      have hend := path_node_heq (P (m - n)) b hgap
      exact (heq_of_eq hpath.symm).trans (htail.trans (hend.trans
        (O.allConeOriginalBoundaryPaths_endpoint B n R levels hr hl (m - n) b z hz)))

/-- Corresponding selected levels in the ambient graft and cone product. -/
def allConeGraftSelectedCorrespondence (m : Nat) : Prop :=
  ∀ (a : Fin (O.width (ProtectedInitialLevels.levels n levels m)))
    (b : Fin ((O.allLevelConeModel B n).ordered.width (levels (m - n)))), HEq a b →
    (a ∈ O.selectedNodes (O.allConePathGraft B n R levels hr hl hR)
      (ProtectedInitialLevels.levels n levels) m ↔
      b ∈ (O.allLevelConeModel B n).ordered.selectedNodes R levels (m - n))

/-- Correspondence of selected levels forces correspondence of their whole
immediate-child boundaries. -/
theorem allConePathGraft_boundary_iff (m : Nat) (hm : n ≤ m)
    (hcorr : O.allConeGraftSelectedCorrespondence B n R levels hr hl hR m)
    (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
    (b : Fin ((O.allLevelConeModel B n).ordered.width (levels (m - n) + 1))) (hab : HEq a b) :
    O.strongBoundary B (O.allConePathGraft B n R levels hr hl hR)
      (ProtectedInitialLevels.levels n levels) m a ↔
      (O.allLevelConeModel B n).ordered.strongBoundary (O.allLevelConeModel B n).boringSystem
        R levels (m - n) b := by
  let levs := ProtectedInitialLevels.levels n levels
  let G := O.allConePathGraft B n R levels hr hl hR
  let A := O.allLevelConeModel B n
  have hlev : levs m = n + levels (m - n) := by
    have he : n + (m - n) = m := by omega
    have h := ProtectedInitialLevels.levels_tail n levels (m - n)
    rw [he] at h
    exact h
  have hp := parent_heq (O.parentEdges B) hlev a b hab
  have hA := O.allLevelConeModel_parent B n (levels (m - n)) b
  have hparents : HEq ((O.parentEdges B).parent (levs m) a)
      ((A.ordered.parentEdges A.boringSystem).parent (levels (m - n)) b) :=
    hp.trans (heq_of_eq hA.symm)
  rw [O.strongBoundary_iff_parent_selected B G levs m a,
    A.ordered.strongBoundary_iff_parent_selected A.boringSystem R levels (m - n) b]
  exact hcorr _ _ hparents

end OrderedForest
end BoringMilliken
