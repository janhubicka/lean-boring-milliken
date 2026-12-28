import BoringMilliken.BranchConditionedDense

/-! # The branch colouring commutes with boring maps -/
namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- Completing a conditioned boring map and then applying it to an
adjoined tuple gives precisely the adjoined image of the free tuple. -/
theorem adjoinBranch_image (m h : Nat) (x : C.freeEvolution.BoringRootTuple m)
    (P : (C.freeEvolution.tail m).PathFamily) (hP : P.Boring (fun _ => True) h)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r) :
    RootTuple.image E (C.adjoinBranch m x)
        ((E.tail m).completedPaths (C.jointMaps m P (fun _ => True)))
        (C.jointMaps_completion_boring m P (fun _ => True) h hP) =
      C.adjoinBranch (m + h) (RootTuple.image C.freeEvolution x P hP) := by
  let Q := (E.tail m).completedPaths (C.jointMaps m P (fun _ => True))
  apply Subtype.ext
  funext r
  rcases hcover r with hbranch | ⟨a, hfree⟩
  · subst r
    change Q.node ((C.adjoinBranch m x).1 (C.node 0)) h =
      (C.adjoinBranch (m + h) (RootTuple.image C.freeEvolution x P hP)).1 (C.node 0)
    exact (congrArg (fun z => Q.node z h) (C.adjoinBranch_branch m x)).trans
      ((C.jointMaps_completion_branch m P (fun _ => True) h h (le_refl h)).trans
      (C.adjoinBranch_branch (m + h) (RootTuple.image C.freeEvolution x P hP)).symm)
  · subst r
    change Q.node ((C.adjoinBranch m x).1 ((C.freeIndex 0).index a)) h =
      (C.adjoinBranch (m + h) (RootTuple.image C.freeEvolution x P hP)).1 ((C.freeIndex 0).index a)
    exact (congrArg (fun z => Q.node z h) (C.adjoinBranch_free m x a)).trans
      ((C.jointMaps_completion_free m P (fun _ => True) (x.1 a) trivial h h (le_refl h)).trans
      (C.adjoinBranch_free (m + h) (RootTuple.image C.freeEvolution x P hP) a).symm)

/-- The conditioned colour of a free image is the ambient colour of the
same image under its completed joint map. -/
theorem branchColour_image {κ : Type u}
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (m h : Nat) (x : C.freeEvolution.BoringRootTuple m)
    (P : (C.freeEvolution.tail m).PathFamily) (hP : P.Boring (fun _ => True) h)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r) :
    C.branchColour colour (m + h) (RootTuple.image C.freeEvolution x P hP) =
      colour (m + h) (RootTuple.image E (C.adjoinBranch m x)
        ((E.tail m).completedPaths (C.jointMaps m P (fun _ => True)))
        (C.jointMaps_completion_boring m P (fun _ => True) h hP)) := by
  exact congrArg (colour (m + h)) (C.adjoinBranch_image m h x P hP hcover).symm

end BranchConditioning
end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- Adjoining a fixed branch preserves and reflects coordinatewise extension
of boring root tuples. -/
theorem adjoinBranch_extends_iff (D : E.ParentEdges) (m t : Nat)
    (x : C.freeEvolution.BoringRootTuple m)
    (y : C.freeEvolution.BoringRootTuple (m + t))
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r) :
    RootTuple.Extends E D (C.adjoinBranch m x).1 (C.adjoinBranch (m + t) y).1 ↔
      RootTuple.Extends C.freeEvolution C.freeParentEdges x.1 y.1 := by
  let P := Classical.choose y.2
  have hy : ∀ a, P.node a (m + t) = y.1 a := (Classical.choose_spec y.2).1
  let Q := C.rootJointPaths P
  have hQend : ∀ r, Q.node r (m + t) = (C.adjoinBranch (m + t) y).1 r := by
    intro r
    rcases hcover r with hbranch | ⟨a, hfree⟩
    · subst r
      exact (C.rootJointPaths_branch P (m + t) (m + t) (le_refl _)).trans
        (C.adjoinBranch_branch (m + t) y).symm
    · subst r
      exact (C.rootJointPaths_free P a (m + t) (m + t) (le_refl _)).trans
        ((congrArg (C.freeIndex (m + t)).index (hy a)).trans
          (C.adjoinBranch_free (m + t) y a).symm)
  constructor
  · intro hxy a
    have ha := hxy ((C.freeIndex 0).index a)
    have he : Q.node ((C.freeIndex 0).index a) m =
        (C.adjoinBranch m x).1 ((C.freeIndex 0).index a) := by
      exact (D.root_segment Q ((C.freeIndex 0).index a) m t).symm.trans
        ((congrArg ((D.tail m).root t) (hQend _)).trans ha)
    have hp : P.node a m = x.1 a := by
      apply (C.freeIndex m).injective
      exact (C.rootJointPaths_free P a (m + t) m (by omega)).symm.trans
        (he.trans (C.adjoinBranch_free m x a))
    exact (congrArg ((C.freeParentEdges.tail m).root t) (hy a).symm).trans
      ((C.freeParentEdges.root_segment P a m t).trans hp)
  · intro hxy
    have hp : ∀ a, P.node a m = x.1 a := by
      intro a
      have he := (congrArg ((C.freeParentEdges.tail m).root t) (hy a).symm).trans
        (C.freeParentEdges.root_segment P a m t)
      exact he.symm.trans (hxy a)
    have hQprefix : ∀ r, Q.node r m = (C.adjoinBranch m x).1 r := by
      intro r
      rcases hcover r with hbranch | ⟨a, hfree⟩
      · subst r
        exact (C.rootJointPaths_branch P (m + t) m (by omega)).trans
          (C.adjoinBranch_branch m x).symm
      · subst r
        exact (C.rootJointPaths_free P a (m + t) m (by omega)).trans
          ((congrArg (C.freeIndex m).index (hp a)).trans (C.adjoinBranch_free m x a).symm)
    intro r
    exact (congrArg ((D.tail m).root t) (hQend r).symm).trans
      ((D.root_segment Q r m t).trans (hQprefix r))

end BranchConditioning
end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- Every boring ambient tuple using the fixed branch comes from a boring
free tuple. -/
theorem exists_free_of_ambient (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (n : Nat) (y : E.BoringRootTuple n)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r)
    (hbranch : y.1 (C.node 0) = C.node n) :
    ∃ x : C.freeEvolution.BoringRootTuple n, C.adjoinBranch n x = y := by
  obtain ⟨Q, hQ, hbor⟩ := y.2
  have hends : Q.node (C.node 0) n = C.node n := (hQ (C.node 0)).trans hbranch
  have hfixed := C.branch_edges_of_endpoint D hinj Q n hends
  let P := C.reflectedPaths Q
  have hP : P.Boring (fun _ => True) n := C.reflectedPaths_boring Q n hbor hfixed
  let x : C.freeEvolution.BoringRootTuple n := ⟨fun a => P.node a n, P, (fun _ => rfl), hP⟩
  have hfree : ∀ a, y.1 ((C.freeIndex 0).index a) = (C.freeIndex n).index (x.1 a) := by
    intro a
    exact (hQ _).symm.trans (C.reflectedPaths_node Q a n).symm
  exact ⟨x, (C.adjoinBranch_unique n x y hcover hbranch hfree).symm⟩

/-- Boring free tuples are exactly boring ambient tuples on the fixed
branch slice, with no independent-choice assumption. -/
noncomputable def branchSliceEquiv (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (n : Nat)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r) :
    C.freeEvolution.BoringRootTuple n ≃ {y : E.BoringRootTuple n // y.1 (C.node 0) = C.node n} := by
  let f : C.freeEvolution.BoringRootTuple n →
      {y : E.BoringRootTuple n // y.1 (C.node 0) = C.node n} :=
    fun x => ⟨C.adjoinBranch n x, C.adjoinBranch_branch n x⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact C.adjoinBranch_injective n (congrArg Subtype.val he)
  · intro y
    obtain ⟨x, hx⟩ := C.exists_free_of_ambient D hinj n y.1 hcover y.2
    exact ⟨x, Subtype.ext hx⟩

/-- A conditioned homogeneous map becomes an ambient homogeneous map on
the fixed branch slice, with a full boring ambient completion. -/
theorem branchSlice_homogeneous_transfer {κ : Type u}
    (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (m t h : Nat) (base : C.freeEvolution.BoringRootTuple m)
    (P : (C.freeEvolution.tail (m + t)).PathFamily) (hP : P.Boring (fun _ => True) h)
    (c : κ)
    (hh : RootTuple.Homogeneous C.freeEvolution C.freeParentEdges m t h base P hP
      (C.branchColour colour ((m + t) + h)) c)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r) :
    ∀ y : E.BoringRootTuple (m + t),
      RootTuple.Extends E D (C.adjoinBranch m base).1 y.1 →
      y.1 (C.node 0) = C.node (m + t) →
      colour ((m + t) + h)
        (RootTuple.image E y ((E.tail (m + t)).completedPaths (C.jointMaps (m + t) P (fun _ => True)))
          (C.jointMaps_completion_boring (m + t) P (fun _ => True) h hP)) = c := by
  intro y hxy hbranch
  obtain ⟨z, hz⟩ := C.exists_free_of_ambient D hinj (m + t) y hcover hbranch
  have hext : RootTuple.Extends C.freeEvolution C.freeParentEdges base.1 z.1 :=
    (C.adjoinBranch_extends_iff D m t base z hcover).1 (by simpa only [hz] using hxy)
  have hc := hh z hext
  have hcolour := C.branchColour_image colour (m + t) h z P hP hcover
  rw [← hz]
  exact hcolour.symm.trans hc

end BranchConditioning
end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
  (branch : (O.toLevelEvolution B).PathFamily)
  (hbor : ∀ k, ((O.toLevelEvolution B).safety k).boring
    (Prescription.empty.insert (branch.node a k) (branch.child a k)))

include hfirst in
/-- A conditioned homogeneous map has a full ambient boring completion which
keeps the fixed branch, uses defaults to its left, and is homogeneous on the
ambient boring tuples in the branch slice above the adjoined base. -/
theorem branchProduct_homogeneous_completion {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (m t h : Nat)
    (base : (((O.parentEdges B).branchConditioning branch a hbor).freeEvolution).BoringRootTuple m)
    (P : ((((O.parentEdges B).branchConditioning branch a hbor).freeEvolution).tail (m + t)).PathFamily)
    (hP : P.Boring (fun _ => True) h) (c : κ)
    (hh : RootTuple.Homogeneous (((O.parentEdges B).branchConditioning branch a hbor).freeEvolution)
      (((O.parentEdges B).branchConditioning branch a hbor).freeParentEdges) m t h base P hP
      ((((O.parentEdges B).branchConditioning branch a hbor).branchColour
        (O.productColourToRoots B colour)) ((m + t) + h)) c) :
    let C := (O.parentEdges B).branchConditioning branch a hbor
    let E := O.toLevelEvolution B
    ∃ (Q : (E.tail (m + t)).PathFamily) (hQ : Q.Boring (fun _ => True) h),
      (∀ k ≤ h, Q.node (C.node (m + t)) k = C.node ((m + t) + k)) ∧
      (∀ b, b < C.node (m + t) → ∀ k ≤ h,
        Q.node b k = (E.tail (m + t)).defaultPath b k) ∧
      (∀ y : E.BoringRootTuple (m + t),
        RootTuple.Extends E (O.parentEdges B) (C.adjoinBranch m base).1 y.1 →
        y.1 (C.node 0) = C.node (m + t) →
        O.productColourToRoots B colour ((m + t) + h) (RootTuple.image E y Q hQ) = c) := by
  let C := (O.parentEdges B).branchConditioning branch a hbor
  let E := O.toLevelEvolution B
  let Q := (E.tail (m + t)).completedPaths (C.jointMaps (m + t) P (fun _ => True))
  have hQ : Q.Boring (fun _ => True) h := C.jointMaps_completion_boring (m + t) P (fun _ => True) h hP
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · intro k hk
    exact C.jointMaps_completion_branch (m + t) P (fun _ => True) h k hk
  · intro b hb k hk
    exact C.jointMaps_completion_left (m + t) P (fun _ => True) b hb h k hk
  · exact C.branchSlice_homogeneous_transfer (O.parentEdges B)
      (fun k i => O.target_child_injective B k i) (O.productColourToRoots B colour)
      m t h base P hP c hh (O.branchConditioned_root_cover B a hfirst branch hbor)

include hfirst in
/-- Under the lower-dimensional dense product hypothesis, every fixed boring
branch has a base and a color with such an ambient homogeneous completion
at every later source level. -/
theorem branchProduct_dense_ambient_slices {κ : Type u}
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    let C := (O.parentEdges B).branchConditioning branch a hbor
    let E := O.toLevelEvolution B
    ∃ (m : Nat) (base : C.freeEvolution.BoringRootTuple m) (c : κ),
      ∀ t, 0 < t → ∃ (h : Nat) (Q : (E.tail (m + t)).PathFamily)
        (hQ : Q.Boring (fun _ => True) h),
        (∀ k ≤ h, Q.node (C.node (m + t)) k = C.node ((m + t) + k)) ∧
        (∀ b, b < C.node (m + t) → ∀ k ≤ h,
          Q.node b k = (E.tail (m + t)).defaultPath b k) ∧
        (∀ y : E.BoringRootTuple (m + t),
          RootTuple.Extends E (O.parentEdges B) (C.adjoinBranch m base).1 y.1 →
          y.1 (C.node 0) = C.node (m + t) →
          O.productColourToRoots B colour ((m + t) + h) (RootTuple.image E y Q hQ) = c) := by
  obtain ⟨m, base, c, hdense⟩ :=
    O.branchProductColour_dense_of_productDense B a hfirst branch hbor hd colour
  refine ⟨m, base, c, ?_⟩
  intro t ht
  obtain ⟨h, P, hP, hh⟩ := hdense t ht
  obtain ⟨Q, hQ, hb, hl, hh'⟩ :=
    O.branchProduct_homogeneous_completion B a hfirst branch hbor colour m t h base P hP c hh
  exact ⟨h, Q, hQ, hb, hl, hh'⟩

end OrderedForest
end BoringMilliken
