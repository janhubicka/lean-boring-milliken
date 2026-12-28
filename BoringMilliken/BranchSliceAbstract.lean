import BoringMilliken.BranchSliceGame
import BoringMilliken.RootDenseTransport

/-! # The branch diagonalization for arbitrary ordered evolutions

The branch argument only needs parent decoding, injective child targets, and
the dense statement for each conditioned free evolution. Isolating these
hypotheses makes the diagonalization reusable for selected strong products.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- The conditioned right roots together with the first root cover the
original root level. -/
theorem branchConditioning_root_cover_first (D : E.ParentEdges)
    (a : Fin (E.width 0)) (hfirst : ∀ b, b ≠ a → a < b)
    (branch : E.PathFamily)
    (hedges : ∀ k, (E.safety k).boring
      (Prescription.empty.insert (branch.node a k) (branch.child a k))) :
    let C := D.branchConditioning branch a hedges
    ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ i, (C.freeIndex 0).index i = r := by
  let C := D.branchConditioning branch a hedges
  have hnode : C.node 0 = a := branch.start a
  change ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ i, (C.freeIndex 0).index i = r
  intro r
  by_cases hr : r = a
  · left
    exact hr.trans hnode.symm
  · right
    have hlt : a < r := hfirst r hr
    have hm : r ∈ D.rightRootNodes a 0 := by
      exact (D.mem_rightRootNodes a 0 r).2 hlt
    exact (OrderedSublevel.mem_range_ofFinset (D.rightRootNodes a 0) r).2 hm

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

private theorem fin_val_heq {m n : Nat} (x : Fin m) (y : Fin n) (h : HEq x y) :
    x.val = y.val := by
  exact Fin.val_eq_val_of_heq h

private theorem graded_cast_eq {n k : Nat} (h : n = k) (x : E.BoringRootTuple n) :
    (⟨n, x⟩ : E.GradedBoringTuple) = ⟨k, RootTuple.castBoringLevel h x⟩ := by
  cases h
  rfl

private theorem cast_boring_apply_heq {n k : Nat} (h : n = k)
    (x : E.BoringRootTuple n) (a : Fin (E.width 0)) :
    HEq ((RootTuple.castBoringLevel h x).1 a) (x.1 a) := by
  cases h
  rfl

/-- The branch claim for any ordered evolution, assuming dense homogeneous
witnesses on each of its fixed-branch conditioned free evolutions. -/
theorem branchSliceClaim_of_conditionedDense {κ : Type u} [Fintype κ]
    (D : E.ParentEdges) (a : Fin (E.width 0))
    (hfirst : ∀ b, b ≠ a → a < b)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (hfree : ∀ (branch : E.PathFamily)
      (hedges : ∀ k, (E.safety k).boring
        (Prescription.empty.insert (branch.node a k) (branch.child a k))),
      RootDenseStatement ((D.branchConditioning branch a hedges).freeEvolution) κ)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) : E.BranchSliceClaim a colour := by
  classical
  by_contra hn
  let Task := E.BranchSliceTask κ
  let (n : Nat) : Fintype (Task n) := Fintype.ofFinite _
  let ready : (Σ n, Task n) → E.BranchPoint a → Prop := E.branchTaskReady (κ := κ) a
  let hit := E.branchTaskHit a colour
  let choose := E.branchTask_choose_of_notClaim a colour hn
  obtain ⟨points, branch, hroot, hstep, hbranch, hedges, hpoints, hhits, hdefaults⟩ :=
    BranchPoint.exists_fair_limit Task ready hit choose D
  let C := D.branchConditioning branch a hedges
  have hcover := E.branchConditioning_root_cover_first D a hfirst branch hedges
  obtain ⟨m, base, c, hdense⟩ := hfree branch hedges C.freeParentEdges (C.branchColour colour)
  let baseAmbient : E.BoringRootTuple m := C.adjoinBranch m base
  let task : Σ n, Task n := ⟨m, baseAmbient, c⟩
  let j := GradedTaskQueue.code Task task
  have hheight : ∀ n, n ≤ (points n).height := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have hg := (hstep n).1
        omega
  have htask : m ≤ j := GradedTaskQueue.level_le_stage Task (GradedTaskQueue.slot_code Task task)
  have hm : m ≤ (points j).height := htask.trans (hheight j)
  let t := (points j).height - m
  have hlevel : m + t = (points j).height := Nat.add_sub_of_le hm
  let F := C.freeEvolution
  let P := (F.tail m).defaultPathFamily
  have hP : P.Boring (fun _ => True) t := (F.tail m).defaultPathFamily_boring (fun _ => True) t
  let x := RootTuple.image F base P hP
  let y := C.adjoinBranch (m + t) x
  let yy : E.BoringRootTuple (points j).height := RootTuple.castBoringLevel hlevel y
  have hfree' : RootTuple.Extends F C.freeParentEdges base.1 x.1 :=
    RootTuple.image_extends F C.freeParentEdges base P hP
  have hambient : RootTuple.Extends E D baseAmbient.1 y.1 :=
    (C.adjoinBranch_extends_iff D m t base x hcover).2 hfree'
  have hpre0 : GradedBoringTuple.Precedes (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨m + t, y⟩ :=
    (GradedBoringTuple.precedes_iff_extends D m t baseAmbient y).2 hambient
  have hpre : GradedBoringTuple.Precedes (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨(points j).height, yy⟩ := by
    rw [← graded_cast_eq E hlevel y]
    exact hpre0
  have hnode0 : C.node 0 = a := branch.start a
  have hybranch : y.1 a = C.node (m + t) := by
    exact (congrArg y.1 hnode0.symm).trans (C.adjoinBranch_branch (m + t) x)
  have hyat : yy.1 a = (points j).node := by
    apply eq_of_heq
    exact (cast_boring_apply_heq E hlevel y a).trans
      ((heq_of_eq hybranch).trans ((dependent_heq C.node hlevel).trans (heq_of_eq (hpoints j))))
  have hready : ready task (points j) := ⟨yy, hpre, hyat⟩
  have hhit := hhits task hready
  obtain ⟨yb, hbase_yb, hyb, hbad⟩ := hhit
  apply hbad
  change E.BranchSliceGood a colour ⟨(points j).height, yb⟩ c (points (j + 1))
  have hbase_yb' : GradedBoringTuple.Precedes
      (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨(points j).height, yb⟩ := hbase_yb
  have hgt : m < (points (j + 1)).height := hm.trans_lt (hstep j).1
  let t' := (points (j + 1)).height - m
  have ht' : 0 < t' := by dsimp [t']; omega
  have hlevel' : m + t' = (points (j + 1)).height := Nat.add_sub_of_le (le_of_lt hgt)
  obtain ⟨h, Q, hQ, hQhom⟩ := hdense t' ht'
  let R := (E.tail (m + t')).completedPaths (C.jointMaps (m + t') Q (fun _ => True))
  have hR : R.Boring (fun _ => True) h := C.jointMaps_completion_boring (m + t') Q (fun _ => True) h hQ
  have hRhom := C.branchSlice_homogeneous_transfer D hinj colour m t' h base Q hQ c hQhom hcover
  refine ⟨m + t', h, R, hR, hlevel', ?_, ?_⟩
  · intro b hb
    have hCnode : HEq (C.node (m + t')) (points (j + 1)).node :=
      (dependent_heq C.node hlevel').trans (heq_of_eq (hpoints (j + 1)))
    have hval := fin_val_heq (C.node (m + t')) (points (j + 1)).node hCnode
    have hlt : b < C.node (m + t') := by
      change b.val < (C.node (m + t')).val
      omega
    exact C.jointMaps_completion_left (m + t') Q (fun _ => True) b hlt h h (le_refl h)
  · intro z hybz hz
    have hbasez := GradedBoringTuple.precedes_trans D hbase_yb' hybz
    have hext : RootTuple.Extends E D baseAmbient.1 z.1 :=
      (GradedBoringTuple.precedes_iff_extends D m t' baseAmbient z).1 hbasez
    have hCnode : HEq (C.node (m + t')) (points (j + 1)).node :=
      (dependent_heq C.node hlevel').trans (heq_of_eq (hpoints (j + 1)))
    have hzC : z.1 a = C.node (m + t') := eq_of_heq (hz.trans hCnode.symm)
    have hzC' : z.1 (C.node 0) = C.node (m + t') := (congrArg z.1 hnode0).trans hzC
    exact hRhom z hext hzC'

end LevelEvolution
end BoringMilliken
