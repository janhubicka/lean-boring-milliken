import BoringMilliken.BranchSliceGame

/-! # The branch-slice claim from lower-dimensional density -/
namespace BoringMilliken
namespace LevelEvolution

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {a b : α} (h : a = b) : HEq (f a) (f b) := by
  cases h
  rfl

private theorem fin_val_heq {m n : Nat} (i : Fin m) (j : Fin n) (h : HEq i j) : i.val = j.val := by
  exact Fin.val_eq_val_of_heq h

private theorem graded_cast_eq {E : LevelEvolution} {n k : Nat} (h : n = k)
    (x : E.BoringRootTuple n) :
    (⟨n, x⟩ : E.GradedBoringTuple) = ⟨k, RootTuple.castBoringLevel h x⟩ := by
  cases h
  rfl

private theorem cast_boring_apply_heq {E : LevelEvolution} {n k : Nat} (h : n = k)
    (x : E.BoringRootTuple n) (a : Fin (E.width 0)) :
    HEq ((RootTuple.castBoringLevel h x).1 a) (x.1 a) := by
  cases h
  rfl

end LevelEvolution

namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0)) (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- The branch-slice claim follows from the dense product theorem in the
other coordinates. No independence of the boring system is assumed. -/
theorem branchSliceClaim_of_productDense {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    (O.toLevelEvolution B).BranchSliceClaim a (O.productColourToRoots B colour) := by
  classical
  by_contra hn
  let E := O.toLevelEvolution B
  let D := O.parentEdges B
  let χ := O.productColourToRoots B colour
  let Task := E.BranchSliceTask κ
  let (n : Nat) : Fintype (Task n) := Fintype.ofFinite _
  let ready : (Σ n, Task n) → E.BranchPoint a → Prop := E.branchTaskReady (κ := κ) a
  let hit := E.branchTaskHit a χ
  let choose := E.branchTask_choose_of_notClaim a χ hn
  obtain ⟨points, branch, hroot, hstep, hbranch, hedges, hpoints, hhits, hdefaults⟩ :=
    BranchPoint.exists_fair_limit Task ready hit choose D
  let C := D.branchConditioning branch a hedges
  have hcover := O.branchConditioned_root_cover B a hfirst branch hedges
  obtain ⟨m, base, c, hdense⟩ :=
    O.branchProduct_dense_ambient_slices B a hfirst branch hedges hd colour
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
  have hfree : RootTuple.Extends F C.freeParentEdges base.1 x.1 :=
    RootTuple.image_extends F C.freeParentEdges base P hP
  have hambient : RootTuple.Extends E D baseAmbient.1 y.1 :=
    (C.adjoinBranch_extends_iff D m t base x hcover).2 hfree
  have hpre0 : GradedBoringTuple.Precedes (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨m + t, y⟩ :=
    (GradedBoringTuple.precedes_iff_extends D m t baseAmbient y).2 hambient
  have hpre : GradedBoringTuple.Precedes (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨(points j).height, yy⟩ := by
    rw [← graded_cast_eq hlevel y]
    exact hpre0
  have hnode0 : C.node 0 = a := branch.start a
  have hybranch : y.1 a = C.node (m + t) := by
    exact (congrArg y.1 hnode0.symm).trans (C.adjoinBranch_branch (m + t) x)
  have hyat : yy.1 a = (points j).node := by
    apply eq_of_heq
    exact (cast_boring_apply_heq hlevel y a).trans
      ((heq_of_eq hybranch).trans ((dependent_heq C.node hlevel).trans (heq_of_eq (hpoints j))))
  have hready : ready task (points j) := ⟨yy, hpre, hyat⟩
  have hhit := hhits task hready
  obtain ⟨yb, hbase_yb, hyb, hbad⟩ := hhit
  apply hbad
  change E.BranchSliceGood a χ ⟨(points j).height, yb⟩ c (points (j + 1))
  have hbase_yb' : GradedBoringTuple.Precedes
      (⟨m, baseAmbient⟩ : E.GradedBoringTuple) ⟨(points j).height, yb⟩ := hbase_yb
  have hgt : m < (points (j + 1)).height := hm.trans_lt (hstep j).1
  let t' := (points (j + 1)).height - m
  have ht' : 0 < t' := by dsimp [t']; omega
  have hlevel' : m + t' = (points (j + 1)).height := Nat.add_sub_of_le (le_of_lt hgt)
  obtain ⟨h, Q, hQ, hQbranch, hQleft, hQhom⟩ := hdense t' ht'
  refine ⟨m + t', h, Q, hQ, hlevel', ?_, ?_⟩
  · intro b hb
    have hCnode : HEq (C.node (m + t')) (points (j + 1)).node :=
      (dependent_heq C.node hlevel').trans (heq_of_eq (hpoints (j + 1)))
    have hval := fin_val_heq (C.node (m + t')) (points (j + 1)).node hCnode
    have hlt : b < C.node (m + t') := by
      change b.val < (C.node (m + t')).val
      omega
    exact hQleft b hlt h (le_refl h)
  · intro z hybz hz
    have hbasez := GradedBoringTuple.precedes_trans D hbase_yb' hybz
    have hext : RootTuple.Extends E D baseAmbient.1 z.1 :=
      (GradedBoringTuple.precedes_iff_extends D m t' baseAmbient z).1 hbasez
    have hCnode : HEq (C.node (m + t')) (points (j + 1)).node :=
      (dependent_heq C.node hlevel').trans (heq_of_eq (hpoints (j + 1)))
    have hzC : z.1 a = C.node (m + t') := eq_of_heq (hz.trans hCnode.symm)
    have hzC' : z.1 (C.node 0) = C.node (m + t') := (congrArg z.1 hnode0).trans hzC
    exact hQhom z hext hzC'

end OrderedForest
end BoringMilliken
