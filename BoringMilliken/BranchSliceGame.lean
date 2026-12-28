import BoringMilliken.GradedTuples

/-! # The failure game for the branch claim -/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution) (a : Fin (E.width 0))

/-- A full boring map at the point's level, default on nodes to its left,
homogeneous above the base on the point's branch slice. -/
def BranchSliceGood {κ : Type u} (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (base : E.GradedBoringTuple) (c : κ) (point : E.BranchPoint a) : Prop :=
  ∃ (n h : Nat) (Q : (E.tail n).PathFamily) (hQ : Q.Boring (fun _ => True) h),
    n = point.height ∧
    (∀ b : Fin (E.width n), b.val < point.node.val →
      Q.node b h = (E.tail n).defaultPath b h) ∧
    (∀ y : E.BoringRootTuple n,
      base.Precedes ⟨n, y⟩ → HEq (y.1 a) point.node →
      colour (n + h) (RootTuple.image E y Q hQ) = c)

/-- The branch claim in the root-indexed ordered-forest interface. -/
def BranchSliceClaim {κ : Type u} (colour : (n : Nat) → E.BoringRootTuple n → κ) : Prop :=
  ∃ (base : E.GradedBoringTuple) (c : κ), ∀ point : E.BranchPoint a,
    (base.branchPoint a).StrictExtends point → E.BranchSliceGood a colour base c point

/-- A task is a boring tuple and a colour at the same finite level. -/
abbrev BranchSliceTask (κ : Type u) (n : Nat) := E.BoringRootTuple n × κ

/-- At the current branch point, a task is ready if its base has a boring
extension compatible with that point. -/
def branchTaskReady {κ : Type u} (p : Σ n, E.BranchSliceTask κ n) (point : E.BranchPoint a) : Prop :=
  ∃ y : E.BoringRootTuple point.height,
    GradedBoringTuple.Precedes ⟨p.1, p.2.1⟩ ⟨point.height, y⟩ ∧ y.1 a = point.node

/-- A hit records a compatible tuple and a later point witnessing failure
of the branch-slice conclusion for that tuple and colour. -/
def branchTaskHit {κ : Type u} (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (p : Σ n, E.BranchSliceTask κ n) (point next : E.BranchPoint a) : Prop :=
  ∃ y : E.BoringRootTuple point.height,
    GradedBoringTuple.Precedes ⟨p.1, p.2.1⟩ ⟨point.height, y⟩ ∧
    y.1 a = point.node ∧ ¬ E.BranchSliceGood a colour ⟨point.height, y⟩ p.2.2 next

/-- Negating the claim supplies the task-by-task witness required by the
fair diagonalization; incompatibility is handled by its default step. -/
theorem branchTask_choose_of_notClaim {κ : Type u}
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (hn : ¬ E.BranchSliceClaim a colour) :
    ∀ (p : Σ n, E.BranchSliceTask κ n) (point : E.BranchPoint a),
      p.1 ≤ point.height → E.branchTaskReady a p point →
      ∃ next, point.StrictExtends next ∧ E.branchTaskHit a colour p point next := by
  classical
  have hfail : ∀ (base : E.GradedBoringTuple) (c : κ),
      ∃ next, (base.branchPoint a).StrictExtends next ∧ ¬ E.BranchSliceGood a colour base c next := by
    intro base c
    by_contra hnone
    apply hn
    refine ⟨base, c, ?_⟩
    intro point hp
    by_contra hbad
    exact hnone ⟨point, hp, hbad⟩
  intro p point _ hready
  obtain ⟨y, hpre, hy⟩ := hready
  let base : E.GradedBoringTuple := ⟨point.height, y⟩
  obtain ⟨next, hstrict, hbad⟩ := hfail base p.2.2
  obtain ⟨hgt, R, hRold, hRnew⟩ := hstrict
  refine ⟨next, ⟨hgt, R, ?_, hRnew⟩, y, hpre, hy, hbad⟩
  exact hRold.trans hy

end LevelEvolution
end BoringMilliken
