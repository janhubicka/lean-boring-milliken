import BoringMilliken.BranchPointFusion
import BoringMilliken.GradedTaskQueue
import BoringMilliken.RootBranchConditioning

/-! # Fair diagonalization along a boring branch

A finite-level family of tasks is visited fairly. Whenever a task is ready,
an assumed strict boring extension realizes its requirement; otherwise the
branch takes the default successor. Coherent endpoints fuse to a full boring
branch. The existence of the task-specific extensions is an explicit input.
-/
namespace BoringMilliken
namespace LevelEvolution
namespace BranchPoint

variable {E : LevelEvolution} {a : Fin (E.width 0)}
  (Task : Nat → Type u)
  (ready : (Σ n, Task n) → E.BranchPoint a → Prop)
  (hit : (Σ n, Task n) → E.BranchPoint a → E.BranchPoint a → Prop)
  (choose : ∀ (p : Σ n, Task n) (x : E.BranchPoint a),
    p.1 ≤ x.height → ready p x → ∃ y, x.StrictExtends y ∧ hit p x y)

/-- Process one scheduled task; if it is unavailable or not ready, take
the distinguished default successor. -/
noncomputable def taskStep (p : Option (Σ n, Task n)) (x : E.BranchPoint a) : E.BranchPoint a := by
  classical
  exact match p with
    | none => x.defaultExtension
    | some task => if h : task.1 ≤ x.height ∧ ready task x then
        Classical.choose (choose task x h.1 h.2)
      else x.defaultExtension

theorem taskStep_strict (p : Option (Σ n, Task n)) (x : E.BranchPoint a) :
    x.StrictExtends (taskStep Task ready hit choose p x) := by
  classical
  cases p with
  | none => exact x.defaultExtension_strict
  | some p =>
      by_cases h : p.1 ≤ x.height ∧ ready p x
      · simp only [taskStep, dite_eq_left h]
        exact (Classical.choose_spec (choose p x h.1 h.2)).1
      · simp only [taskStep, dite_eq_right h]
        exact x.defaultExtension_strict

theorem taskStep_hit (p : Σ n, Task n) (x : E.BranchPoint a)
    (hle : p.1 ≤ x.height) (hr : ready p x) :
    hit p x (taskStep Task ready hit choose (some p) x) := by
  classical
  have h : p.1 ≤ x.height ∧ ready p x := ⟨hle, hr⟩
  simp only [taskStep, dite_eq_left h]
  exact (Classical.choose_spec (choose p x hle hr)).2

theorem taskStep_default_of_unready (p : Option (Σ n, Task n)) (x : E.BranchPoint a)
    (hn : ∀ task, p = some task → ¬ ready task x) :
    taskStep Task ready hit choose p x = x.defaultExtension := by
  classical
  cases p with
  | none => rfl
  | some p =>
      have h : ¬ (p.1 ≤ x.height ∧ ready p x) := fun hp => hn p rfl hp.2
      simp only [taskStep, dite_eq_right h]

variable [∀ n, Fintype (Task n)]

/-- Start at the root and process the stage's slot. -/
noncomputable def taskSequence : Nat → E.BranchPoint a
  | 0 => BranchPoint.root
  | n + 1 => taskStep Task ready hit choose (GradedTaskQueue.slot Task n) (taskSequence n)

theorem taskSequence_strict (n : Nat) :
    (taskSequence Task ready hit choose n).StrictExtends
      (taskSequence Task ready hit choose (n + 1)) :=
  taskStep_strict Task ready hit choose _ _

theorem taskSequence_height (n : Nat) : n ≤ (taskSequence Task ready hit choose n).height := by
  induction n with
  | zero => omega
  | succ n ih =>
      have hg := (taskSequence_strict Task ready hit choose n).1
      omega

/-- At the scheduled stage, the task's level is within the current point. -/
theorem taskSequence_task_level (p : Σ n, Task n) :
    p.1 ≤ (taskSequence Task ready hit choose (GradedTaskQueue.code Task p)).height := by
  have h := GradedTaskQueue.level_le_stage Task (GradedTaskQueue.slot_code Task p)
  exact h.trans (taskSequence_height Task ready hit choose (GradedTaskQueue.code Task p))

/-- Each task is handled at its canonical stage whenever it is ready. -/
theorem taskSequence_hits (p : Σ n, Task n)
    (hr : ready p (taskSequence Task ready hit choose (GradedTaskQueue.code Task p))) :
    hit p (taskSequence Task ready hit choose (GradedTaskQueue.code Task p))
      (taskSequence Task ready hit choose (GradedTaskQueue.code Task p + 1)) := by
  change hit p (taskSequence Task ready hit choose (GradedTaskQueue.code Task p))
    (taskStep Task ready hit choose (GradedTaskQueue.slot Task (GradedTaskQueue.code Task p))
      (taskSequence Task ready hit choose (GradedTaskQueue.code Task p)))
  rw [GradedTaskQueue.slot_code]
  exact taskStep_hit Task ready hit choose p _ (taskSequence_task_level Task ready hit choose p) hr

private theorem point_node_heq (x y : E.BranchPoint a) (h : x = y) : HEq x.node y.node := by
  cases h
  rfl

/-- When a slot is empty or its task is not ready, the point advances by
the actual default successor. -/
theorem taskSequence_default (n : Nat)
    (hn : ∀ p, GradedTaskQueue.slot Task n = some p →
      ¬ ready p (taskSequence Task ready hit choose n)) :
    HEq ((taskSequence Task ready hit choose (n + 1)).node)
      (((E.tail (taskSequence Task ready hit choose n).height).defaultPath
        (taskSequence Task ready hit choose n).node 1)) := by
  have he : taskSequence Task ready hit choose (n + 1) =
      (taskSequence Task ready hit choose n).defaultExtension :=
    taskStep_default_of_unready Task ready hit choose _ _ hn
  exact (point_node_heq _ _ he).trans
    (heq_of_eq ((taskSequence Task ready hit choose n).defaultExtension_node))

include choose in
/-- The fair sequence has a full boring limit path passing through every
scheduled point; every ready task is hit when it is visited. -/
theorem exists_fair_limit (D : E.ParentEdges) :
    ∃ (points : Nat → E.BranchPoint a) (Q : E.PathFamily),
      points 0 = BranchPoint.root ∧
      (∀ n, (points n).StrictExtends (points (n + 1))) ∧
      (∀ h, Q.Boring (fun _ => True) h) ∧
      (∀ k, (E.safety k).boring (Prescription.empty.insert (Q.node a k) (Q.child a k))) ∧
      (∀ n, Q.node a (points n).height = (points n).node) ∧
      (∀ p : Σ n, Task n, ready p (points (GradedTaskQueue.code Task p)) →
        hit p (points (GradedTaskQueue.code Task p))
          (points (GradedTaskQueue.code Task p + 1))) ∧
      (∀ n, (∀ p, GradedTaskQueue.slot Task n = some p → ¬ ready p (points n)) →
        HEq ((points (n + 1)).node) (((E.tail (points n).height).defaultPath (points n).node 1))) := by
  let points := taskSequence Task ready hit choose
  obtain ⟨Q, hQ, hpoints⟩ := BranchPoint.exists_limit D points (taskSequence_strict Task ready hit choose)
  refine ⟨points, Q, rfl, taskSequence_strict Task ready hit choose, hQ,
    ParentEdges.path_edge_boring Q a hQ, hpoints, ?_, ?_⟩
  · intro p hp
    exact taskSequence_hits Task ready hit choose p hp
  · intro n hn
    exact taskSequence_default Task ready hit choose n hn

end BranchPoint
end LevelEvolution
end BoringMilliken
