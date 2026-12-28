import BoringMilliken.BranchPathFusion
import BoringMilliken.EndpointPaths
import BoringMilliken.RootPrefix

/-! # A strictly increasing sequence determines a boring branch -/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution) (a : Fin (E.width 0))

/-- A node reached from the chosen root by a boring single-root path. -/
structure BranchPoint where
  height : Nat
  node : Fin (E.width height)
  boring : ∃ P : E.PathFamily, P.node a height = node ∧
    P.Boring (fun x => x = a) height

namespace BranchPoint
variable {E a}

/-- Strict extension is witnessed by an actual path through both points. -/
def StrictExtends (x y : E.BranchPoint a) : Prop :=
  x.height < y.height ∧ ∃ P : E.PathFamily,
    P.node a x.height = x.node ∧ P.node a y.height = y.node

/-- The selected root is boring. -/
noncomputable def root : E.BranchPoint a := by
  let P := E.completedPaths E.emptyMaps
  refine ⟨0, a, P, P.start a, ?_⟩
  intro k hk
  omega

/-- Every boring single-root path gives a boring branch point. -/
def ofPath (P : E.PathFamily) (h : Nat) (hb : P.Boring (fun x => x = a) h) : E.BranchPoint a :=
  ⟨h, P.node a h, P, rfl, hb⟩

/-- Choose one boring witness path for a branch point. -/
noncomputable def witness (x : E.BranchPoint a) : E.PathFamily := Classical.choose x.boring

theorem witness_end (x : E.BranchPoint a) : x.witness.node a x.height = x.node :=
  (Classical.choose_spec x.boring).1

theorem witness_boring (x : E.BranchPoint a) :
    x.witness.Boring (fun x => x = a) x.height := (Classical.choose_spec x.boring).2

/-- Continue a boring point by one default step, completing the resulting
path family on all nodes. -/
noncomputable def defaultGluedPaths (x : E.BranchPoint a) : E.PathFamily :=
  E.completedPaths (E.gluedMaps x.witness x.height (E.tail x.height).defaultPathFamily
    (fun z => z = a) (fun _ => True))

theorem defaultGluedPaths_boring (x : E.BranchPoint a) :
    x.defaultGluedPaths.Boring (fun z => z = a) (x.height + 1) := by
  let Q := (E.tail x.height).defaultPathFamily
  have hQ : Q.Boring (fun _ => True) 1 :=
    (E.tail x.height).defaultPathFamily_boring (fun _ => True) 1
  have h := E.glued_completed_boring x.witness x.height Q (fun z => z = a)
    (fun _ => True) 1 x.witness_boring hQ
  exact (x.defaultGluedPaths).boring_restrict _ _ _ h (by intro z hz; exact ⟨hz, trivial⟩)

theorem defaultGluedPaths_prefix (x : E.BranchPoint a) (k : Nat) (hk : k ≤ x.height) :
    x.defaultGluedPaths.node a k = x.witness.node a k := by
  exact E.glued_before_agrees x.witness x.height (E.tail x.height).defaultPathFamily
    (fun z => z = a) (fun _ => True) a ⟨rfl, trivial⟩ k hk

/-- The default successor of a boring point is again a boring point. -/
noncomputable def defaultExtension (x : E.BranchPoint a) : E.BranchPoint a :=
  ofPath x.defaultGluedPaths (x.height + 1) x.defaultGluedPaths_boring

theorem defaultExtension_strict (x : E.BranchPoint a) : x.StrictExtends x.defaultExtension := by
  refine ⟨by change x.height < x.height + 1; omega, x.defaultGluedPaths, ?_, rfl⟩
  exact (x.defaultGluedPaths_prefix x.height (le_refl _)).trans x.witness_end

theorem defaultExtension_node (x : E.BranchPoint a) :
    x.defaultExtension.node = (E.tail x.height).defaultPath x.node 1 := by
  have he := E.glued_after_agrees x.witness x.height (E.tail x.height).defaultPathFamily
    (fun z => z = a) (fun _ => True) a ⟨rfl, trivial⟩ 1
  exact he.trans (congrArg (fun z => (E.tail x.height).defaultPath z 1) x.witness_end)

/-- Consecutive strictly extending boring points yield compatible prefixes,
using only uniqueness of parent nodes, not independence of boring choices. -/
noncomputable def approximation (D : E.ParentEdges) (p : Nat → E.BranchPoint a)
    (hstep : ∀ n, (p n).StrictExtends (p (n + 1))) : E.BranchApproximation a where
  height n := (p n).height
  growth n := (hstep n).1
  path n := (p n).witness
  boring n := (p n).witness_boring
  agree := by
    intro n k hk
    obtain ⟨hlt, R, hRold, hRnew⟩ := hstep n
    have hend : (p (n + 1)).witness.node a (p (n + 1)).height =
        R.node a (p (n + 1)).height := (p (n + 1)).witness_end.trans hRnew.symm
    have hprefix : (p (n + 1)).witness.node a (p n).height =
        (p n).witness.node a (p n).height :=
      (D.node_eq_of_end (p (n + 1)).witness R a (p (n + 1)).height hend
        (p n).height (le_of_lt hlt)).trans (hRold.trans (p n).witness_end.symm)
    exact D.node_eq_of_end (p (n + 1)).witness (p n).witness a (p n).height hprefix k hk

/-- The fused path meets every point in the increasing sequence and is a
full boring path family at every finite height. -/
theorem exists_limit (D : E.ParentEdges) (p : Nat → E.BranchPoint a)
    (hstep : ∀ n, (p n).StrictExtends (p (n + 1))) :
    ∃ Q : E.PathFamily,
      (∀ h, Q.Boring (fun _ => True) h) ∧
      ∀ n, Q.node a (p n).height = (p n).node := by
  let A := approximation D p hstep
  refine ⟨A.limitPaths, A.limitPaths_boring, ?_⟩
  intro n
  exact (A.limitPaths_agree n (p n).height (le_refl _)).trans (p n).witness_end

end BranchPoint
end LevelEvolution
end BoringMilliken
