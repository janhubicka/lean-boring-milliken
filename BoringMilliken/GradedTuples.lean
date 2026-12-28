import BoringMilliken.BranchTupleMaps
import BoringMilliken.BranchTaskDiagonal

/-! # Boring tuples at arbitrary levels

A level-indexed tuple order avoids repeated arithmetic casts when processing
requirements at different heights. Its extension relation is proved
equivalent to the existing parent-decoder relation. -/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- A boring root tuple together with its level. -/
abbrev GradedBoringTuple := Σ n, E.BoringRootTuple n

namespace GradedBoringTuple
variable {E}

/-- One boring path family witnesses both tuples. -/
def Precedes (x y : E.GradedBoringTuple) : Prop :=
  x.1 ≤ y.1 ∧ ∃ P : E.PathFamily, P.Boring (fun _ => True) y.1 ∧
    ∀ a, P.node a x.1 = x.2.1 a ∧ P.node a y.1 = y.2.1 a

theorem precedes_refl (x : E.GradedBoringTuple) : x.Precedes x := by
  obtain ⟨P, hp, hb⟩ := x.2.2
  exact ⟨le_refl _, P, hb, fun a => ⟨hp a, hp a⟩⟩

/-- Parent uniqueness makes extension transitive for jointly boring tuples. -/
theorem precedes_trans (D : E.ParentEdges) {x y z : E.GradedBoringTuple}
    (hxy : x.Precedes y) (hyz : y.Precedes z) : x.Precedes z := by
  obtain ⟨hlev, P, _, hp⟩ := hxy
  obtain ⟨hlev', Q, hQ, hq⟩ := hyz
  refine ⟨hlev.trans hlev', Q, hQ, ?_⟩
  intro a
  have he : P.node a y.1 = Q.node a y.1 := (hp a).2.trans (hq a).1.symm
  have he' := D.node_eq_of_end P Q a y.1 he x.1 hlev
  exact ⟨he'.symm.trans (hp a).1, (hq a).2⟩

/-- For fixed level difference this is exactly the existing root-tuple
extension relation. -/
theorem precedes_iff_extends (D : E.ParentEdges) (m t : Nat)
    (x : E.BoringRootTuple m) (y : E.BoringRootTuple (m + t)) :
    Precedes ⟨m, x⟩ ⟨m + t, y⟩ ↔ RootTuple.Extends E D x.1 y.1 := by
  constructor
  · rintro ⟨_, P, _, hp⟩ a
    have he := D.root_segment P a m t
    exact (congrArg ((D.tail m).root t) (hp a).2.symm).trans (he.trans (hp a).1)
  · intro hxy
    obtain ⟨P, hp, hb⟩ := y.2
    refine ⟨Nat.le_add_right _ _, P, hb, ?_⟩
    intro a
    have he := (congrArg ((D.tail m).root t) (hp a).symm).trans (D.root_segment P a m t)
    exact ⟨he.symm.trans (hxy a), hp a⟩

/-- Select the distinguished coordinate of a boring tuple as a boring point. -/
noncomputable def branchPoint (a : Fin (E.width 0)) (x : E.GradedBoringTuple) : E.BranchPoint a := by
  let P := Classical.choose x.2.2
  have hp := Classical.choose_spec x.2.2
  have hbor : P.Boring (fun b => b = a) x.1 :=
    P.boring_restrict (fun _ => True) (fun b => b = a) x.1 hp.2 (fun _ _ => trivial)
  exact ⟨x.1, x.2.1 a, P, hp.1 a, hbor⟩

@[simp] theorem branchPoint_height (a : Fin (E.width 0)) (x : E.GradedBoringTuple) :
    (branchPoint a x).height = x.1 := rfl

@[simp] theorem branchPoint_node (a : Fin (E.width 0)) (x : E.GradedBoringTuple) :
    (branchPoint a x).node = x.2.1 a := rfl

end GradedBoringTuple
end LevelEvolution
end BoringMilliken
