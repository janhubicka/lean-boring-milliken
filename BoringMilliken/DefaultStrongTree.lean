import BoringMilliken.SelectedStrongTree
import BoringMilliken.BoringNodeColours
import BoringMilliken.RootPrefix
import BoringMilliken.NestedLevelFusion
import BoringMilliken.PathComposition

/-! # Default strong trees on prescribed levels

On a one-coordinate ambient forest, follow the original default paths from
the root and, at each retained node, from every ambient immediate child.
The general selected-continuation construction produces an actual strong
subtree. Boringness and colour stability are separate obligations.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- The actual ambient node at the end of a default path of length `h`. -/
noncomputable def defaultNode (s : Nat) (x : U) (hx : U.level x = s) (h : Nat) : U :=
  (O.enum (s + h) (((O.toLevelEvolution B).tail s).defaultPath
    ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩) h)).2.1

@[simp] theorem defaultNode_zero (s : Nat) (x : U) (hx : U.level x = s) :
    O.defaultNode B s x hx 0 = x := by
  change (O.enum s ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩)).2.1 = x
  rw [(O.enum s).apply_symm_apply]

theorem defaultNode_level (s : Nat) (x : U) (hx : U.level x = s) (h : Nat) :
    U.level (O.defaultNode B s x hx h) = s + h := by
  exact (O.enum (s + h) (((O.toLevelEvolution B).tail s).defaultPath
    ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩) h)).2.2

theorem singletonEnum_inverse (s : Nat) (a : Fin (O.width s)) :
    (O.enum s).symm ⟨0, ⟨(O.enum s a).2.1, (O.enum s a).2.2⟩⟩ = a := by
  apply (O.enum s).injective
  rw [(O.enum s).apply_symm_apply]
  rcases he : O.enum s a with ⟨i, ⟨x, hx⟩⟩
  have hi : i = 0 := by
    apply Fin.ext
    have h := i.isLt
    omega
  subst i
  rfl

/-- In the single-tree enumeration, `defaultNode` is exactly the endpoint
selected by the indexed default path. -/
theorem defaultNode_enum (s : Nat) (a : Fin (O.width s)) (h : Nat) :
    O.defaultNode B s (O.enum s a).2.1 (O.enum s a).2.2 h =
      (O.enum (s + h) (((O.toLevelEvolution B).tail s).defaultPath a h)).2.1 := by
  unfold defaultNode
  rw [singletonEnum_inverse]

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (h : Nat) :
    HEq (E₁.defaultPath a h) (E₂.defaultPath b h) := by
  cases he
  cases hab
  rfl

private theorem enum_node_heq {s t : Nat} (he : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    HEq (O.enum s a).2.1 (O.enum t b).2.1 := by
  cases he
  cases hab
  rfl

/-- Default paths from actual ambient nodes compose across consecutive gaps. -/
theorem defaultNode_add (s : Nat) (x : U) (hx : U.level x = s) (h j : Nat) :
    O.defaultNode B (s + h) (O.defaultNode B s x hx h) (O.defaultNode_level B s x hx h) j =
      O.defaultNode B s x hx (h + j) := by
  let E := O.toLevelEvolution B
  let F := E.tail s
  let a := (O.enum s).symm ⟨0, ⟨x, hx⟩⟩
  let q := F.defaultPath a h
  have hidx : (O.enum (s + h)).symm
      ⟨0, ⟨O.defaultNode B s x hx h, O.defaultNode_level B s x hx h⟩⟩ = q := by
    exact O.singletonEnum_inverse (s + h) q
  change (O.enum ((s + h) + j) ((E.tail (s + h)).defaultPath
    ((O.enum (s + h)).symm ⟨0, ⟨O.defaultNode B s x hx h, O.defaultNode_level B s x hx h⟩⟩) j)).2.1 =
      (O.enum (s + (h + j)) (F.defaultPath a (h + j))).2.1
  rw [hidx]
  apply eq_of_heq
  apply O.enum_node_heq (Nat.add_assoc s h j)
  have he := E.tail_tail s h
  have hp := defaultPath_evolution_heq he q q HEq.rfl j
  have hadd := F.defaultPath_add a h j
  exact hp.symm.trans (heq_of_eq hadd.symm)

private theorem singletonAncestor_iff {s t : Nat}
    (x : (singletonForest U).Level s) (y : (singletonForest U).Level t) :
    (singletonForest U).Ancestor x y ↔ x.2.1 ≤ y.2.1 := by
  rcases x with ⟨i, ⟨x, hx⟩⟩
  rcases y with ⟨j, ⟨y, hy⟩⟩
  have hij : i = j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  subst j
  constructor
  · rintro ⟨he, h⟩
    have he' : he = rfl := Subsingleton.elim _ _
    simpa only [he'] using h
  · intro h
    exact ⟨rfl, h⟩

theorem defaultNode_above (s : Nat) (x : U) (hx : U.level x = s) (h : Nat) :
    x ≤ O.defaultNode B s x hx h := by
  let E := O.toLevelEvolution B
  let a := (O.enum s).symm ⟨0, ⟨x, hx⟩⟩
  let P := (E.tail s).defaultPathFamily
  have hr := (O.shiftedEdges B s).root_node P a h
  have ha := O.shifted_root_ancestor B s h (P.node a h)
  rw [hr] at ha
  have ha' : O.enum s a = ⟨0, ⟨x, hx⟩⟩ := (O.enum s).apply_symm_apply _
  rw [ha'] at ha
  exact (singletonAncestor_iff ⟨0, ⟨x, hx⟩⟩ (O.enum (s + h) (P.node a h))).1 ha

/-- Pick the root and every later continuation by following the original
default paths. The selected levels may start above the ambient root. -/
noncomputable def defaultSelection (levels : Nat → Nat) (hlevels : StrictMono levels) :
    SelectedStrongTree U where
  levels := levels
  levels_strict := hlevels
  root := O.defaultNode B 0 (⊥ : U) U.level_root (levels 0)
  root_level := by simpa using O.defaultNode_level B 0 (⊥ : U) U.level_root (levels 0)
  next n x hx y hxy := O.defaultNode B (levels n + 1) y
    ((U.level_covBy hxy).trans (congrArg (· + 1) hx)) (levels (n + 1) - (levels n + 1))
  next_level := by
    intro n x hx y hxy
    rw [O.defaultNode_level]
    exact Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))
  next_above := by
    intro n x hx y hxy
    exact O.defaultNode_above B (levels n + 1) y
      ((U.level_covBy hxy).trans (congrArg (· + 1) hx)) (levels (n + 1) - (levels n + 1))

/-- The selected default continuations form an actual ambient strong tree. -/
noncomputable def defaultStrongTree (levels : Nat → Nat) (hlevels : StrictMono levels) :
    Milliken.GeneralTree.StrongSubtree U := (O.defaultSelection B levels hlevels).toStrongSubtree

theorem defaultStrongTree_root (levels : Nat → Nat) (hlevels : StrictMono levels) :
    (O.defaultStrongTree B levels hlevels).root = O.defaultNode B 0 (⊥ : U) U.level_root (levels 0) := rfl

/-- The selected root is the endpoint of a full boring default path family
from the original root level. -/
theorem defaultStrongTree_root_path (levels : Nat → Nat) (hlevels : StrictMono levels) :
    ∃ (P : ((O.toLevelEvolution B).tail 0).PathFamily),
      P.Boring (fun _ => True) (levels 0) ∧
      (O.defaultStrongTree B levels hlevels).root =
        (O.enum (0 + levels 0) (P.node ((O.enum 0).symm ⟨0, ⟨⊥, U.level_root⟩⟩) (levels 0))).2.1 := by
  exact ⟨((O.toLevelEvolution B).tail 0).defaultPathFamily,
    ((O.toLevelEvolution B).tail 0).defaultPathFamily_boring (fun _ => True) (levels 0), rfl⟩

/-- Every chosen next-level node is the default continuation of the
corresponding actual ambient child. -/
theorem defaultStrongTree_next_mem (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n)
    (y : U) (hxy : x ⋖ y) :
    O.defaultNode B (levels n + 1) y
      ((U.level_covBy hxy).trans (congrArg (· + 1) hx.2)) (levels (n + 1) - (levels n + 1)) ∈
      (O.defaultStrongTree B levels hlevels).sourceLevel (n + 1) := by
  let C := O.defaultSelection B levels hlevels
  have hxf : x ∈ C.frontier n := by
    rw [← C.toStrongSubtree_sourceLevel n]
    exact hx
  change O.defaultNode B (levels n + 1) y
    ((U.level_covBy hxy).trans (congrArg (· + 1) hx.2)) (levels (n + 1) - (levels n + 1)) ∈
      C.toStrongSubtree.sourceLevel (n + 1)
  rw [C.toStrongSubtree_sourceLevel (n + 1)]
  apply (C.frontier_succ_iff n _).2
  exact ⟨x, hxf, y, hxy, rfl⟩

end OrderedForest
end BoringMilliken
