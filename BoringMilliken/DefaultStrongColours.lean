import BoringMilliken.DefaultStrongBoring
import BoringMilliken.DefaultNodeBoring
import BoringMilliken.NestedLevelFusion

/-! # Stabilizing colours on an actual default strong tree -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem defaultNode_relevel {s t : Nat} (he : s = t) (x : U)
    (hx : U.level x = s) (hy : U.level x = t) (h : Nat) :
    O.defaultNode B s x hx h = O.defaultNode B t x hy h := by
  cases he
  rfl

private theorem defaultNode_congr {s t : Nat} (he : s = t) {x y : U} (hxy : x = y)
    (hx : U.level x = s) (hy : U.level y = t) (h : Nat) :
    O.defaultNode B s x hx h = O.defaultNode B t y hy h := by
  cases he
  cases hxy
  rfl

/-- Default continuation preserves ambient boringness at any specified level. -/
theorem defaultNode_boring_at (s : Nat) (x : U) (hx : U.level x = s)
    (h : Nat) (hbor : O.NodeBoring B x) : O.NodeBoring B (O.defaultNode B s x hx h) := by
  have he := O.defaultNode_relevel B hx x rfl hx h
  rw [← he]
  exact O.defaultNode_boring B x h hbor

/-- The selected root is boring in the original forest. -/
theorem defaultStrongTree_root_boring (levels : Nat → Nat) (hlevels : StrictMono levels) :
    O.NodeBoring B (O.defaultStrongTree B levels hlevels).root := by
  rw [O.defaultStrongTree_root]
  exact O.defaultNode_boring_at B 0 ⊥ U.level_root (levels 0) (O.nodeBoring_root B)

/-- The original default continuation of a selected node belongs to the
next selected level of the default strong tree. -/
theorem defaultStrongTree_default_mem (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n) :
    O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n) ∈
      (O.defaultStrongTree B levels hlevels).sourceLevel (n + 1) := by
  have hxlevel : U.level x = levels n := hx.2
  let y := O.defaultNode B (levels n) x hx.2 1
  let h := levels (n + 1) - (levels n + 1)
  have hxy_le : x ≤ y := O.defaultNode_above B (levels n) x hx.2 1
  have hy : U.level y = levels n + 1 := O.defaultNode_level B (levels n) x hx.2 1
  have hxy_ne : x ≠ y := by intro he; have := congrArg U.level he; omega
  have hxy_lt : x < y := lt_of_le_of_ne hxy_le hxy_ne
  have hxy : x ⋖ y := by
    refine ⟨hxy_lt, ?_⟩
    intro z hxz hzy
    have h₁ := U.level_lt hxz
    have h₂ := U.level_lt hzy
    omega
  have hnext := O.defaultStrongTree_next_mem B levels hlevels n x hx y hxy
  change O.defaultNode B (levels n + 1) y _ h ∈ _ at hnext
  have he : 1 + h = levels (n + 1) - levels n := by
    have hs : levels n < levels (n + 1) := hlevels (Nat.lt_succ_self n)
    dsimp [h]
    omega
  have hcomp := O.defaultNode_add B (levels n) x hx.2 1 h
  have hc : O.defaultNode B (levels n + 1) y hy h =
      O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n) := by
    rw [← he]
    exact hcomp
  rw [hc] at hnext
  exact hnext

/-- A constant default-path vector keeps the colour of each selected
ambient endpoint along the next default continuation. -/
theorem defaultNode_color_of_vector_eq {κ : Type u} (colour : U → κ)
    (s : Nat) (x : U) (hx : U.level x = s) (h j : Nat)
    (heq : (O.toLevelEvolution B).defaultLevelVector
        (fun n a => colour (O.enum n a).2.1) s h =
      (O.toLevelEvolution B).defaultLevelVector
        (fun n a => colour (O.enum n a).2.1) s (h + j)) :
    colour (O.defaultNode B (s + h) (O.defaultNode B s x hx h)
      (O.defaultNode_level B s x hx h) j) = colour (O.defaultNode B s x hx h) := by
  rw [O.defaultNode_add]
  have hc := congrFun heq ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩)
  change colour (O.defaultNode B s x hx h) = colour (O.defaultNode B s x hx (h + j)) at hc
  exact hc.symm

/-- A finite colouring of all ambient nodes admits increasing levels whose
default strong tree has colour-preserving default continuations at every
selected node. The subtree has boring root and boundary maps by the
separate default-strong-tree theorems. -/
theorem exists_color_stable_defaultStrongTree {κ : Type u} [Fintype κ]
    (colour : U → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      ∀ n (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n),
        colour (O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n)) = colour x := by
  classical
  let E := O.toLevelEvolution B
  let χ : ∀ n, Fin (E.width n) → κ := fun n a => colour (O.enum n a).2.1
  obtain ⟨levels, rootVector, hlevels, hroot, hvectors⟩ := E.exists_default_vector_levels χ
  refine ⟨levels, hlevels, ?_⟩
  intro n x hx
  let C := O.defaultSelection B levels hlevels
  have hfront : x ∈ C.frontier n := by
    rw [← C.toStrongSubtree_sourceLevel n]
    exact hx
  cases n with
  | zero =>
      rw [C.frontier_zero] at hfront
      have hxroot : x = C.root := hfront
      subst x
      let h := levels 0
      let j := levels 1 - levels 0
      have hj : h + j = levels 1 := by
        dsimp [h, j]
        exact Nat.add_sub_of_le (hlevels.monotone (by omega : 0 ≤ 1))
      have hv : E.defaultLevelVector χ 0 h = E.defaultLevelVector χ 0 (h + j) := by
        rw [hj]
        exact (hroot 0).trans (hroot 1).symm
      have hc := O.defaultNode_color_of_vector_eq B colour 0 (⊥ : U) U.level_root h j hv
      change colour (O.defaultNode B (levels 0) C.root _ j) = colour C.root
      have hnode : C.root = O.defaultNode B 0 (⊥ : U) U.level_root h := rfl
      have he : levels 0 = 0 + h := by simp [h]
      have hpath := O.defaultNode_congr B he hnode hx.2 (O.defaultNode_level B 0 (⊥ : U) U.level_root h) j
      exact (congrArg colour hpath).trans (hc.trans (congrArg colour hnode.symm))
  | succ n =>
      obtain ⟨p, hp, y, hpy, rfl⟩ := (C.frontier_succ_iff n x).1 hfront
      let s := levels n + 1
      let h := levels (n + 1) - s
      let j := levels (n + 2) - levels (n + 1)
      have hs : s ≤ levels (n + 1) := Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n))
      have ht : levels (n + 1) ≤ levels (n + 2) := hlevels.monotone (by omega)
      have he : s + h = levels (n + 1) := Nat.add_sub_of_le hs
      have hj : h + j = levels (n + 2) - s := by dsimp [h, j]; omega
      have hv : E.defaultLevelVector χ s h = E.defaultLevelVector χ s (h + j) := by
        rw [hj]
        exact (hvectors n (n + 1) (by omega)).symm
      have hy : U.level y = s := (U.level_covBy hpy).trans
        (congrArg (· + 1) (C.frontier_level n hp))
      have hc := O.defaultNode_color_of_vector_eq B colour s y hy h j hv
      have hnext : C.next n p (C.frontier_level n hp) y hpy = O.defaultNode B s y hy h := rfl
      change colour (O.defaultNode B (levels (n + 1))
        (C.next n p (C.frontier_level n hp) y hpy) _ j) =
          colour (C.next n p (C.frontier_level n hp) y hpy)
      have hpath := O.defaultNode_congr B he.symm hnext hx.2 (O.defaultNode_level B s y hy h) j
      exact (congrArg colour hpath).trans (hc.trans (congrArg colour hnext.symm))

/-- A colouring of ambient boring nodes stabilizes along every default
continuation from a selected boring node. The endpoint is boring as well. -/
theorem exists_boringColor_stable_defaultStrongTree {κ : Type u} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      ∀ n (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n)
        (hbor : O.NodeBoring B x),
        ∃ (hnext : O.NodeBoring B (O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n))),
          colour ⟨O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n), hnext⟩ =
            colour ⟨x, hbor⟩ := by
  classical
  let c₀ := colour ⟨⊥, O.nodeBoring_root B⟩
  let total : U → κ := fun x => if h : O.NodeBoring B x then colour ⟨x, h⟩ else c₀
  obtain ⟨levels, hlevels, hstable⟩ := O.exists_color_stable_defaultStrongTree B total
  refine ⟨levels, hlevels, ?_⟩
  intro n x hx hbor
  have hnext := O.defaultNode_boring_at B (levels n) x hx.2 (levels (n + 1) - levels n) hbor
  refine ⟨hnext, ?_⟩
  have hc := hstable n x hx
  simpa [total, hbor, hnext] using hc


/-- The selected default strong tree has a boring root; its default
continuations stay in the tree, remain boring, and preserve the colour. -/
theorem exists_boringColor_defaultStrongTree {κ : Type u} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      O.NodeBoring B (O.defaultStrongTree B levels hlevels).root ∧
      ∀ n (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n)
        (hbor : O.NodeBoring B x),
        ∃ (hnext : O.NodeBoring B (O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n))),
          O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n) ∈
            (O.defaultStrongTree B levels hlevels).sourceLevel (n + 1) ∧
          colour ⟨O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n), hnext⟩ =
            colour ⟨x, hbor⟩ := by
  obtain ⟨levels, hlevels, hstable⟩ := O.exists_boringColor_stable_defaultStrongTree B colour
  refine ⟨levels, hlevels, O.defaultStrongTree_root_boring B levels hlevels, ?_⟩
  intro n x hx hbor
  obtain ⟨hnext, hc⟩ := hstable n x hx hbor
  exact ⟨hnext, O.defaultStrongTree_default_mem B levels hlevels n x hx, hc⟩

end OrderedForest
end BoringMilliken
