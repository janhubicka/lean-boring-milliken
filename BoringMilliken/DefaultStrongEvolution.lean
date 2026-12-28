import BoringMilliken.StrongEvolution
import BoringMilliken.DefaultStrongColours

/-! # The induced evolution on a default strong tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- On its entire boundary, the default-tree boundary map is exactly the
original default path through the skipped levels. -/
theorem defaultStrongTree_boundary_default (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (a : Fin (O.width (levels n + 1)))
    (ha : O.strongBoundary B (O.defaultStrongVector B levels hlevels) levels n a) :
    let h := levels (n + 1) - (levels n + 1)
    let hh : (levels n + 1) + h = levels (n + 1) :=
      Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))
    (O.strongBoundaryMap B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) n h hh).endpoint a =
        some (((O.toLevelEvolution B).tail (levels n + 1)).defaultPath a h) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let h := levels (n + 1) - (levels n + 1)
  let hh : (levels n + 1) + h = levels (n + 1) :=
    Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))
  let F := O.strongBoundaryMap B S levels hs n h hh
  let P := (((O.toLevelEvolution B).tail (levels n + 1)).defaultPathFamily)
  have hactive : F.active a := (O.strongBoundaryMap_active B S levels hs n h hh a).2 ha
  have hm := O.defaultStrongTree_boundary_default_mem B levels hlevels n a ha
  have hr := (O.shiftedEdges B (levels n + 1)).root_node P a h
  have hanc := O.shifted_root_ancestor B (levels n + 1) h (P.node a h)
  rw [hr] at hanc
  cases hz : F.endpoint a with
  | none => exact False.elim (hactive hz)
  | some z =>
      have he := O.strongBoundaryMap_unique B S levels hs n h hh a z (P.node a h) hz hanc hm
      change F.endpoint a = some (P.node a h)
      rw [he]
      exact hz


/-- The selected evolution's default target is the endpoint of the original
first default edge followed by original defaults through the remaining gap. -/
theorem defaultStrongEvolution_default_target_index (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let p := (O.selectedSublevel S levels n).index i
    let a := ((O.toLevelEvolution B).tail (levels n)).target 0 p ((B (levels n)).defaultChild p)
    (O.selectedSublevel S levels (n + 1)).index (E.target n i ((E.safety n).defaultChild i)) =
      O.castLevel (strongGap_eq levels hlevels n)
        (((O.toLevelEvolution B).tail (levels n + 1)).defaultPath a (strongGap levels n)) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let p := (O.selectedSublevel S levels n).index i
  let v := (B (levels n)).defaultChild p
  let a := ((O.toLevelEvolution B).tail (levels n)).target 0 p v
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have ha : O.strongBoundary B S levels n a := ⟨i, v, rfl⟩
  have hf := O.defaultStrongTree_boundary_default B levels hlevels n a ha
  have hsidx := O.strongChildIndex_spec B S levels hs n h hh i v
  have he : O.strongChildIndex B S levels hs n h hh i v =
      (((O.toLevelEvolution B).tail (levels n + 1)).defaultPath a h) := by
    apply Option.some.inj
    exact hsidx.symm.trans hf
  change (O.selectedSublevel S levels (n + 1)).index (E.target n i ((E.safety n).defaultChild i)) = _
  rw [O.strongEvolution_defaultChild B S levels hs hlevels n i]
  change (O.selectedSublevel S levels (n + 1)).index
    (O.strongEvolutionTarget B S levels hs hlevels n i v) = _
  rw [O.strongEvolutionTarget_index B S levels hs hlevels n i v, he]


private theorem castLevel_enum {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    (O.enum t (O.castLevel he z)).2.1 = (O.enum s z).2.1 := by
  cases he
  rfl

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (h : Nat) :
    HEq (E₁.defaultPath a h) (E₂.defaultPath b h) := by
  cases he
  cases hab
  rfl

private theorem enum_node_heq {s t : Nat} (he : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    (O.enum s a).2.1 = (O.enum t b).2.1 := by
  cases he
  cases hab
  rfl

/-- Read a node of the selected evolution as the actual ambient tree node. -/
noncomputable def defaultStrongEvolutionNode (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card) : U :=
  (O.enum (levels n) ((O.selectedSublevel (O.defaultStrongVector B levels hlevels) levels n).index i)).2.1

/-- Its actual ambient node belongs to the corresponding strong-tree level. -/
theorem defaultStrongEvolutionNode_mem (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card) :
    O.defaultStrongEvolutionNode B levels hlevels n i ∈
      (O.defaultStrongTree B levels hlevels).sourceLevel n := by
  exact ⟨O.selectedSublevel_mem (O.defaultStrongVector B levels hlevels) levels n i,
    (O.enum (levels n) ((O.selectedSublevel (O.defaultStrongVector B levels hlevels) levels n).index i)).2.2⟩

/-- The selected evolution's default step is exactly the original default
path between the two selected levels, as an actual ambient node. -/
theorem defaultStrongEvolution_default_target_node (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let x := O.defaultStrongEvolutionNode B levels hlevels n i
    let hx := (O.defaultStrongEvolutionNode_mem B levels hlevels n i).2
    O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i ((E.safety n).defaultChild i)) =
      O.defaultNode B (levels n) x hx (levels (n + 1) - levels n) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := O.toLevelEvolution B
  let p := (O.selectedSublevel S levels n).index i
  let a := (F.tail (levels n)).target 0 p ((B (levels n)).defaultChild p)
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have hfirst : (F.tail (levels n)).defaultPath p 1 = a := by
    exact (F.tail (levels n)).defaultPath_step p 0
  have ht : (F.tail (levels n)).tail 1 = F.tail (levels n + 1) := F.tail_tail (levels n) 1
  have hsegment := defaultPath_evolution_heq ht ((F.tail (levels n)).defaultPath p 1) a (heq_of_eq hfirst) h
  have hcompose := (F.tail (levels n)).defaultPath_add p 1 h
  have hpath : HEq ((F.tail (levels n + 1)).defaultPath a h)
      ((F.tail (levels n)).defaultPath p (1 + h)) := hsegment.symm.trans (heq_of_eq hcompose.symm)
  have he : (levels n + 1) + h = levels n + (1 + h) := by omega
  have hsum : 1 + h = levels (n + 1) - levels n := by
    have hl : levels n < levels (n + 1) := hlevels (Nat.lt_succ_self n)
    dsimp [h, strongGap]
    omega
  have hidx := O.defaultStrongEvolution_default_target_index B levels hlevels n i
  change (O.enum (levels (n + 1)) ((O.selectedSublevel S levels (n + 1)).index
    (E.target n i ((E.safety n).defaultChild i)))).2.1 = _
  rw [hidx]
  change (O.enum (levels (n + 1)) (O.castLevel hh ((F.tail (levels n + 1)).defaultPath a h))).2.1 = _
  have hcast := O.castLevel_enum hh ((F.tail (levels n + 1)).defaultPath a h)
  have hn := O.enum_node_heq he ((F.tail (levels n + 1)).defaultPath a h)
    ((F.tail (levels n)).defaultPath p (1 + h)) hpath
  have hne := O.defaultNode_enum B (levels n) p (1 + h)
  have hfinal := hcast.trans (hn.trans hne.symm)
  rw [hsum] at hfinal
  exact hfinal


/-- For every finite coloring of ambient nodes, the selected evolution has
color-preserving default steps at every node. -/
theorem exists_color_stable_defaultStrongEvolution {κ : Type u} [Fintype κ] (colour : U → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      ∀ n (i : Fin (E.width n)),
        colour (O.defaultStrongEvolutionNode B levels hlevels (n + 1)
          (E.target n i ((E.safety n).defaultChild i))) =
        colour (O.defaultStrongEvolutionNode B levels hlevels n i) := by
  obtain ⟨levels, hlevels, hstable⟩ := O.exists_color_stable_defaultStrongTree B colour
  refine ⟨levels, hlevels, ?_⟩
  dsimp only
  intro n i
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let x := O.defaultStrongEvolutionNode B levels hlevels n i
  have hx := O.defaultStrongEvolutionNode_mem B levels hlevels n i
  have he := O.defaultStrongEvolution_default_target_node B levels hlevels n i
  have hc := hstable n x hx
  exact (congrArg colour he).trans hc

end OrderedForest
end BoringMilliken
