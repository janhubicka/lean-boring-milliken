import BoringMilliken.DefaultStrongReflect
import BoringMilliken.DefaultStrongLiftPaths

/-! # Ancestor comparison in a one-coordinate selected default tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem singletonLevel_node_injective {s : Nat} (p q : (singletonForest U).Level s)
    (h : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i, ⟨x, hx⟩⟩
  rcases q with ⟨j, ⟨y, hy⟩⟩
  have hij : i = j := Subsingleton.elim _ _
  subst j
  change x = y at h
  subst y
  rfl

/-- The selected-level enumeration names actual nodes injectively. -/
theorem defaultStrongEvolutionNode_injective (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) : Function.Injective (O.defaultStrongEvolutionNode B levels hlevels n) := by
  intro i j hij
  let S := O.defaultStrongVector B levels hlevels
  let e := O.selectedSublevel S levels n
  apply e.injective
  apply (O.enum (levels n)).injective
  apply singletonLevel_node_injective
  exact hij

/-- Decoding a selected node to an earlier selected level yields an ambient
ancestor of that node. -/
theorem defaultStrongEvolution_decoded_ancestor (levels : Nat → Nat) (hlevels : StrictMono levels)
    (m : Nat) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let D := O.strongEvolutionParentEdges B S levels hs hlevels
    ∀ h (j : Fin (E.width (m + h))),
      O.defaultStrongEvolutionNode B levels hlevels m ((D.tail m).root h j) ≤
        O.defaultStrongEvolutionNode B levels hlevels (m + h) j := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  dsimp only
  intro h
  induction h with
  | zero =>
      intro j
      exact le_rfl
  | succ h ih =>
      intro j
      let p := D.parent (m + h) j
      have hp := ih p
      have hn := O.defaultStrongEvolution_target_above B levels hlevels (m + h) p (D.child (m + h) j)
      have ht := D.target_eq (m + h) j
      have hn' : O.defaultStrongEvolutionNode B levels hlevels (m + h) p ≤
          O.defaultStrongEvolutionNode B levels hlevels (m + h + 1) j :=
        (congrArg (O.defaultStrongEvolutionNode B levels hlevels (m + h + 1)) ht) ▸ hn
      exact hp.trans hn'

/-- Selected decoding is equivalent to ancestry of the corresponding
ambient nodes. -/
theorem defaultStrongEvolution_extends_iff_ancestor (levels : Nat → Nat) (hlevels : StrictMono levels)
    (m h : Nat)
    (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels m).card)
    (j : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels (m + h)).card) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let D := O.strongEvolutionParentEdges B S levels hs hlevels
    (D.tail m).root h j = i ↔
      O.defaultStrongEvolutionNode B levels hlevels m i ≤
        O.defaultStrongEvolutionNode B levels hlevels (m + h) j := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let p := (D.tail m).root h j
  have hp := O.defaultStrongEvolution_decoded_ancestor B levels hlevels m h j
  change O.defaultStrongEvolutionNode B levels hlevels m p ≤
    O.defaultStrongEvolutionNode B levels hlevels (m + h) j at hp
  constructor
  · intro he
    exact (congrArg (O.defaultStrongEvolutionNode B levels hlevels m) he) ▸ hp
  · intro hi
    have hiLevel := (O.defaultStrongEvolutionNode_mem B levels hlevels m i).2
    have hpLevel := (O.defaultStrongEvolutionNode_mem B levels hlevels m p).2
    have hn : O.defaultStrongEvolutionNode B levels hlevels m p =
        O.defaultStrongEvolutionNode B levels hlevels m i :=
      U.eq_of_common_descendant_of_level_eq hp hi (hpLevel.trans hiLevel.symm)
    exact O.defaultStrongEvolutionNode_injective B levels hlevels m hn

end OrderedForest
end BoringMilliken
