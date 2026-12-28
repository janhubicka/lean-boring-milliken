import BoringMilliken.StrongSuccessors
import BoringMilliken.DefaultInduced

/-! # Level evolution on synchronized strong subtrees

The selected levels inherit their ambient order and one-step ordered safety.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- The number of ambient levels skipped after the immediate-child boundary. -/
def strongGap (n : Nat) : Nat := levels (n + 1) - (levels n + 1)

/-- A selected gap ends exactly at the next selected level. -/
theorem strongGap_eq (hlevels : StrictMono levels) (n : Nat) :
    (levels n + 1) + strongGap levels n = levels (n + 1) :=
  Nat.add_sub_of_le (Nat.succ_le_of_lt (hlevels (Nat.lt_succ_self n)))

/-- Transport a level index along an equality of ambient levels. -/
def castLevel {s t : Nat} (he : s = t) (z : Fin (O.width s)) : Fin (O.width t) :=
  cast (congrArg (fun n => Fin (O.width n)) he) z

private theorem castLevel_lt {s t : Nat} (he : s = t) (x y : Fin (O.width s)) :
    O.castLevel he x < O.castLevel he y ↔ x < y := by
  cases he
  rfl

private theorem castLevel_selected {s t : Nat} (he : s = t) (z : Fin (O.width s))
    (hz : (O.enum s z).2.1 ∈ (S (O.enum s z).1).carrier) :
    (O.enum t (O.castLevel he z)).2.1 ∈ (S (O.enum t (O.castLevel he z)).1).carrier := by
  cases he
  exact hz

include B hs hlevels in
/-- The selected next-level index of the unique selected descendant of a
specified original immediate child. -/
noncomputable def strongEvolutionTarget (n : Nat)
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    Fin (O.selectedNodes S levels (n + 1)).card := by
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let z := O.strongChildIndex B S levels hs n h hh i v
  let z' := O.castLevel hh z
  have hz : z' ∈ O.selectedNodes S levels (n + 1) := by
    apply (O.selectedNodes_mem S levels (n + 1) z').2
    exact O.castLevel_selected S hh z (O.strongChildIndex_selected B S levels hs n h hh i v)
  exact Classical.choose ((OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels (n + 1)) z').2 hz)

theorem strongEvolutionTarget_index (n : Nat)
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    (O.selectedSublevel S levels (n + 1)).index (O.strongEvolutionTarget B S levels hs hlevels n i v) =
      O.castLevel (strongGap_eq levels hlevels n)
        (O.strongChildIndex B S levels hs n (strongGap levels n) (strongGap_eq levels hlevels n) i v) := by
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let z := O.strongChildIndex B S levels hs n h hh i v
  let z' := O.castLevel hh z
  have hz : z' ∈ O.selectedNodes S levels (n + 1) := by
    apply (O.selectedNodes_mem S levels (n + 1) z').2
    exact O.castLevel_selected S hh z (O.strongChildIndex_selected B S levels hs n h hh i v)
  have he := Classical.choose_spec ((OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels (n + 1)) z').2 hz)
  exact he

/-- These targets preserve the ambient left-to-right order across parents. -/
theorem strongEvolutionTarget_order (n : Nat)
    (i j : Fin (O.selectedNodes S levels n).card) (hij : i < j)
    (a : O.Child (levels n) ((O.selectedSublevel S levels n).index i))
    (b : O.Child (levels n) ((O.selectedSublevel S levels n).index j)) :
    O.strongEvolutionTarget B S levels hs hlevels n i a <
      O.strongEvolutionTarget B S levels hs hlevels n j b := by
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let E := (O.toLevelEvolution B).tail (levels n)
  let e := O.selectedSublevel S levels n
  have hp : e.index i < e.index j := (e.lt_iff i j).2 hij
  have hf : E.target 0 (e.index i) a < E.target 0 (e.index j) b := E.target_order 0 _ _ hp a b
  have hout : O.strongChildIndex B S levels hs n h hh i a <
      O.strongChildIndex B S levels hs n h hh j b := by
    apply EndpointMap.endpoint_order O (O.strongBoundaryMap B S levels hs n h hh) B
      (E.target 0 (e.index i) a) (E.target 0 (e.index j) b)
    · exact O.strongChildIndex_spec B S levels hs n h hh i a
    · exact O.strongChildIndex_spec B S levels hs n h hh j b
    · exact hf
  apply ((O.selectedSublevel S levels (n + 1)).lt_iff _ _).1
  rw [O.strongEvolutionTarget_index B S levels hs hlevels n i a,
      O.strongEvolutionTarget_index B S levels hs hlevels n j b]
  exact (O.castLevel_lt hh _ _).2 hout

include O B S levels hs hlevels in
/-- All selected levels with their induced safety form a level evolution.
Boringness comparison with ambient long maps uses the boundary hypotheses. -/
noncomputable def strongEvolution : LevelEvolution where
  width n := (O.selectedNodes S levels n).card
  child n i := O.Child (levels n) ((O.selectedSublevel S levels n).index i)
  target n i v := O.strongEvolutionTarget B S levels hs hlevels n i v
  target_order := O.strongEvolutionTarget_order B S levels hs hlevels
  safety n := ((O.toLevelEvolution B).tail (levels n)).gapSafety (O.selectedSublevel S levels n)


/-- At every selected level, boring prescriptions are exactly the ambient
first-edge prescriptions with all unselected nodes left unassigned. -/
theorem strongEvolution_boring_iff (n : Nat)
    (f : Prescription ((O.strongEvolution B S levels hs hlevels).child n)) :
    ((O.strongEvolution B S levels hs hlevels).safety n).boring f ↔
      (B (levels n)).boring (f.liftSublevel (O.selectedSublevel S levels n)) := by
  exact ((O.toLevelEvolution B).tail (levels n)).gapSafety_boring (O.selectedSublevel S levels n) f

/-- The selected evolution's child labels and the actual selected successor
nodes carry the same one-level boring prescriptions. -/
theorem strongEvolution_boring_iff_selected (n : Nat)
    (f : Prescription ((O.strongEvolution B S levels hs hlevels).child n)) :
    let h := strongGap levels n
    let hh := strongGap_eq levels hlevels n
    let φ := fun i => O.strongChildEquiv B S levels hs n h hh i
    ((O.strongEvolution B S levels hs hlevels).safety n).boring f ↔
      (O.strongChildSafety B S levels hs n h hh).boring (Prescription.mapChildren (fun i => φ i) f) := by
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let φ := fun i => O.strongChildEquiv B S levels hs n h hh i
  have hmap : Prescription.mapChildren (fun i => (φ i).symm)
      (Prescription.mapChildren (fun i => φ i) f) = f := by
    funext i
    change Option.map (fun x => (φ i).symm x) (Option.map (fun x => φ i x) (f i)) = f i
    cases hfi : f i with
    | none => rfl
    | some v =>
        change some ((φ i).symm (φ i v)) = some v
        exact congrArg some ((φ i).symm_apply_apply v)
  change (((O.toLevelEvolution B).tail (levels n)).gapSafety (O.selectedSublevel S levels n)).boring f ↔
    (((O.toLevelEvolution B).tail (levels n)).gapSafety (O.selectedSublevel S levels n)).boring
      (Prescription.mapChildren (fun i => (φ i).symm) (Prescription.mapChildren (fun i => φ i) f))
  exact (iff_of_eq (congrArg
    (fun p => (((O.toLevelEvolution B).tail (levels n)).gapSafety (O.selectedSublevel S levels n)).boring p)
    hmap)).symm

/-- The selected system's default child is the original default immediate
child; its target is the chosen selected descendant in that child cone. -/
theorem strongEvolution_defaultChild (n : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hlevels).width n)) :
    ((O.strongEvolution B S levels hs hlevels).safety n).defaultChild i =
      (B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i) := by
  exact ((O.toLevelEvolution B).tail (levels n)).gapSafety_defaultChild (O.selectedSublevel S levels n) i

end OrderedForest
end BoringMilliken
