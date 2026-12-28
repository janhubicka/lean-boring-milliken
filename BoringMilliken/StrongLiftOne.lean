import BoringMilliken.StrongEvolution

/-! # Lifting one selected-tree extension to the ambient tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq z (O.castLevel he z) := by
  cases he
  rfl

/-- A boring basic prescription on a synchronized strong-tree level lifts
to a boring ambient path family on exactly its selected domain, preserving
all prescribed endpoints, provided the boundary extension map is boring. -/
theorem strongEvolution_lift_one (n : Nat)
    (hbound : let h := strongGap levels n
      let hh := strongGap_eq levels hlevels n
      (O.strongBoundaryMap B S levels hs n h hh).Boring B)
    (f : Prescription ((O.strongEvolution B S levels hs hlevels).child n))
    (hf : ((O.strongEvolution B S levels hs hlevels).safety n).boring f) :
    let E := O.strongEvolution B S levels hs hlevels
    let F := (O.toLevelEvolution B).tail (levels n)
    let e := O.selectedSublevel S levels n
    let h := strongGap levels n
    let ambient := Prescription.liftSublevel (Child := O.Child (levels n)) e f
    ∃ P : F.PathFamily, P.Boring (fun a => ambient a ≠ none) (h + 1) ∧
      ∀ i v, f i = some v →
        HEq (P.node (e.index i) (h + 1))
          ((O.selectedSublevel S levels (n + 1)).index (E.target n i v)) := by
  let E := O.strongEvolution B S levels hs hlevels
  let F := (O.toLevelEvolution B).tail (levels n)
  let e := O.selectedSublevel S levels n
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  let φ := fun i => O.strongChildEquiv B S levels hs n h hh i
  let sf := Prescription.mapChildren (fun i => φ i) f
  let back := O.strongChildPullback B S levels hs n h hh sf
  have hback : back = f := by
    funext i
    change Option.map (fun x => (φ i).symm x) (Option.map (fun x => φ i x) (f i)) = f i
    cases hfi : f i with
    | none => rfl
    | some v =>
        change some ((φ i).symm (φ i v)) = some v
        exact congrArg some ((φ i).symm_apply_apply v)
  have hsf : (O.strongChildSafety B S levels hs n h hh).boring sf :=
    (O.strongEvolution_boring_iff_selected B S levels hs hlevels n f).1 hf
  obtain ⟨R, hR, hspec⟩ := O.strongChildSafety_gap_exists B S levels hs n h hh hbound
  let ambient := back.liftSublevel e
  let c := fun a => (F.safety 0).completedChild ambient a
  let P := F.graft c R
  have hP : P.Boring (fun a => ambient a ≠ none) (h + 1) := (hspec sf).1.2 hsf
  have hambient : ambient = Prescription.liftSublevel (Child := O.Child (levels n)) e f := congrArg (fun q => Prescription.liftSublevel (Child := O.Child (levels n)) e q) hback
  refine ⟨P, ?_, ?_⟩
  · exact (congrArg (fun q => P.Boring (fun a => q a ≠ none) (h + 1)) hambient) ▸ hP
  · intro i v hfv
    have hsfv : sf i = some (φ i v) := by
      change Option.map (fun x => φ i x) (f i) = _
      rw [hfv]
      rfl
    have hend := (hspec sf).2 i (φ i v) hsfv
    have hidx := O.strongEvolutionTarget_index B S levels hs hlevels n i v
    have hidx' : HEq (O.strongChildIndex B S levels hs n h hh i v)
        ((O.selectedSublevel S levels (n + 1)).index (E.target n i v)) :=
      (O.castLevel_heq hh _).trans (heq_of_eq hidx.symm)
    exact hend.trans hidx'

end OrderedForest
end BoringMilliken
