import BoringMilliken.NodeBoringIndex

/-! # Completing a selected-tree lift on the ambient source level -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- A full boring selected path family lifts and then safely completes to a
full boring ambient path family, retaining every selected endpoint. -/
theorem defaultStrongEvolution_fullLift (levels : Nat → Nat) (hlevels : StrictMono levels)
    (s : Nat)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail s).PathFamily)
    (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    let S := O.defaultStrongVector B levels hlevels
    let F := (O.toLevelEvolution B).tail (levels s)
    let e := O.selectedSublevel S levels s
    ∃ P : F.PathFamily, P.Boring (fun _ => True) (strongOffset levels s h) ∧
      ∀ i, HEq (P.node (e.index i) (strongOffset levels s h))
        ((O.selectedSublevel S levels (s + h)).index (Q.node i h)) := by
  let S := O.defaultStrongVector B levels hlevels
  let F := (O.toLevelEvolution B).tail (levels s)
  let e := O.selectedSublevel S levels s
  let A : Fin (F.width 0) → Prop := fun a => ∃ i, True ∧ e.index i = a
  obtain ⟨P, hP, hend⟩ := O.defaultStrongEvolution_lift_paths B levels hlevels s Q (fun _ => True) h hQ
  let P' := F.completedPaths (P.induced A)
  have hP' : P'.Boring (fun _ => True) (strongOffset levels s h) :=
    P.completed_selection_boring A (fun _ => True) (strongOffset levels s h) hP
  refine ⟨P', hP', ?_⟩
  intro i
  have ha : A (e.index i) := ⟨i, trivial, rfl⟩
  have he := P.completion_agrees A (e.index i) ha (strongOffset levels s h)
    (strongOffset levels s h) (Nat.le_refl _)
  exact (heq_of_eq he).trans (hend i trivial)


private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq z (O.castLevel he z) := by
  cases he
  rfl

/-- Precompose a lifted selected path family with the preceding boring
boundary map and safely complete it on the entire ambient source level.
For every selected parent and every one of its ambient immediate children,
the resulting ambient endpoint is the selected path's endpoint. -/
theorem defaultStrongEvolution_fullLift_from_boundary (levels : Nat → Nat) (hlevels : StrictMono levels)
    (m : Nat)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail (m + 1)).PathFamily)
    (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let F := (O.toLevelEvolution B).tail (levels m + 1)
    let e := O.selectedSublevel S levels m
    let gap := strongGap levels m
    let off := strongOffset levels (m + 1) h
    ∃ P : F.PathFamily, P.Boring (fun _ => True) (gap + off) ∧
      ∀ (i : Fin ((O.strongEvolution B S levels hs hlevels).width m))
        (v : (O.strongEvolution B S levels hs hlevels).child m i),
        HEq (P.node (((O.toLevelEvolution B).tail (levels m)).target 0 (e.index i) v) (gap + off))
          ((O.selectedSublevel S levels (m + 1 + h)).index (Q.node (E.target m i v) h)) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := (O.toLevelEvolution B).tail (levels m + 1)
  let e := O.selectedSublevel S levels m
  let gap := strongGap levels m
  let hh := strongGap_eq levels hlevels m
  let off := strongOffset levels (m + 1) h
  let M := O.strongBoundaryMap B S levels hs m gap hh
  let P₀ := M.paths B
  have hP₀ : P₀.Boring M.active gap := O.defaultStrongTree_boundary_boring B levels hlevels m
  obtain ⟨Q₀, hQ₀, hQend⟩ := O.defaultStrongEvolution_fullLift B levels hlevels (m + 1) Q h hQ
  let G := O.toLevelEvolution B
  have he : F.tail gap = G.tail (levels (m + 1)) :=
    (G.tail_tail (levels m + 1) gap).trans (congrArg G.tail hh)
  let R : (F.tail gap).PathFamily := he.symm ▸ Q₀
  have hR : R.Boring (fun _ => True) off := transport_path_boring_full he Q₀ off hQ₀
  obtain ⟨P₁, hP₁, hP₁end⟩ := F.compose_paths P₀ gap R M.active (fun _ => True) off hP₀ hR
  have hcomp : F.compDomain P₀ gap M.active (fun _ => True) = M.active := by
    funext a
    apply propext
    simp [LevelEvolution.compDomain]
  have hP₁' : P₁.Boring M.active (gap + off) := by
    rw [← hcomp]
    exact hP₁
  let P := F.completedPaths (P₁.induced M.active)
  have hP : P.Boring (fun _ => True) (gap + off) :=
    P₁.completed_selection_boring M.active (fun _ => True) (gap + off) hP₁'
  refine ⟨P, hP, ?_⟩
  intro i v
  let a := (G.tail (levels m)).target 0 (e.index i) v
  let z := O.strongChildIndex B S levels hs m gap hh i v
  have hMz : M.endpoint a = some z := O.strongChildIndex_spec B S levels hs m gap hh i v
  have ha : M.active a := by intro hn; rw [hMz] at hn; cases hn
  have hmid := M.paths_agree B a z hMz
  have hidx := O.strongEvolutionTarget_index B S levels hs hlevels m i v
  have hmid' : HEq (P₀.node a gap) ((O.selectedSublevel S levels (m + 1)).index (E.target m i v)) :=
    (heq_of_eq hmid).trans ((O.castLevel_heq hh z).trans (heq_of_eq hidx.symm))
  have hcompend := hP₁end a ⟨ha, trivial⟩
  have hcomplete := P₁.completion_agrees M.active a ha (gap + off) (gap + off) (Nat.le_refl _)
  have htransport := transport_path_node he Q₀ (P₀.node a gap)
    ((O.selectedSublevel S levels (m + 1)).index (E.target m i v)) hmid' off
  have hselected := hQend (E.target m i v)
  exact (heq_of_eq hcomplete).trans ((heq_of_eq hcompend).trans (htransport.trans hselected))

end OrderedForest
end BoringMilliken
