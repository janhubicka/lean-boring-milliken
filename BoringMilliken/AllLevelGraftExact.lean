import BoringMilliken.AllLevelGraftGeometry

/-! # Exact selected levels of the all-cone graft

The graft's selected nodes are compared by their original ambient indices
with the selected nodes of the input product of cones.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (R : ∀ i, StrongSubtree (O.allLevelCones n i))
  (levels : Nat → Nat) (hr : ∀ i, (R i).levels = levels) (hl : StrictMono levels)
  (hR : (O.allLevelConeModel B n).ordered.BoringStrongProduct
    (O.allLevelConeModel B n).boringSystem R levels hr hl)

private theorem enum_mem_heq (S : ∀ i, StrongSubtree (T i)) {s t : Nat} (h : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    ((O.enum s a).2.1 ∈ (S (O.enum s a).1).carrier ↔
      (O.enum t b).2.1 ∈ (S (O.enum t b).1).carrier) := by
  cases h
  cases hab
  rfl

private theorem apply_heq {α β β' : Type} (hb : β = β') {f : α → β} {g : α → β'}
    (h : HEq f g) (x : α) : HEq (f x) (g x) := by
  cases hb
  cases h
  rfl

private theorem strongAmbientRootTuple_surjective (S : ∀ i, StrongSubtree (T i))
    (levs : Nat → Nat) (hs : ∀ i, (S i).levels = levs) (hlevs : StrictMono levs)
    (z : Fin (O.width (levs 0))) (hz : z ∈ O.selectedNodes S levs 0) :
    ∃ a : Fin (O.width 0), O.strongAmbientRootTuple B S levs hs hlevs a = z := by
  obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levs 0) z).2 hz
  change (O.selectedSublevel S levs 0).index j = z at hj
  let roots := O.strongRootToAmbient S levs hs B hlevs
  refine ⟨roots j, ?_⟩
  change (O.selectedSublevel S levs 0).index (roots.symm (roots j)) = z
  exact (congrArg (O.selectedSublevel S levs 0).index (roots.symm_apply_apply j)).trans hj

/-- With an empty protected prefix, the graft and cone product have the
same chosen roots. -/
theorem allConePathGraft_firstLevel_zero
    (R₀ : ∀ i, StrongSubtree (O.allLevelCones 0 i)) (hr₀ : ∀ i, (R₀ i).levels = levels)
    (hR₀ : (O.allLevelConeModel B 0).ordered.BoringStrongProduct
      (O.allLevelConeModel B 0).boringSystem R₀ levels hr₀ hl) :
    O.allConeGraftSelectedCorrespondence B 0 R₀ levels hr₀ hl hR₀ 0 := by
  let levs := ProtectedInitialLevels.levels 0 levels
  let G := O.allConePathGraft B 0 R₀ levels hr₀ hl hR₀
  let hG := O.allConePathGraft_levels B 0 R₀ levels hr₀ hl hR₀
  let A := O.allLevelConeModel B 0
  let root := O.allConeOriginalRootTuple B 0 R₀ levels hr₀ hl hR₀
  let P := O.allConeOriginalBoundaryPaths B 0 R₀ levels hr₀ hl
  have hg := O.strongRootProduct_toRoot_heq B G levs hG
    (ProtectedInitialLevels.levels_strictMono 0 levels hl)
  have hp := O.selectedForestPaths_rootProduct B levs
    (ProtectedInitialLevels.levels_strictMono 0 levels hl) (O.protectedGraftRoot B 0 levels root)
    (O.protectedGraftPaths B 0 levels root P)
  have hp' : strongRootProduct G levs hG = (O.protectedGraftRoot B 0 levels root).1 := hp
  have hg' := (heq_of_eq (congrArg (O.productToRoot B) hp')).symm.trans hg
  have hz := O.protectedGraftRoot_zero_tuple B levels root
  have ho : HEq root.1 (A.ordered.strongAmbientRootTuple A.boringSystem R₀ levels hr₀ hl) := by
    apply Function.hfunext rfl
    intro a b hab
    cases hab
    exact (O.allConeOriginalRootTuple_index B 0 R₀ levels hr₀ hl hR₀ a).trans
      (heq_of_eq (O.allConeStrongAmbientRootTuple_index B 0 R₀ levels hr₀ hl a).symm)
  have hall : HEq (O.strongAmbientRootTuple B G levs hG
      (ProtectedInitialLevels.levels_strictMono 0 levels hl))
      (A.ordered.strongAmbientRootTuple A.boringSystem R₀ levels hr₀ hl) := hg'.symm.trans (hz.trans ho)
  have hcod : Fin (O.width (levs 0)) = Fin (A.ordered.width (levels 0)) := by
    simp [levs, ProtectedInitialLevels.levels, A, allLevelConeModel, fullTailSelection,
      LevelEvolution.FreeConeSelection.ForestModel.ordered]
  have hmatch (a : Fin (O.width 0)) := apply_heq hcod hall a
  unfold allConeGraftSelectedCorrespondence
  change ∀ (a : Fin (O.width (levs 0))) (b : Fin (A.ordered.width (levels 0))), HEq a b →
    (a ∈ O.selectedNodes G levs 0 ↔ b ∈ A.ordered.selectedNodes R₀ levels 0)
  intro a b hab
  constructor
  · intro ha
    obtain ⟨t, ht⟩ := O.strongAmbientRootTuple_surjective B G levs hG
      (ProtectedInitialLevels.levels_strictMono 0 levels hl) a ha
    have hb : b = A.ordered.strongAmbientRootTuple A.boringSystem R₀ levels hr₀ hl t :=
      eq_of_heq (hab.symm.trans ((heq_of_eq ht.symm).trans (hmatch t)))
    rw [hb]
    exact A.ordered.strongAmbientRootTuple_mem A.boringSystem R₀ levels hr₀ hl t
  · intro hb
    obtain ⟨t, ht⟩ := A.ordered.strongAmbientRootTuple_surjective A.boringSystem R₀ levels hr₀ hl b hb
    have ha : a = O.strongAmbientRootTuple B G levs hG (ProtectedInitialLevels.levels_strictMono 0 levels hl) t :=
      eq_of_heq (hab.trans ((heq_of_eq ht.symm).trans (hmatch t).symm))
    rw [ha]
    exact O.strongAmbientRootTuple_mem B G levs hG (ProtectedInitialLevels.levels_strictMono 0 levels hl) t

/-- When the protected prefix is nonempty, its crossing boundary gives
exactly the chosen cone roots. -/
theorem allConePathGraft_firstLevel_pos (hn : 0 < n) :
    O.allConeGraftSelectedCorrespondence B n R levels hr hl hR n := by
  let levs := ProtectedInitialLevels.levels n levels
  let G := O.allConePathGraft B n R levels hr hl hR
  let hG := O.allConePathGraft_levels B n R levels hr hl hR
  let A := O.allLevelConeModel B n
  let m := n - 1
  have hm : m + 1 = n := by omega
  let gap := strongGap levs m
  let hh := strongGap_eq levs (ProtectedInitialLevels.levels_strictMono n levels hl) m
  let E := O.strongBoundaryMap B G levs hG m gap hh
  have hlevel : levs n = (levs m + 1) + gap := by
    rw [hh, hm]
  have hsource : levs m + 1 = n := ProtectedInitialLevels.cross_source n levels m hm
  unfold allConeGraftSelectedCorrespondence
  change ∀ (a : Fin (O.width (levs n))) (b : Fin (A.ordered.width (levels (n - n)))), HEq a b →
    (a ∈ O.selectedNodes G levs n ↔ b ∈ A.ordered.selectedNodes R levels (n - n))
  rw [Nat.sub_self]
  intro a b hab
  constructor
  · intro ha
    let z := castIndex (O.toLevelEvolution B) hlevel a
    have hza : HEq z a := castIndex_heq (O.toLevelEvolution B) hlevel a
    have hzmem : (O.enum ((levs m + 1) + gap) z).2.1 ∈
        (G (O.enum ((levs m + 1) + gap) z).1).carrier :=
      (O.enum_mem_heq G hlevel a z hza.symm).1 ((O.selectedNodes_mem G levs n a).1 ha)
    obtain ⟨t, ht⟩ := O.selectedLevel_succ_boundary_endpoint B G levs hG m gap hh z hzmem
    let r := castIndex (O.toLevelEvolution B) hsource t
    have htr : HEq t r := (castIndex_heq (O.toLevelEvolution B) hsource t).symm
    obtain ⟨w, hw, hwr⟩ := O.allConePathGraft_cross_endpoint B n R levels hr hl hR m hm t r htr
    have hwz : w = z := Option.some.inj (hw.symm.trans ht)
    have hzr : HEq z (A.ordered.strongRootIndex R levels hr r) := (heq_of_eq hwz.symm).trans hwr
    have hbr : b = A.ordered.strongRootIndex R levels hr r :=
      eq_of_heq (hab.symm.trans (hza.symm.trans hzr))
    rw [A.ordered.selectedNodes_zero_eq_roots R levels hr]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hbr.symm⟩
  · intro hb
    rw [A.ordered.selectedNodes_zero_eq_roots R levels hr] at hb
    obtain ⟨r, _, hroot⟩ := Finset.mem_image.mp hb
    let t := castIndex (O.toLevelEvolution B) hsource.symm r
    have htr : HEq t r := castIndex_heq (O.toLevelEvolution B) hsource.symm r
    obtain ⟨z, hz, hzr⟩ := O.allConePathGraft_cross_endpoint B n R levels hr hl hR m hm t r htr
    have hzmem := O.strongBoundaryMap_selected B G levs hG m gap hh t z hz
    have hza : HEq z a := hzr.trans ((heq_of_eq hroot).trans hab.symm)
    apply (O.selectedNodes_mem G levs n a).2
    exact (O.enum_mem_heq G hlevel a z hza.symm).2 hzmem

/-- Agreement at one selected level propagates through the next boundary. -/
theorem allConePathGraft_nextLevel (m : Nat) (hm : n ≤ m)
    (hcorr : O.allConeGraftSelectedCorrespondence B n R levels hr hl hR m) :
    O.allConeGraftSelectedCorrespondence B n R levels hr hl hR (m + 1) := by
  let levs := ProtectedInitialLevels.levels n levels
  let G := O.allConePathGraft B n R levels hr hl hR
  let hG := O.allConePathGraft_levels B n R levels hr hl hR
  let A := O.allLevelConeModel B n
  let j := m - n
  let gapG := strongGap levs m
  let gapA := strongGap levels j
  let hgapG := strongGap_eq levs (ProtectedInitialLevels.levels_strictMono n levels hl) m
  let hgapA := strongGap_eq levels hl j
  let mapG := O.strongBoundaryMap B G levs hG m gapG hgapG
  let mapA := A.ordered.strongBoundaryMap A.boringSystem R levels hr j gapA hgapA
  have hj : (m + 1) - n = j + 1 := by dsimp [j]; omega
  have hdestG : levs (m + 1) = (levs m + 1) + gapG := hgapG.symm
  have hdestA : levels ((m + 1) - n) = (levels j + 1) + gapA := by rw [hj]; exact hgapA.symm
  have hsource : levs m + 1 = n + (levels j + 1) := ProtectedInitialLevels.tail_source n levels m hm
  unfold allConeGraftSelectedCorrespondence
  change ∀ (a : Fin (O.width (levs (m + 1))))
    (b : Fin (A.ordered.width (levels ((m + 1) - n)))), HEq a b →
    (a ∈ O.selectedNodes G levs (m + 1) ↔ b ∈ A.ordered.selectedNodes R levels ((m + 1) - n))
  intro a b hab
  let zG := castIndex (O.toLevelEvolution B) hdestG a
  let zA := castIndex (A.ordered.toLevelEvolution A.boringSystem) hdestA b
  have hzGa : HEq zG a := castIndex_heq (O.toLevelEvolution B) hdestG a
  have hzAb : HEq zA b := castIndex_heq (A.ordered.toLevelEvolution A.boringSystem) hdestA b
  have hzGA : HEq zG zA := hzGa.trans (hab.trans hzAb.symm)
  constructor
  · intro ha
    have hzGmem : (O.enum ((levs m + 1) + gapG) zG).2.1 ∈
        (G (O.enum ((levs m + 1) + gapG) zG).1).carrier :=
      (O.enum_mem_heq G hdestG a zG hzGa.symm).1 ((O.selectedNodes_mem G levs (m + 1) a).1 ha)
    obtain ⟨tG, htG⟩ := O.selectedLevel_succ_boundary_endpoint B G levs hG m gapG hgapG zG hzGmem
    let tA := castIndex (O.toLevelEvolution B) hsource tG
    have htGA : HEq tG tA := (castIndex_heq (O.toLevelEvolution B) hsource tG).symm
    have hactiveG : mapG.active tG := by intro hnone; rw [htG] at hnone; cases hnone
    have hbG := (O.strongBoundaryMap_active B G levs hG m gapG hgapG tG).1 hactiveG
    have hbA := (O.allConePathGraft_boundary_iff B n R levels hr hl hR m hm hcorr tG tA htGA).1 hbG
    have hactiveA := (A.ordered.strongBoundaryMap_active A.boringSystem R levels hr j gapA hgapA tA).2 hbA
    cases htA : mapA.endpoint tA with
    | none => exact False.elim (hactiveA htA)
    | some wA =>
        obtain ⟨wG, hwG, hwGA⟩ := O.allConePathGraft_tail_endpoint B n R levels hr hl hR
          m hm tG tA htGA wA htA hbG
        have hwz : wG = zG := Option.some.inj (hwG.symm.trans htG)
        have hzAw : zA = wA := eq_of_heq (hzGA.symm.trans ((heq_of_eq hwz.symm).trans hwGA))
        have hwmem := A.ordered.strongBoundaryMap_selected A.boringSystem R levels hr j gapA hgapA tA wA htA
        apply (A.ordered.selectedNodes_mem R levels ((m + 1) - n) b).2
        apply (A.ordered.enum_mem_heq R hdestA b zA hzAb.symm).2
        exact hzAw.symm ▸ hwmem
  · intro hb
    have hzAmem : (A.ordered.enum ((levels j + 1) + gapA) zA).2.1 ∈
        (R (A.ordered.enum ((levels j + 1) + gapA) zA).1).carrier :=
      (A.ordered.enum_mem_heq R hdestA b zA hzAb.symm).1
        ((A.ordered.selectedNodes_mem R levels ((m + 1) - n) b).1 hb)
    obtain ⟨tA, htA⟩ := A.ordered.selectedLevel_succ_boundary_endpoint A.boringSystem R levels hr j gapA hgapA zA hzAmem
    let tG := castIndex (O.toLevelEvolution B) hsource.symm tA
    have htGA : HEq tG tA := castIndex_heq (O.toLevelEvolution B) hsource.symm tA
    have hactiveA : mapA.active tA := by intro hnone; rw [htA] at hnone; cases hnone
    have hbA := (A.ordered.strongBoundaryMap_active A.boringSystem R levels hr j gapA hgapA tA).1 hactiveA
    have hbG := (O.allConePathGraft_boundary_iff B n R levels hr hl hR m hm hcorr tG tA htGA).2 hbA
    obtain ⟨wG, hwG, hwGA⟩ := O.allConePathGraft_tail_endpoint B n R levels hr hl hR
      m hm tG tA htGA zA htA hbG
    have hzw : zG = wG := eq_of_heq (hzGA.trans hwGA.symm)
    have hwmem := O.strongBoundaryMap_selected B G levs hG m gapG hgapG tG wG hwG
    apply (O.selectedNodes_mem G levs (m + 1) a).2
    apply (O.enum_mem_heq G hdestG a zG hzGa.symm).2
    exact hzw.symm ▸ hwmem

/-- Every selected tail level of the ambient graft agrees exactly with the
corresponding selected level of the input product of cones. -/
theorem allConePathGraft_selectedLevels :
    ∀ j, O.allConeGraftSelectedCorrespondence B n R levels hr hl hR (n + j) := by
  intro j
  induction j with
  | zero =>
      by_cases hn : n = 0
      · subst n
        simpa using O.allConePathGraft_firstLevel_zero B levels hl R hr hR
      · have hn' : 0 < n := by omega
        simpa using O.allConePathGraft_firstLevel_pos B n R levels hr hl hR hn'
  | succ j ih =>
      simpa only [Nat.add_succ] using
        O.allConePathGraft_nextLevel B n R levels hr hl hR (n + j) (by omega) ih

/-- At every height above the protected level, the ambient graft has exactly
the nodes of the original all-cone strong product. -/
theorem allConePathGraft_tail_carrier_iff (k : Nat) (a : Fin (O.width (n + k))) :
    (O.enum (n + k) a).2.1 ∈
      (O.allConePathGraft B n R levels hr hl hR (O.enum (n + k) a).1).carrier ↔
    ((O.allLevelConeModel B n).enum k a).2.1 ∈
      (R ((O.allLevelConeModel B n).enum k a).1).carrier := by
  let levs := ProtectedInitialLevels.levels n levels
  let G := O.allConePathGraft B n R levels hr hl hR
  let hG := O.allConePathGraft_levels B n R levels hr hl hR
  let A := O.allLevelConeModel B n
  by_cases h : ∃ j, levels j = k
  · obtain ⟨j, rfl⟩ := h
    have hlev : levs (n + j) = n + levels j := ProtectedInitialLevels.levels_tail n levels j
    let b := castIndex (O.toLevelEvolution B) hlev.symm a
    have hba : HEq b a := castIndex_heq (O.toLevelEvolution B) hlev.symm a
    have hc := O.allConePathGraft_selectedLevels B n R levels hr hl hR j
    unfold allConeGraftSelectedCorrespondence at hc
    change ∀ (x : Fin (O.width (levs (n + j)))) (y : Fin (A.ordered.width (levels ((n + j) - n)))),
      HEq x y → (x ∈ O.selectedNodes G levs (n + j) ↔ y ∈ A.ordered.selectedNodes R levels ((n + j) - n)) at hc
    have hsub : (n + j) - n = j := by omega
    rw [hsub] at hc
    exact (O.enum_mem_heq G hlev b a hba).symm.trans
      ((O.selectedNodes_mem G levs (n + j) b).symm.trans
        ((hc b a hba).trans (A.ordered.selectedNodes_mem R levels j a)))
  · constructor
    · intro hg
      let x := O.enum (n + k) a
      obtain ⟨m, hm⟩ := (G x.1).carrier_levels x.2.1 hg
      have hkm : n + k = levs m := x.2.2.symm.trans (hm.trans (congrFun (hG x.1) m))
      have hmn : n ≤ m := by
        by_contra hmn
        have he := ProtectedInitialLevels.levels_before n levels (show m < n by omega)
        change levs m = m at he
        omega
      have he : n + (m - n) = m := by omega
      have htail := ProtectedInitialLevels.levels_tail n levels (m - n)
      rw [he] at htail
      change levs m = n + levels (m - n) at htail
      have hk : levels (m - n) = k := by omega
      exact False.elim (h ⟨m - n, hk⟩)
    · intro hx
      let x := A.enum k a
      obtain ⟨j, hj⟩ := (R x.1).carrier_levels x.2.1 hx
      have hk : levels j = k := (hj.trans (congrFun (hr x.1) j)).symm.trans x.2.2
      exact False.elim (h ⟨j, hk⟩)

end OrderedForest
end BoringMilliken
