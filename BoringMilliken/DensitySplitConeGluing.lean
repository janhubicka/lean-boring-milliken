import BoringMilliken.DensityConeGluing
import BoringMilliken.DensitySplitConeMeasure
import Milliken.GeneralTree.Vector

/-! # The synchronized gluing observation for the density induction -/

namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
  (S : StrongVectorSubtree (splitConeForest T j x))

/-- Undo the finite enumeration of the tagged successor cones. -/
noncomputable def splitSubtrees :
    ∀ a : SplitChild T j x, StrongSubtree (rootedCone (T a.1) a.2.val) :=
  Equiv.piCongrLeft (fun a : SplitChild T j x => StrongSubtree (rootedCone (T a.1) a.2.val))
    (splitEnum T j x) S.coordinate

theorem splitSubtrees_enum (q : Fin (Fintype.card (SplitChild T j x))) :
    splitSubtrees T j x S (splitEnum T j x q) = S.coordinate q := by
  exact Equiv.piCongrLeft_apply_apply
    (fun a : SplitChild T j x => StrongSubtree (rootedCone (T a.1) a.2.val))
    (splitEnum T j x) S.coordinate q

theorem splitSubtrees_sync (a : SplitChild T j x) :
    (splitSubtrees T j x S a).levels = S.levels := by
  obtain ⟨q,rfl⟩ := (splitEnum T j x).surjective a
  exact (congrArg StrongSubtree.levels (splitSubtrees_enum T j x S q)).trans (S.synchronized q)

/-- Prepending the root tuple to the strong subtrees of all successor
cones produces a synchronized strong forest on the original trees. -/
noncomputable def glueSplitForest (hd : 0 < d) : StrongVectorSubtree T where
  coordinate i := gluedStrongTree (T i) (x i)
    (fun a => splitSubtrees T j x S ⟨i,a⟩) S.levels
    (fun a => splitSubtrees_sync T j x S ⟨i,a⟩) S.levels_strictMono
  levels := gluedLevels j S.levels
  levels_strictMono := gluedLevels_strict S.levels_strictMono
  synchronized _ := rfl
  dimension_pos := hd

theorem glueSplitForest_root (hd : 0 < d) (i : Fin d) :
    ((glueSplitForest T j x S hd).coordinate i).sourceLevel 0 = {(x i).val} := by
  exact gluedStrongTree_sourceLevel (T i) (x i) (fun a => splitSubtrees T j x S ⟨i,a⟩) S.levels (fun a => splitSubtrees_sync T j x S ⟨i,a⟩) S.levels_strictMono 0

/-- The good-event condition for a strong product at one selected level. -/
def StrongLevelGood {d' : ℕ} {U : Forest d'} (S' : StrongVectorSubtree U)
    (k : ℕ) (D : Finset (U.ProductLevel (S'.levels k))) : Prop :=
  ∀ z : U.ProductLevel (S'.levels k),
    (∀ i, (z i).val ∈ (S'.coordinate i).sourceLevel k) → z ∈ D

/-- Reindexing a tuple chosen in each particular cone gives the original
array of the same ambient nodes. -/
theorem splitArray_of_coneNodes (k : ℕ)
    (v : ∀ i : Fin d, ∀ a : ForestChild T j x i, NodeLevel (rootedCone (T i) a.val) k) :
    splitArray T j x k (fun q => v (splitEnum T j x q).1 (splitEnum T j x q).2) =
      fun i a => ⟨rootedConeMap (T i) a.val (v i a).val,
        (rootedConeMap_level (T i) a.val (v i a).val).trans
          (congrArg (fun n => j+1+n) (v i a).property)⟩ := by
  let R (a : SplitChild T j x) : NodeLevel (T a.1) (j+1+k) :=
    ⟨rootedConeMap (T a.1) a.2.val (v a.1 a.2).val,
      (rootedConeMap_level (T a.1) a.2.val (v a.1 a.2).val).trans
        (congrArg (fun n => j+1+n) (v a.1 a.2).property)⟩
  let e := Equiv.piCongrLeft (fun a : SplitChild T j x => NodeLevel (T a.1) (j+1+k))
    (splitEnum T j x)
  have he : e.symm R = fun q => R (splitEnum T j x q) := by
    funext q
    exact Equiv.piCongrLeft_symm_apply _ _ R q
  change Equiv.piCurry (fun i (_ : ForestChild T j x i) => NodeLevel (T i) (j+1+k)) (e (fun q => R (splitEnum T j x q))) = Equiv.piCurry (fun i (_ : ForestChild T j x i) => NodeLevel (T i) (j+1+k)) R
  rw [← he, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Every mixed tuple in a glued successor frontier has a simultaneous
completion in the split forest. Hence goodness on the split forest
implies goodness on the original glued strong forest. -/
theorem glueSplitForest_good (hd : 0 < d) (k : ℕ)
    (D : Finset (T.ProductLevel (j+1+S.levels k)))
    (hgood : StrongLevelGood S k (splitDenseEvent T j x (S.levels k) D)) :
    StrongLevelGood (glueSplitForest T j x S hd) (k+1) D := by
  classical
  intro t ht
  have hw (i : Fin d) : ∃ (a : ForestChild T j x i) (v : rootedCone (T i) a.val),
      v ∈ (splitSubtrees T j x S ⟨i,a⟩).sourceLevel k ∧
        rootedConeMap (T i) a.val v = (t i).val := by
    have hh := ht i
    change (t i).val ∈ (gluedStrongTree (T i) (x i)
      (fun a => splitSubtrees T j x S ⟨i,a⟩) S.levels
      (fun a => splitSubtrees_sync T j x S ⟨i,a⟩) S.levels_strictMono).sourceLevel (k+1) at hh
    rw [gluedStrongTree_sourceLevel] at hh
    exact hh
  choose a v hv hval using hw
  have hnonempty (i : Fin d) (c : ForestChild T j x i) :
      ∃ w : NodeLevel (rootedCone (T i) c.val) (S.levels k),
        w.val ∈ (splitSubtrees T j x S ⟨i,c⟩).sourceLevel k := by
    obtain ⟨r,hr⟩ := (splitSubtrees T j x S ⟨i,c⟩).sourceLevel_nonempty k
    exact ⟨⟨r,hr.2.trans (congrFun (splitSubtrees_sync T j x S ⟨i,c⟩) k)⟩,hr⟩
  let r (i : Fin d) (c : ForestChild T j x i) : NodeLevel (rootedCone (T i) c.val) (S.levels k) :=
    Function.update (fun c => Classical.choose (hnonempty i c)) (a i)
      ⟨v i,(hv i).2.trans (congrFun (splitSubtrees_sync T j x S ⟨i,a i⟩) k)⟩ c
  have hr (i : Fin d) (c : ForestChild T j x i) :
      (r i c).val ∈ (splitSubtrees T j x S ⟨i,c⟩).sourceLevel k := by
    by_cases h : c = a i
    · subst c
      simpa [r] using hv i
    · simp only [r,Function.update_of_ne h]
      exact Classical.choose_spec (hnonempty i c)
  let z : (splitConeForest T j x).ProductLevel (S.levels k) :=
    fun q => r (splitEnum T j x q).1 (splitEnum T j x q).2
  have hz (q : Fin (Fintype.card (SplitChild T j x))) :
      (z q).val ∈ (S.coordinate q).sourceLevel k := by
    have h := hr (splitEnum T j x q).1 (splitEnum T j x q).2
    change (z q).val ∈ (splitSubtrees T j x S (splitEnum T j x q)).sourceLevel k at h
    exact (congrArg (fun P => (z q).val ∈ P.sourceLevel k) (splitSubtrees_enum T j x S q)) ▸ h
  have hh := (mem_splitDenseEvent T j x (S.levels k) D z).mp (hgood z hz)
  have hread := hh a
  have he : (fun i => splitArray T j x (S.levels k) z i (a i)) = t := by
    funext i
    apply Subtype.ext
    change (splitArray T j x (S.levels k) (fun q => r (splitEnum T j x q).1
      (splitEnum T j x q).2) i (a i)).val = _
    rw [splitArray_of_coneNodes]
    simpa [r] using hval i
  exact he ▸ hread

/-- The first selected level is good precisely when the chosen root tuple
belongs to the original dense event. -/
theorem glueSplitForest_good_zero (hd : 0 < d) (D : Finset (T.ProductLevel j))
    (hx : x ∈ D) :
    StrongLevelGood (glueSplitForest T j x S hd) 0 D := by
  intro t ht
  have he : t = x := by
    funext i
    apply Subtype.ext
    have hh := ht i
    rw [glueSplitForest_root T j x S hd i] at hh
    exact hh
  exact he.symm ▸ hx

end BoringMilliken.Density
