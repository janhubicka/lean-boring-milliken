import BoringMilliken.DefaultStrongBase
import BoringMilliken.NodeBoringPaths

/-! # Selected children in the default strong tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem castLevel_enum {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    (O.enum t (O.castLevel he z)).2.1 = (O.enum s z).2.1 := by
  cases he
  rfl

/-- The selected successor above any immediate ambient child is that
child's original default continuation to the next selected level. -/
theorem defaultStrongEvolution_target_node (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card)
    (v : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).child n i) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let p := (O.selectedSublevel S levels n).index i
    let a := ((O.toLevelEvolution B).tail (levels n)).target 0 p v
    O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v) =
      O.defaultNode B (levels n + 1) (O.enum (levels n + 1) a).2.1
        (O.enum (levels n + 1) a).2.2 (strongGap levels n) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := O.toLevelEvolution B
  let p := (O.selectedSublevel S levels n).index i
  let a := (F.tail (levels n)).target 0 p v
  let h := strongGap levels n
  let hh := strongGap_eq levels hlevels n
  have ha : O.strongBoundary B S levels n a := ⟨i, v, rfl⟩
  have hf := O.defaultStrongTree_boundary_default B levels hlevels n a ha
  have hsidx := O.strongChildIndex_spec B S levels hs n h hh i v
  have he : O.strongChildIndex B S levels hs n h hh i v =
      ((F.tail (levels n + 1)).defaultPath a h) := by
    apply Option.some.inj
    exact hsidx.symm.trans hf
  have hidx := O.strongEvolutionTarget_index B S levels hs hlevels n i v
  change (O.enum (levels (n + 1)) ((O.selectedSublevel S levels (n + 1)).index
    (O.strongEvolutionTarget B S levels hs hlevels n i v))).2.1 = _
  rw [hidx, he]
  change (O.enum (levels (n + 1)) (O.castLevel hh ((F.tail (levels n + 1)).defaultPath a h))).2.1 = _
  exact (O.castLevel_enum hh ((F.tail (levels n + 1)).defaultPath a h)).trans
    (O.defaultNode_enum B (levels n + 1) a h).symm


/-- A boring edge in the selected evolution carries an ambient boring node
to an ambient boring node. -/
theorem defaultStrongEvolution_boring_step (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat) (i : Fin (O.selectedNodes (O.defaultStrongVector B levels hlevels) levels n).card)
    (v : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).child n i)
    (hx : O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels n i))
    (hv : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).safety n).boring
        (Prescription.empty.insert i v)) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v)) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let F := O.toLevelEvolution B
  let e := O.selectedSublevel S levels n
  let p := e.index i
  let a := (F.tail (levels n)).target 0 p v
  have hvambient := (O.strongEvolution_boring_iff B S levels hs hlevels n _).1 hv
  have hlift : (Prescription.empty.insert i v).liftSublevel e =
      (Prescription.empty : Prescription (O.Child (levels n))).insert p v := by
    have he := Prescription.liftSublevel_insert e
      (Prescription.empty : Prescription (fun j => O.Child (levels n) (e.index j))) i v
    exact he.trans (congrArg (fun (q : Prescription (O.Child (levels n))) => q.insert p v)
      (Prescription.liftSublevel_empty e))
  have hvambient' : (B (levels n)).boring ((Prescription.empty : Prescription (O.Child (levels n))).insert p v) :=
    (iff_of_eq (congrArg (B (levels n)).boring hlift)).1 hvambient
  have hy : O.NodeBoring B (O.enum (levels n + 1) a).2.1 :=
    O.nodeBoring_of_indexed_boring_child B (levels n) p v hx hvambient'
  have hnext := O.defaultNode_boring_at B (levels n + 1) (O.enum (levels n + 1) a).2.1
    (O.enum (levels n + 1) a).2.2 (strongGap levels n) hy
  have htarget := O.defaultStrongEvolution_target_node B levels hlevels n i v
  change O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v) =
    O.defaultNode B (levels n + 1) (O.enum (levels n + 1) a).2.1
      (O.enum (levels n + 1) a).2.2 (strongGap levels n) at htarget
  change O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels (n + 1) (E.target n i v))
  exact htarget.symm ▸ hnext


private theorem boring_insert_of_some {m : Nat} {C : Fin m → Type u}
    (D : OrderedSafety C) (f : Prescription C) (hf : D.boring f)
    (i : Fin m) (v : C i) (hfv : f i = some v) :
    D.boring (Prescription.empty.insert i v) := by
  have h := D.hereditary f hf (fun j => decide (j = i))
  have he : f.restrict (fun j => decide (j = i)) = Prescription.empty.insert i v := by
    funext j
    by_cases hj : i = j
    · subst j
      simp [Prescription.restrict, hfv]
    · have hji : j ≠ i := Ne.symm hj
      simp [Prescription.restrict, Prescription.insert, Prescription.empty, hj, hji]
  rw [he] at h
  exact h

/-- A boring root tuple in the selected evolution denotes an ambient
boring node. -/
theorem defaultStrongEvolution_boringTuple_node (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).BoringRootTuple n) :
    O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels n
      (x.1 (O.defaultStrongEvolutionRoot B levels hlevels))) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let r := O.defaultStrongEvolutionRoot B levels hlevels
  obtain ⟨P, hPnode, hP⟩ := x.2
  have hrootmem := O.defaultStrongEvolutionNode_mem B levels hlevels 0 r
  have hroot : O.defaultStrongEvolutionNode B levels hlevels 0 r =
      (O.defaultStrongTree B levels hlevels).root := by
    symm
    apply U.eq_of_le_of_level_eq
    · exact (O.defaultStrongTree B levels hlevels).root_below _ hrootmem.1
    · exact (O.defaultStrongTree B levels hlevels).root_level.trans hrootmem.2.symm
  have hrootboring : O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels 0 r) :=
    hroot.symm ▸ O.defaultStrongTree_root_boring B levels hlevels
  have haux : ∀ k, k ≤ n → O.NodeBoring B
      (O.defaultStrongEvolutionNode B levels hlevels k (P.node r k)) := by
    intro k hk
    induction k with
    | zero =>
        have hp := P.start r
        exact (congrArg (O.defaultStrongEvolutionNode B levels hlevels 0) hp).symm ▸ hrootboring
    | succ k ih =>
        have hk' : k ≤ n := by omega
        have hklt : k < n := by omega
        have hb := hP k hklt
        have hspecific := P.induced_selected (fun _ => True) r trivial k
        have hsingle := boring_insert_of_some (E.safety k) (P.induced (fun _ => True) k)
          hb (P.node r k) (P.child r k) hspecific
        have hn := O.defaultStrongEvolution_boring_step B levels hlevels k
          (P.node r k) (P.child r k) (ih hk') hsingle
        have hp := P.step r k
        exact (congrArg (O.defaultStrongEvolutionNode B levels hlevels (k + 1)) hp).symm ▸ hn
  have hresult := haux n (Nat.le_refl n)
  have he := hPnode r
  exact (congrArg (O.defaultStrongEvolutionNode B levels hlevels n) he) ▸ hresult


/-- Restrict an ambient boring-node colouring to the induced boring tuples
of a selected default strong tree. -/
noncomputable def defaultStrongBoringColour {κ : Type u}
    (levels : Nat → Nat) (hlevels : StrictMono levels) (colour : O.BoringNode B → κ)
    (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).BoringRootTuple n) : κ :=
  colour ⟨O.defaultStrongEvolutionNode B levels hlevels n (x.1 (O.defaultStrongEvolutionRoot B levels hlevels)),
    O.defaultStrongEvolution_boringTuple_node B levels hlevels n x⟩

/-- The extension-to-all-nodes construction agrees with the original
colouring on every induced boring root tuple. -/
theorem defaultStrongEvolutionColour_extend {κ : Type u}
    (levels : Nat → Nat) (hlevels : StrictMono levels) (colour : O.BoringNode B → κ) :
    O.defaultStrongEvolutionColour B levels hlevels (O.extendBoringNodeColour B colour) =
      O.defaultStrongBoringColour B levels hlevels colour := by
  funext n x
  exact O.extendBoringNodeColour_boring B colour _
    (O.defaultStrongEvolution_boringTuple_node B levels hlevels n x)

/-- Any finite colouring of ambient boring nodes has a homogeneous witness
in a selected default evolution, using the original colouring itself. -/
theorem exists_defaultStrongEvolution_boring_homogeneous {κ : Type u} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      let D := O.strongEvolutionParentEdges B S levels hs hlevels
      let χ := O.defaultStrongBoringColour B levels hlevels colour
      ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
        RootTuple.HasHomogeneous E D m base χ 1 c := by
  obtain ⟨levels, hlevels, m, base, c, hwitness⟩ :=
    O.exists_defaultStrongEvolution_homogeneous_boringColour B colour
  refine ⟨levels, hlevels, m, base, c, ?_⟩
  have he := O.defaultStrongEvolutionColour_extend B levels hlevels colour
  exact he ▸ hwitness

end OrderedForest
end BoringMilliken
