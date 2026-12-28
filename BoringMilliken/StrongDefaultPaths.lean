import BoringMilliken.StrongHomogeneousTransfer
import BoringMilliken.NestedLevelFusion

/-! # Selected default paths from default boundary maps

This reusable interface states that selected boundaries in a fixed forest
component follow original defaults. It implies equality of complete selected
and ambient default paths at all retained levels.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels) (c : Fin d)

/-- Every selected boundary source in one component uses the original
default continuation through its skipped gap. -/
def StrongBoundaryDefaultAt : Prop :=
  ∀ m (a : Fin (O.width (levels m + 1))), (O.enum (levels m + 1) a).1 = c →
    O.strongBoundary B S levels m a →
    let gap := strongGap levels m
    let hh := strongGap_eq levels hl m
    ∃ w, (O.strongBoundaryMap B S levels hs m gap hh).endpoint a = some w ∧
      HEq w (((O.toLevelEvolution B).tail (levels m + 1)).defaultPath a gap)

private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq (O.castLevel he z) z := by cases he; rfl

private theorem defaultPath_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b)
    {k l : Nat} (hk : k = l) : HEq (E₁.defaultPath a k) (E₂.defaultPath b l) := by
  cases he
  cases hab
  cases hk
  rfl

private theorem defaultPath_offset_heq (E : LevelEvolution) (a : Fin (E.width 0))
    {k l : Nat} (h : k = l) : HEq (E.defaultPath a k) (E.defaultPath a l) := by
  cases h
  rfl

private theorem enum_component_heq {s t : Nat} (h : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    (O.enum s a).1 = (O.enum t b).1 := by
  cases h
  cases hab
  rfl

private theorem ambientDefaultPath_component (s k : Nat) (a : Fin (O.width s)) :
    (O.enum (s + k) (((O.toLevelEvolution B).tail s).defaultPath a k)).1 = (O.enum s a).1 := by
  let H := (O.toLevelEvolution B).tail s
  let z := H.defaultPath a k
  have hr := (O.shiftedEdges B s).root_node H.defaultPathFamily a k
  change (O.shiftedEdges B s).root k z = a at hr
  have ha := O.shifted_root_ancestor B s k z
  rw [hr] at ha
  exact ha.1.symm

/-- One selected default step is the corresponding complete ambient
default path when the boundary map follows defaults in that component. -/
theorem strongEvolution_default_target_of_boundary
    (hbd : O.StrongBoundaryDefaultAt B S levels hs hl c) (m : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hl).width m))
    (hcomponent : (O.enum (levels m) ((O.selectedSublevel S levels m).index i)).1 = c) :
    let E := O.strongEvolution B S levels hs hl
    let p := (O.selectedSublevel S levels m).index i
    HEq ((O.selectedSublevel S levels (m + 1)).index (E.target m i ((E.safety m).defaultChild i)))
      (((O.toLevelEvolution B).tail (levels m)).defaultPath p (1 + strongGap levels m)) := by
  let E := O.strongEvolution B S levels hs hl
  let H := O.toLevelEvolution B
  let p := (O.selectedSublevel S levels m).index i
  let v := (B (levels m)).defaultChild p
  let a := (H.tail (levels m)).target 0 p v
  let gap := strongGap levels m
  let hh := strongGap_eq levels hl m
  let z := O.strongChildIndex B S levels hs m gap hh i v
  have ha : O.strongBoundary B S levels m a := ⟨i, v, rfl⟩
  have hc : (O.enum (levels m + 1) a).1 = c := by
    have ht := O.target_node B (levels m) p v
    exact (congrArg Sigma.fst ht).trans hcomponent
  obtain ⟨w, hw, hwd⟩ := hbd m a hc ha
  have hz := O.strongChildIndex_spec B S levels hs m gap hh i v
  have hzw : z = w := Option.some.inj (hz.symm.trans hw)
  have hi := O.strongEvolutionTarget_index B S levels hs hl m i v
  have htarg : HEq ((O.selectedSublevel S levels (m + 1)).index
      (E.target m i ((E.safety m).defaultChild i))) z := by
    rw [O.strongEvolution_defaultChild B S levels hs hl m i]
    change HEq ((O.selectedSublevel S levels (m + 1)).index (O.strongEvolutionTarget B S levels hs hl m i v)) z
    exact (heq_of_eq hi).trans (O.castLevel_heq hh z)
  have hfirst : (H.tail (levels m)).defaultPath p 1 = a := (H.tail (levels m)).defaultPath_step p 0
  have hsys : (H.tail (levels m)).tail 1 = H.tail (levels m + 1) := H.tail_tail (levels m) 1
  have hdefault := defaultPath_heq hsys ((H.tail (levels m)).defaultPath p 1) a
    (heq_of_eq hfirst) (show gap = gap from rfl)
  have hadd := (H.tail (levels m)).defaultPath_add p 1 gap
  exact htarg.trans ((heq_of_eq hzw).trans (hwd.trans (hdefault.symm.trans (heq_of_eq hadd.symm))))

/-- All selected default paths in that component agree with the ambient
default paths at every later selected level. -/
theorem strongEvolution_default_path_of_boundary
    (hbd : O.StrongBoundaryDefaultAt B S levels hs hl c) (m : Nat)
    (i : Fin ((O.strongEvolution B S levels hs hl).width m))
    (hcomponent : (O.enum (levels m) ((O.selectedSublevel S levels m).index i)).1 = c)
    (t : Nat) :
    HEq ((O.selectedSublevel S levels (m + t)).index
      (((O.strongEvolution B S levels hs hl).tail m).defaultPath i t))
      (((O.toLevelEvolution B).tail (levels m)).defaultPath
        ((O.selectedSublevel S levels m).index i) (strongOffset levels m t)) := by
  let E := O.strongEvolution B S levels hs hl
  let H := O.toLevelEvolution B
  let p := (O.selectedSublevel S levels m).index i
  induction t with
  | zero =>
      have hoff : strongOffset levels m 0 = 0 := by simp [strongOffset]
      rw [hoff]
      rfl
  | succ t ih =>
      let j := (E.tail m).defaultPath i t
      let off := strongOffset levels m t
      let q := (H.tail (levels m)).defaultPath p off
      let pt := (O.selectedSublevel S levels (m + t)).index j
      have hlev : levels m + off = levels (m + t) := strongOffset_level levels hl m t
      have hsame : HEq pt q := ih
      have hpt : (O.enum (levels (m + t)) pt).1 = c := by
        have hindex := O.enum_component_heq hlev.symm pt q hsame
        exact hindex.trans ((O.ambientDefaultPath_component B (levels m) off p).trans hcomponent)
      have hstep := O.strongEvolution_default_target_of_boundary B S levels hs hl c hbd (m + t) j hpt
      have hsys : (H.tail (levels m)).tail off = H.tail (levels (m + t)) :=
        (H.tail_tail (levels m) off).trans (congrArg H.tail hlev)
      let span := 1 + strongGap levels (m + t)
      have hsegment := defaultPath_heq hsys q pt hsame.symm (show span = span from rfl)
      have hadd := (H.tail (levels m)).defaultPath_add p off span
      have hoff : off + span = strongOffset levels m (t + 1) := by
        have h := strongOffset_succ levels hl m t
        dsimp [off, span] at *
        omega
      have hchange := defaultPath_offset_heq (H.tail (levels m)) p hoff
      have hsel := (E.tail m).defaultPath_step i t
      change (E.tail m).defaultPath i (t + 1) =
        E.target (m + t) j ((E.safety (m + t)).defaultChild j) at hsel
      rw [hsel]
      exact hstep.trans (hsegment.symm.trans ((heq_of_eq hadd.symm).trans hchange))

end OrderedForest
end BoringMilliken
