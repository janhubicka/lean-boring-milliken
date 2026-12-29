import BoringMilliken.RootSetTupleMap
import BoringMilliken.StrongStepApproximation
import BoringMilliken.SchemeNeighborhoodLift

/-! # Realization of intrinsic one-step extensions

Append one full block to a finite scheme. The range of that block on
the immediate-child boundary of the preceding projected frontier is
exactly the next projected frontier. Safe completion away from the
boundary therefore has no effect on the finite strong approximation.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme

/-- Append a block whose source immediately follows the last target. -/
def snoc {n : ℕ} (a : O.FiniteScheme B (n+1)) (b : O.ExtensionBlock B)
    (hb : b.source = (a.block ⟨n,by omega⟩).finish+1) :
    O.FiniteScheme B (n+2) where
  block j := if h : j.val < n+1 then a.block ⟨j,h⟩ else b
  source_zero _ := by
    simpa using a.source_zero (by omega)
  consecutive j hj := by
    by_cases h : j+1 < n+1
    · simpa only [dite_eq_left h,dite_eq_left (show j < n+1 by omega)] using a.consecutive j h
    · have he : j = n := by omega
      subst j
      simpa using hb

theorem snoc_truncate {n : ℕ} (a : O.FiniteScheme B (n+1)) (b : O.ExtensionBlock B)
    (hb : b.source = (a.block ⟨n,by omega⟩).finish+1) :
    (a.snoc b hb).truncate (n+1) (by omega) = a := by
  apply ext_block
  funext j
  change (if h : j.val < n+1 then a.block ⟨j,h⟩ else b) = a.block j
  rw [dite_eq_left j.isLt]

theorem snoc_last {n : ℕ} (a : O.FiniteScheme B (n+1)) (b : O.ExtensionBlock B)
    (hb : b.source = (a.block ⟨n,by omega⟩).finish+1) :
    (a.snoc b hb).block ⟨n+1,by omega⟩ = b := by
  simp [snoc]

end FiniteScheme

namespace FullScheme

/-- The next projected frontier is exactly the range of the next
full block on source nodes descending from the previous frontier. -/
theorem projection_next_image_iff (f : O.FullScheme B) (n : ℕ)
    (z : Fin (O.width (f.block (n+1)).finish)) :
    (O.enum (f.block (n+1)).finish z).2.1 ∈
        (f.projection (O.enum (f.block (n+1)).finish z).1).sourceLevel (n+1) ↔
      ∃ a : Fin (O.width (f.block (n+1)).source),
        (f.block (n+1)).map.image a = z ∧
        ∃ x : T.Level (f.levels n),
          x.2.1 ∈ (f.projection x.1).sourceLevel n ∧
          T.Ancestor x (O.enum (f.block (n+1)).source a) := by
  let y := O.enum (f.block (n+1)).finish z
  constructor
  · intro hy
    obtain ⟨a,ha⟩ := f.projection_node_in_range (n+1) y.1 y.2.1 hy
    have haz : (f.block (n+1)).map.image a = z :=
      ha.trans ((O.enum (f.block (n+1)).finish).symm_apply_apply z)
    refine ⟨a,haz,?_⟩
    obtain ⟨x,hx,hxl,hxy⟩ := (f.projection y.1).predecessor_exists n y.2.1 hy.1 hy.2
    let x' : T.Level (f.levels n) := ⟨y.1,⟨x,hxl⟩⟩
    have hxy' : T.Ancestor x' y := ⟨rfl,hxy⟩
    have hay := (f.block (n+1)).map.image_descends a
    rw [haz] at hay
    refine ⟨x',⟨hx,hxl⟩,?_⟩
    exact Forest.ancestor_of_common_descendant (by rw [f.consecutive n]; exact Nat.le_succ _) hxy' hay
  · rintro ⟨a,ha,x,hx,hxa⟩
    have hxy := T.ancestor_trans hxa ((f.block (n+1)).map.image_descends a)
    have h := f.projection_step_range n x.1 x.2.1 hx a hxy
    rwa [ha] at h

end FullScheme

variable (O B)

/-- A root belongs to the boundary precisely when its ambient parent
belongs to the prescribed previous frontier. -/
theorem boundaryRootSet_ancestor_iff (p : ℕ) (Z : ∀ i, Set (T i))
    (a : Fin (O.width (p+1))) :
    a ∈ O.boundaryRootSet B p Z ↔
      ∃ x : T.Level p, x.2.1 ∈ Z x.1 ∧ T.Ancestor x (O.enum (p+1) a) := by
  rw [O.mem_boundaryRootSet B p Z a]
  constructor
  · rintro ⟨x,hx,v,rfl⟩
    refine ⟨O.enum p x,hx,?_⟩
    rw [O.target_node B]
    exact ⟨rfl,v.2.le⟩
  · rintro ⟨x,hx,hxa⟩
    rcases x with ⟨i,⟨x,hxl⟩⟩
    rcases he : O.enum (p+1) a with ⟨j,⟨y,hyl⟩⟩
    obtain ⟨hij,hxy⟩ := he ▸ hxa
    change i = j at hij
    subst j
    have hcov : x ⋖ y := by
      refine ⟨lt_of_le_of_ne hxy (by intro h; rw [h] at hxl; omega),?_⟩
      intro z hxz hzy
      have := (T i).level_lt hxz
      have := (T i).level_lt hzy
      omega
    let v : T.ChildAt (⟨i,⟨x,hxl⟩⟩ : T.Level p) := ⟨y,hcov⟩
    let b := (O.enum p).symm (⟨i,⟨x,hxl⟩⟩ : T.Level p)
    have hb : O.enum p b = ⟨i,⟨x,hxl⟩⟩ := (O.enum p).apply_symm_apply _
    let w : O.Child p b := cast (congrArg T.ChildAt hb.symm) v
    refine ⟨b,?_,w,?_⟩
    · rw [hb]
      exact hx
    · apply (O.enum (p+1)).injective
      rw [O.target_node B,he]
      have hnext (q : T.Level p) (e : q = ⟨i,⟨x,hxl⟩⟩) :
          T.nextNode q (cast (congrArg T.ChildAt e.symm) v) = ⟨i,⟨y,hyl⟩⟩ := by
        cases e
        rfl
      exact hnext _ hb

/-- A boring boundary map whose domain is the whole immediate-child
boundary of a fixed boring prefix realizes an actual boring extension.
Only the prescribed prefix and the exact boundary endpoints enter its
finite carrier; the completion off the boundary is immaterial. -/
theorem strongStep_realize_endpoint
    (S : O.BoringStrongPoint B) (n k : ℕ)
    (R : O.EndpointMap (S.val.levels n+1) k) (hR : R.Boring B)
    (hX : ∀ a, R.active a ↔ a ∈ O.boundaryRootSet B (S.val.levels n)
      (fun i => (S.val.coordinate i).sourceLevel n)) :
    ∃ U : O.BoringStrongPoint B,
      U.approx (n+1) = S.approx (n+1) ∧ U.val.levels (n+1) = S.val.levels n+1+k ∧
      ∀ z : Fin (O.width (S.val.levels n+1+k)),
        (O.enum (S.val.levels n+1+k) z).2.1 ∈
          (U.val.coordinate (O.enum (S.val.levels n+1+k) z).1).sourceLevel (n+1) ↔
        ∃ a, R.endpoint a = some z := by
  let p := S.val.levels n
  let Q := FullExtensionMap.ofPartial R hR
  let f := FullScheme.liftStrong S.val.coordinate S.val.levels S.val.synchronized
    S.val.levels_strictMono S.property
  have hf : f.projection = S.val.coordinate :=
    FullScheme.liftStrong_projection _ _ _ _ _
  have hfL : f.levels = S.val.levels :=
    FullScheme.liftStrong_levels _ _ _ _ _
  let b : O.ExtensionBlock B := ⟨p+1,k,Q⟩
  have hb : b.source = ((f.approx (n+1)).block ⟨n,by omega⟩).finish+1 := by
    change p+1 = f.levels n+1
    rw [hfL]
  let a := (f.approx (n+1)).snoc b hb
  let g := a.extend
  have hprefix : g.approx (n+1) = f.approx (n+1) := by
    rw [← g.prefix_truncate (n+2) (n+1) (by omega)]
    change (a.extend.approx (n+2)).truncate (n+1) (by omega) = _
    rw [FullScheme.prefix_extend]
    exact FiniteScheme.snoc_truncate _ _ _
  have hblock : g.block (n+1) = b := by
    change a.extensionBlock (n+1) = b
    rw [a.extensionBlock_of_lt (n+1) (by omega)]
    exact FiniteScheme.snoc_last _ _ _
  have hprev : g.levels n = p := by
    have h := congrArg ExtensionBlock.finish (g.block_eq_of_prefix_eq hprefix (show n < n+1 by omega))
    change g.levels n = f.levels n at h
    exact h.trans (congrFun hfL n)
  have hnew : g.levels (n+1) = p+1+k := congrArg ExtensionBlock.finish hblock
  have hpre (i : Fin d) : (g.projection i).initialPart (n+1) = (S.val.coordinate i).initialPart (n+1) := by
    rw [← hf]
    exact FullScheme.projection_initialPart_eq_of_prefix_eq hprefix i
  have hfront (i : Fin d) : (g.projection i).sourceLevel n = (S.val.coordinate i).sourceLevel n := by
    rw [← hf]
    exact FullScheme.projection_sourceLevel_eq_of_initialPart_eq
      (fun j => FullScheme.projection_initialPart_eq_of_prefix_eq hprefix j) i (Nat.lt_succ_self n)
  refine ⟨O.strongProjectionPoint B S.val.dimension_pos g,?_,hnew,?_⟩
  · apply BoringStrongPoint.approx_eq_iff.mpr
    exact hpre
  · have hstep := g.projection_next_image_iff n
    rw [hblock,hprev] at hstep
    intro z
    change (O.enum (p+1+k) z).2.1 ∈
      (g.projection (O.enum (p+1+k) z).1).sourceLevel (n+1) ↔ _
    refine (hstep z).trans ?_
    constructor
    · rintro ⟨a,ha,x,hx,hxa⟩
      have haX := (O.boundaryRootSet_ancestor_iff B p (fun i => (S.val.coordinate i).sourceLevel n) a).2 ⟨x,(hfront x.1) ▸ hx,hxa⟩
      have hact := (hX a).2 haX
      cases he : R.endpoint a with
      | none => exact False.elim (hact he)
      | some z' =>
        have hz' := FullExtensionMap.ofPartial_agrees R hR a z' he
        change Q.image a = z' at hz'
        exact ⟨a,he.trans (congrArg some (hz'.symm.trans ha))⟩
    · rintro ⟨a,ha⟩
      have hact : R.active a := by
        intro he
        rw [ha] at he
        cases he
      obtain ⟨x,hx,hxa⟩ := (O.boundaryRootSet_ancestor_iff B p (fun i => (S.val.coordinate i).sourceLevel n) a).1 ((hX a).1 hact)
      exact ⟨a,FullExtensionMap.ofPartial_agrees R hR a z ha,x,(hfront x.1).symm ▸ hx,hxa⟩

/-- At every level, every good boundary-cone tuple is realized by a
finite strong extension of the specified nonempty boring prefix,
with exactly the tuple's complete new frontier. -/
theorem strongStep_realize_good
    (hI : ∀ j, (B j).Independent) (S : O.BoringStrongPoint B) (n k : ℕ)
    (w : (goodForest ((O.rootSetConeModel B (S.val.levels n+1)
      (O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n))).ordered.singletonEdges
      (O.rootSetConeModel B (S.val.levels n+1)
      (O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n))).boringSystem)).ProductLevel k) :
    ∃ U : O.BoringStrongPoint B,
      U.approx (n+1) = S.approx (n+1) ∧ U.val.levels (n+1) = S.val.levels n+1+k ∧
      ∀ z : Fin (O.width (S.val.levels n+1+k)),
        (O.enum (S.val.levels n+1+k) z).2.1 ∈
          (U.val.coordinate (O.enum (S.val.levels n+1+k) z).1).sourceLevel (n+1) ↔
        ∃ i, O.rootSetGoodValue B (S.val.levels n+1)
          (O.boundaryRootSet B (S.val.levels n) (fun j => (S.val.coordinate j).sourceLevel n)) k w i =
          O.enum (S.val.levels n+1+k) z := by
  obtain ⟨R,hR,hX,himage⟩ := O.rootSetGood_map B (S.val.levels n+1)
    (O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n)) hI k w
  obtain ⟨U,hpre,hlev,hread⟩ := O.strongStep_realize_endpoint B S n k R hR hX
  exact ⟨U,hpre,hlev,fun z => (hread z).trans (himage z)⟩

end OrderedForest
end BoringMilliken
