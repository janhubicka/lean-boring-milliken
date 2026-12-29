import BoringMilliken.OrderedIndependentEdges
import BoringMilliken.ForestPathChoice

/-! # Exact path interpretation of singleton admissibility -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree LevelEvolution
namespace OrderedForest
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Read the singleton predicate at a given concrete indexed edge. -/
theorem edgeAllowed_iff_of_nodes {k : ℕ} (a : Fin (O.width k)) (v : O.Child k a)
    {i : Fin d} {x y : T i}
    (hx : T.ungraded (O.enum k a) = ⟨i,x⟩)
    (hy : T.ungraded (T.nextNode (O.enum k a) v) = ⟨i,y⟩) :
    O.edgeAllowed B i x y ↔ (B k).boring (Prescription.empty.insert a v) := by
  constructor
  · intro h
    exact h k a v hx hy
  · intro h l b w hb hw
    have he := hb.trans hx.symm
    have hl := T.ungraded_level_eq _ _ he
    subst l
    have hab := (O.enum k).injective (T.ungraded_injective k he)
    subst b
    have he' := hw.trans hy.symm
    have hvw := T.nextNode_injective (O.enum k a) (T.ungraded_injective (k+1) he')
    subst w
    exact h

theorem path_nodes_ancestor (s : ℕ) (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (a : Fin (O.width s)) {j k : ℕ} (h : j ≤ k) :
    T.Ancestor (O.enum (s+j) (P.node a j)) (O.enum (s+k) (P.node a k)) := by
  induction k,h using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ k h ih =>
    apply T.ancestor_trans ih
    rw [P.step a k]
    exact (O.target_node B (s+k) (P.node a k) (P.child a k)).symm ▸
      T.ancestor_next (O.enum (s+k) (P.node a k)) (P.child a k)

variable (s : ℕ) (P : ((O.toLevelEvolution B).tail s).PathFamily)
  (i : Fin d) (x : T i) (hx : (T i).level x = s)

/-- Each path vertex, viewed inside its initial coordinate. -/
noncomputable def vertex (k : ℕ) : T i := O.forestPathNode B s k P i x hx

theorem vertex_spec (k : ℕ) :
    ∃ hk : (T i).level (O.vertex B s P i x hx k) = s+k,
      O.enum (s+k) (P.node ((O.enum s).symm ⟨i,⟨x,hx⟩⟩) k) =
        ⟨i,⟨O.vertex B s P i x hx k,hk⟩⟩ := by
  obtain ⟨hk,_,he⟩ := O.forestPathNode_spec B s k P i x hx
  exact ⟨hk,he⟩

theorem vertex_level (k : ℕ) : (T i).level (O.vertex B s P i x hx k) = s+k :=
  (O.vertex_spec B s P i x hx k).choose

theorem vertex_enum (k : ℕ) :
    O.enum (s+k) (P.node ((O.enum s).symm ⟨i,⟨x,hx⟩⟩) k) =
      ⟨i,⟨O.vertex B s P i x hx k,O.vertex_level B s P i x hx k⟩⟩ :=
  (O.vertex_spec B s P i x hx k).choose_spec

theorem vertex_zero : O.vertex B s P i x hx 0 = x := by
  have he := O.vertex_enum B s P i x hx 0
  let a := (O.enum s).symm (⟨i,⟨x,hx⟩⟩ : T.Level s)
  have he0 : P.node a 0 = a := P.start a
  change O.enum s (P.node a 0) = _ at he
  rw [he0,(O.enum s).apply_symm_apply] at he
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2).symm

theorem vertex_mono {j k : ℕ} (h : j ≤ k) :
    O.vertex B s P i x hx j ≤ O.vertex B s P i x hx k := by
  have ha := O.path_nodes_ancestor B s P ((O.enum s).symm ⟨i,⟨x,hx⟩⟩) h
  rw [O.vertex_enum B s P i x hx j,O.vertex_enum B s P i x hx k] at ha
  exact ha.2

theorem vertex_covBy (k : ℕ) :
    O.vertex B s P i x hx k ⋖ O.vertex B s P i x hx (k+1) := by
  let a := (O.enum s).symm ⟨i,⟨x,hx⟩⟩
  let u := O.vertex B s P i x hx k
  let v := O.vertex B s P i x hx (k+1)
  have hle : u ≤ v := O.vertex_mono B s P i x hx (Nat.le_succ k)
  have hu := O.vertex_level B s P i x hx k
  have hv := O.vertex_level B s P i x hx (k+1)
  have hne : u ≠ v := by
    intro he
    change (T i).level u = s+k at hu
    change (T i).level v = s+(k+1) at hv
    rw [he] at hu
    omega
  refine ⟨lt_of_le_of_ne hle hne,?_⟩
  intro w huw hwv
  have h1 := (T i).level_lt huw
  have h2 := (T i).level_lt hwv
  change (T i).level u = s+k at hu
  change (T i).level v = s+(k+1) at hv
  change (T i).level u < (T i).level w at h1
  change (T i).level w < (T i).level v at h2
  omega

theorem vertex_edge_allowed (k : ℕ) :
    O.edgeAllowed B i (O.vertex B s P i x hx k) (O.vertex B s P i x hx (k+1)) ↔
      let a := (O.enum s).symm ⟨i,⟨x,hx⟩⟩
      (B (s+k)).boring (Prescription.empty.insert (P.node a k) (P.child a k)) := by
  let a := (O.enum s).symm ⟨i,⟨x,hx⟩⟩
  have hu := congrArg T.ungraded (O.vertex_enum B s P i x hx k)
  have hv := congrArg T.ungraded (O.vertex_enum B s P i x hx (k+1))
  have hstep := P.step a k
  rw [hstep] at hv
  change T.ungraded (O.enum (s+k+1) ((O.toLevelEvolution B).target (s+k) (P.node a k) (P.child a k))) = _ at hv
  erw [O.target_node B (s+k)] at hv
  exact O.edgeAllowed_iff_of_nodes B _ _ hu hv

/-- An allowed segment is exactly the singleton-allowed edges of any
path joining its endpoints. No choice of path is part of the hypothesis. -/
theorem vertex_segment_iff (h : ℕ) :
    (O.singletonEdges B i).Segment x (O.vertex B s P i x hx h) ↔
      ∀ k < h, O.edgeAllowed B i (O.vertex B s P i x hx k)
        (O.vertex B s P i x hx (k+1)) := by
  constructor
  · intro hh k hk
    have hstart := O.vertex_mono B s P i x hx (Nat.zero_le k)
    rw [O.vertex_zero B s P i x hx] at hstart
    exact hh.2 _ _ hstart (O.vertex_covBy B s P i x hx k)
      (O.vertex_mono B s P i x hx (Nat.succ_le_of_lt hk))
  · intro hh
    induction h with
    | zero =>
      rw [O.vertex_zero B s P i x hx]
      exact (O.singletonEdges B i).segment_refl x
    | succ h ih =>
      exact (O.singletonEdges B i).segment_append (ih (fun k hk => hh k (by omega)))
        (O.vertex_covBy B s P i x hx h) (hh h (Nat.lt_succ_self h))


/-- The vertex read from a prescribed endpoint map is the prescribed
endpoint itself. -/
theorem endpoint_vertex_eq {j h : ℕ} (F : O.EndpointMap j h)
    (i : Fin d) (x : T i) (hx : (T i).level x = j)
    (z : T i) (hz : (T i).level z = j+h)
    (he : F.endpoint ((O.enum j).symm ⟨i,⟨x,hx⟩⟩) =
      some ((O.enum (j+h)).symm ⟨i,⟨z,hz⟩⟩)) :
    O.vertex B j (F.paths B) i x hx h = z := by
  have ht := F.paths_agree B _ _ he
  have hv := O.vertex_enum B j (F.paths B) i x hx h
  rw [ht, (O.enum (j+h)).apply_symm_apply] at hv
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hv).2).symm

/-- Boringness of an actual long map in an independent ordered system
is exactly the allowed segment criterion. -/
theorem endpoint_boring_iff_segments (hI : ∀ k, (B k).Independent)
    {j h : ℕ} (F : O.EndpointMap j h) :
    F.Boring B ↔ ∀ (i : Fin d) (x : T i) (hx : (T i).level x = j)
      (z : T i) (hz : (T i).level z = j+h),
      F.endpoint ((O.enum j).symm ⟨i,⟨x,hx⟩⟩) = some ((O.enum (j+h)).symm ⟨i,⟨z,hz⟩⟩) →
      (O.singletonEdges B i).Segment x z := by
  let Q := F.paths B
  have hi : ∀ k, (((O.toLevelEvolution B).tail j).safety k).Independent := fun k => hI (j+k)
  change Q.Boring F.active h ↔ _
  refine (Q.boring_iff_singletons hi F.active h).trans ?_
  constructor
  · intro hp i x hx z hz he
    let a := (O.enum j).symm ⟨i,⟨x,hx⟩⟩
    have hactive : F.active a := by intro hn; rw [he] at hn; contradiction
    rw [← O.endpoint_vertex_eq B F i x hx z hz he]
    apply (O.vertex_segment_iff B j Q i x hx h).2
    intro k hk
    exact (O.vertex_edge_allowed B j Q i x hx k).2 (hp a hactive k hk)
  · intro hp a ha k hk
    rcases hx : O.enum j a with ⟨i,⟨x,hxl⟩⟩
    let a' := (O.enum j).symm ⟨i,⟨x,hxl⟩⟩
    have hea : a' = a := by
      apply (O.enum j).injective
      rw [(O.enum j).apply_symm_apply,hx]
    let z := O.vertex B j Q i x hxl h
    let hzl := O.vertex_level B j Q i x hxl h
    have he : F.endpoint a' = some ((O.enum (j+h)).symm ⟨i,⟨z,hzl⟩⟩) := by
      rw [hea]
      cases he : F.endpoint a with
      | none => exact False.elim (ha he)
      | some v =>
        congr 1
        apply (O.enum (j+h)).injective
        rw [(O.enum (j+h)).apply_symm_apply]
        have hv := O.vertex_enum B j Q i x hxl h
        change O.enum (j+h) (Q.node a' h) = _ at hv
        rw [hea,F.paths_agree B a v he] at hv
        exact hv
    have hh := hp i x hxl z hzl he
    have hh' := (O.vertex_segment_iff B j Q i x hxl h).1 hh k hk
    have hn := (O.vertex_edge_allowed B j Q i x hxl k).1 hh'
    change (B (j+k)).boring (Prescription.empty.insert (Q.node a' k) (Q.child a' k)) at hn
    rw [hea] at hn
    exact hn

end OrderedForest
end BoringMilliken
