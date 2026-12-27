import BoringMilliken.RootTuples
import BoringMilliken.SafetyTransport

/-! # Relabelling a whole ordered-level evolution

Transport every level through its own dependent child equivalences, preserving
node indices and targets. This makes the one-level ordered-safety transport
available for entire long maps and root tuples.
-/

namespace BoringMilliken
namespace Prescription

variable {n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

theorem mapChildren_symm_map (e : ∀ i, C i ≃ D i) (f : Prescription C) :
    mapChildren (fun i => (e i).symm) (mapChildren (fun i => e i) f) = f := by
  funext i
  cases h : f i <;> simp [mapChildren, h]

end Prescription

namespace LevelEvolution
variable (E : LevelEvolution)
variable (D : (k : Nat) → Fin (E.width k) → Type u)
variable (e : ∀ k i, E.child k i ≃ D k i)

/-- Relabel all edges while retaining exactly the same ordered node levels. -/
def relabel : LevelEvolution where
  width := E.width
  child := D
  target := fun k i v => E.target k i ((e k i).symm v)
  target_order := by
    intro k x y h a b
    exact E.target_order k x y h _ _
  safety := fun k => (E.safety k).transport (e k)

/-- Relabel every edge in a path family, retaining all of its nodes. -/
def PathFamily.relabel (P : E.PathFamily) : (E.relabel D e).PathFamily where
  node := P.node
  child := fun a k => e k (P.node a k) (P.child a k)
  start := P.start
  step := by
    intro a k
    simpa [LevelEvolution.relabel] using P.step a k

/-- Recover the original edge labels of a relabelled path family. -/
def PathFamily.unlabel (P : (E.relabel D e).PathFamily) : E.PathFamily where
  node := P.node
  child := fun a k => (e k (P.node a k)).symm (P.child a k)
  start := P.start
  step := P.step

/-- Inducing a basic partial map commutes with edge relabelling. -/
theorem PathFamily.relabel_induced (P : E.PathFamily) (A : Fin (E.width 0) → Prop) (k : Nat) :
    (P.relabel E D e).induced A k = Prescription.mapChildren (fun i => e k i) (P.induced A k) := by
  classical
  funext x
  by_cases hx : ∃ a, A a ∧ P.node a k = x
  · obtain ⟨a, ha, rfl⟩ := hx
    simp only [Prescription.mapChildren, P.induced_selected A a ha k, Option.map_some]
    exact (P.relabel E D e).induced_selected A a ha k
  · have hnone : P.induced A k x = none := by
      by_contra hn
      exact hx ((P.induced_domain A k x).1 hn)
    have hnone' : (P.relabel E D e).induced A k x = none := by
      by_contra hn
      exact hx (((P.relabel E D e).induced_domain A k x).1 hn)
    change (P.relabel E D e).induced A k x = (P.induced A k x).map (e k x)
    rw [hnone', hnone]
    rfl

/-- Boringness of an arbitrary partial path family is unchanged. -/
theorem PathFamily.relabel_boring_iff (P : E.PathFamily) (A : Fin (E.width 0) → Prop) (h : Nat) :
    (P.relabel E D e).Boring A h ↔ P.Boring A h := by
  constructor
  · intro hb k hk
    have hh := hb k hk
    change (E.safety k).boring (Prescription.mapChildren (fun i => (e k i).symm)
      ((P.relabel E D e).induced A k)) at hh
    rw [P.relabel_induced E D e A k, Prescription.mapChildren_symm_map (e k) (P.induced A k)] at hh
    exact hh
  · intro hb k hk
    change (E.safety k).boring (Prescription.mapChildren (fun i => (e k i).symm)
      ((P.relabel E D e).induced A k))
    rw [P.relabel_induced E D e A k, Prescription.mapChildren_symm_map (e k) (P.induced A k)]
    exact hb k hk

/-- Induced maps also commute with recovery of the original labels. -/
theorem PathFamily.unlabel_induced (P : (E.relabel D e).PathFamily)
    (A : Fin (E.width 0) → Prop) (k : Nat) :
    (P.unlabel E D e).induced A k =
      Prescription.mapChildren (fun i => (e k i).symm) (P.induced A k) := by
  classical
  funext x
  by_cases hx : ∃ a, A a ∧ P.node a k = x
  · obtain ⟨a, ha, rfl⟩ := hx
    simp only [Prescription.mapChildren, P.induced_selected A a ha k]
    exact (P.unlabel E D e).induced_selected A a ha k
  · have hnone : P.induced A k x = none := by
      by_contra hn
      exact hx ((P.induced_domain A k x).1 hn)
    have hnone' : (P.unlabel E D e).induced A k x = none := by
      by_contra hn
      exact hx (((P.unlabel E D e).induced_domain A k x).1 hn)
    change (P.unlabel E D e).induced A k x = (P.induced A k x).map (e k x).symm
    rw [hnone', hnone]
    rfl

theorem PathFamily.unlabel_boring_iff (P : (E.relabel D e).PathFamily)
    (A : Fin (E.width 0) → Prop) (h : Nat) :
    (P.unlabel E D e).Boring A h ↔ P.Boring A h := by
  constructor
  · intro hb k hk
    have hh := hb k hk
    rw [P.unlabel_induced E D e A k] at hh
    exact hh
  · intro hb k hk
    have hh := hb k hk
    change (E.safety k).boring (Prescription.mapChildren (fun i => (e k i).symm)
      (P.induced A k)) at hh
    rw [P.unlabel_induced E D e A k]
    exact hh

/-- Boring root tuples are preserved and reflected, not merely sent to
possibly larger sets of tuples. -/
theorem RootTuple.relabel_boring_iff {h : Nat} (x : E.RootTuple h) :
    RootTuple.Boring (E.relabel D e) x ↔ RootTuple.Boring E x := by
  constructor
  · rintro ⟨P, hp, hb⟩
    refine ⟨P.unlabel E D e, hp, ?_⟩
    exact (P.unlabel_boring_iff E D e _ _).2 hb
  · rintro ⟨P, hp, hb⟩
    refine ⟨P.relabel E D e, hp, ?_⟩
    exact (P.relabel_boring_iff E D e _ _).2 hb

/-- Boring tuples have exactly the same members under the edge relabelling. -/
def RootTuple.relabelEquiv (h : Nat) : E.BoringRootTuple h ≃ (E.relabel D e).BoringRootTuple h where
  toFun x := ⟨x.1, (RootTuple.relabel_boring_iff E D e x.1).2 x.2⟩
  invFun x := ⟨x.1, (RootTuple.relabel_boring_iff E D e x.1).1 x.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- A parent decoder carries across the same relabelling. -/
def ParentEdges.relabel (P : E.ParentEdges) : (E.relabel D e).ParentEdges where
  parent := P.parent
  child := fun k y => e k (P.parent k y) (P.child k y)
  target_eq := by
    intro k y
    simpa [LevelEvolution.relabel] using P.target_eq k y

/-- A relabelled path after an arbitrary starting level. -/
def PathFamily.relabelTail (s : Nat) (P : (E.tail s).PathFamily) :
    ((E.relabel D e).tail s).PathFamily :=
  P.relabel (E.tail s) (fun k i => D (s + k) i) (fun k i => e (s + k) i)

theorem PathFamily.relabelTail_boring_iff (s : Nat) (P : (E.tail s).PathFamily)
    (A : Fin ((E.tail s).width 0) → Prop) (h : Nat) :
    (P.relabelTail E D e s).Boring A h ↔ P.Boring A h :=
  P.relabel_boring_iff (E.tail s) (fun k i => D (s + k) i) (fun k i => e (s + k) i) A h

/-- The decoder and its tuple-extension relation are unchanged. -/
theorem RootTuple.relabel_extends_iff (P : E.ParentEdges) {m h : Nat}
    (x : E.RootTuple m) (y : E.RootTuple (m + h)) :
    RootTuple.Extends (E.relabel D e) (P.relabel E D e) x y ↔ RootTuple.Extends E P x y := by
  have hr : ∀ (j : Nat) (z : Fin (E.width (m + j))),
      ((P.relabel E D e).tail m).root j z = (P.tail m).root j z := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
        intro z
        change ((P.relabel E D e).tail m).root j (P.parent (m + j) z) =
          (P.tail m).root j (P.parent (m + j) z)
        exact ih _
  constructor
  · intro hx a
    have hh := hx a
    rw [hr] at hh
    exact hh
  · intro hx a
    rw [hr]
    exact hx a

/-- Images of tuples under full boring maps commute with relabelling. -/
theorem RootTuple.relabel_image (m h : Nat) (x : E.BoringRootTuple m)
    (Q : (E.tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    RootTuple.relabelEquiv E D e (m + h) (RootTuple.image E x Q hQ) =
      RootTuple.image (E.relabel D e) (RootTuple.relabelEquiv E D e m x)
        (Q.relabelTail E D e m) ((Q.relabelTail_boring_iff E D e m _ h).2 hQ) := by
  apply Subtype.ext
  rfl

/-- Full-map homogeneity above a boring base is invariant under relabelling,
with the coloring transported along the tuple equivalence. -/
theorem RootTuple.relabel_homogeneous_iff {κ : Type v} (P : E.ParentEdges)
    (m t h : Nat) (base : E.BoringRootTuple m)
    (Q : (E.tail (m + t)).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (colour : E.BoringRootTuple ((m + t) + h) → κ) (c : κ) :
    RootTuple.Homogeneous (E.relabel D e) (P.relabel E D e) m t h
      (RootTuple.relabelEquiv E D e m base) (Q.relabelTail E D e (m + t))
      ((Q.relabelTail_boring_iff E D e (m + t) _ h).2 hQ)
      (fun z => colour ((RootTuple.relabelEquiv E D e ((m + t) + h)).symm z)) c ↔
      RootTuple.Homogeneous E P m t h base Q hQ colour c := by
  constructor
  · intro H y hy
    have hext := (RootTuple.relabel_extends_iff E D e P base.1 y.1).2 hy
    have hc := H (RootTuple.relabelEquiv E D e (m + t) y) hext
    have himage := RootTuple.relabel_image E D e (m + t) h y Q hQ
    rw [← himage] at hc
    simpa only [Equiv.symm_apply_apply] using hc
  · intro H y' hy'
    let y := (RootTuple.relabelEquiv E D e (m + t)).symm y'
    have hext := (RootTuple.relabel_extends_iff E D e P base.1 y.1).1 hy'
    have hc := H y hext
    have himage := RootTuple.relabel_image E D e (m + t) h y Q hQ
    have hy : RootTuple.relabelEquiv E D e (m + t) y = y' :=
      Equiv.apply_symm_apply (RootTuple.relabelEquiv E D e (m + t)) y'
    rw [hy] at himage
    rw [← himage]
    simpa only [Equiv.symm_apply_apply] using hc

end LevelEvolution
end BoringMilliken
