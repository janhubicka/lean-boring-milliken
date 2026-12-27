import BoringMilliken.PathComposition
import BoringMilliken.EndpointPaths
import BoringMilliken.LeftStabilization

/-! # Boring product tuples and extension

A tuple contains one endpoint above each initial root. Its actual boringness
is the boringness of the entire family of root-to-endpoint paths. These
lemmas do not assert Halpern--Läuchli or a Ramsey-space axiom.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- A tuple of level-h endpoints indexed by the initial roots. -/
abbrev RootTuple (h : Nat) := Fin (E.width 0) → Fin (E.width h)

/-- All root-to-endpoint paths jointly form a boring map. -/
def RootTuple.Boring {h : Nat} (x : E.RootTuple h) : Prop :=
  ∃ P : E.PathFamily, (∀ a, P.node a h = x a) ∧ P.Boring (fun _ => True) h

/-- Prefix-stable boring root tuples exist at every level. -/
theorem exists_boring_rootTuple (h : Nat) : ∃ x : E.RootTuple h, x.Boring := by
  let P := E.completedPaths E.emptyMaps
  refine ⟨fun a => P.node a h, P, fun _ => rfl, ?_⟩
  intro k hk
  change (E.safety k).boring ((E.completedPaths E.emptyMaps).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (E.emptyMaps_boring k)) _

/-- A parent decoder remains a parent decoder after a shift. -/
def ParentEdges.tail {E : LevelEvolution} (D : E.ParentEdges) (m : Nat) : (E.tail m).ParentEdges where
  parent k y := D.parent (m + k) y
  child k y := D.child (m + k) y
  target_eq k y := D.target_eq (m + k) y

/-- Decoding any path to an earlier level recovers its node there. -/
theorem ParentEdges.root_segment {E : LevelEvolution} (D : E.ParentEdges)
    (P : E.PathFamily) (a : Fin (E.width 0)) (m h : Nat) :
    (D.tail m).root h (P.node a (m + h)) = P.node a m := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change (D.tail m).root h (D.parent (m + h) (P.node a (m + h + 1))) = _
      rw [P.step, D.parent_target]
      exact ih

/-- Coordinatewise extension at levels `m` and `m+h`. -/
def RootTuple.Extends {m h : Nat} (D : E.ParentEdges)
    (x : E.RootTuple m) (y : E.RootTuple (m + h)) : Prop :=
  ∀ a, (D.tail m).root h (y a) = x a

/-- Every prefix of a boring tuple is boring. -/
theorem RootTuple.boring_prefix {m h : Nat} (D : E.ParentEdges)
    {x : E.RootTuple m} {y : E.RootTuple (m + h)}
    (hy : y.Boring) (hxy : RootTuple.Extends E D x y) : x.Boring := by
  obtain ⟨P, hp, hb⟩ := hy
  refine ⟨P, ?_, ?_⟩
  · intro a
    have he := D.root_segment P a m h
    rw [hp a] at he
    exact he.symm.trans (hxy a)
  · intro k hk
    exact hb k (by omega)

/-- A boring partial long map preserves boringness of a tuple contained in
its domain. The path family may be arbitrary away from the active domain. -/
theorem RootTuple.boring_image_of_active {m h : Nat} {x : E.RootTuple m}
    (hx : x.Boring) (Q : (E.tail m).PathFamily)
    (C : Fin (E.width m) → Prop) (hQ : Q.Boring C h)
    (hdom : ∀ a, C (x a)) :
    RootTuple.Boring E (fun a => Q.node (x a) h : E.RootTuple (m + h)) := by
  obtain ⟨P, hp, hb⟩ := hx
  obtain ⟨R, hR, hRend⟩ := E.compose_paths P m Q (fun _ => True) C h hb hQ
  have hdomain : ∀ a, E.compDomain P m (fun _ => True) C a := by
    intro a
    refine ⟨trivial, ?_⟩
    rw [hp a]
    exact hdom a
  refine ⟨R, ?_, ?_⟩
  · intro a
    have he := hRend a (hdomain a)
    rw [hp a] at he
    exact he
  · exact R.boring_restrict _ (fun _ => True) (m + h) hR (by intro a ha; exact hdomain a)

/-- Applying a full boring long map to a boring tuple stays boring. -/
theorem RootTuple.boring_image {m h : Nat} {x : E.RootTuple m}
    (hx : x.Boring) (Q : (E.tail m).PathFamily)
    (hQ : Q.Boring (fun _ => True) h) :
    RootTuple.Boring E (fun a => Q.node (x a) h : E.RootTuple (m + h)) :=
  RootTuple.boring_image_of_active E hx Q (fun _ => True) hQ (fun _ => trivial)

/-- A boring partial long map preserves and reflects boring tuple status,
provided the tuple lies in its domain. -/
theorem RootTuple.boring_image_iff {m h : Nat} (D : E.ParentEdges)
    (x : E.RootTuple m) (Q : (E.tail m).PathFamily)
    (C : Fin (E.width m) → Prop) (hQ : Q.Boring C h)
    (hdom : ∀ a, C (x a)) :
    RootTuple.Boring E (fun a => Q.node (x a) h : E.RootTuple (m + h)) ↔ x.Boring := by
  constructor
  · intro hy
    apply RootTuple.boring_prefix E D hy
    intro a
    exact (D.tail m).root_node Q (x a) h
  · intro hx
    exact RootTuple.boring_image_of_active E hx Q C hQ hdom

/-- The actual domain on which a coloring of boring tuples is defined. -/
abbrev BoringRootTuple (h : Nat) := {x : E.RootTuple h // x.Boring}

/-- The image of a boring tuple under a full boring extension. -/
def RootTuple.image {m h : Nat} (x : E.BoringRootTuple m)
    (Q : (E.tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    E.BoringRootTuple (m + h) :=
  ⟨fun a => Q.node (x.1 a) h, RootTuple.boring_image E x.2 Q hQ⟩

/-- This image really extends its source, coordinate by coordinate. -/
theorem RootTuple.image_extends {m h : Nat} (D : E.ParentEdges)
    (x : E.BoringRootTuple m) (Q : (E.tail m).PathFamily)
    (hQ : Q.Boring (fun _ => True) h) :
    RootTuple.Extends E D x.1 (RootTuple.image E x Q hQ).1 := by
  intro a
  exact (D.tail m).root_node Q (x.1 a) h

/-- A full boring extension is homogeneous above a boring base when every
boring source tuple extending the base has an image of the specified color. -/
def RootTuple.Homogeneous {κ : Type u} (D : E.ParentEdges) (m t h : Nat)
    (base : E.BoringRootTuple m) (Q : (E.tail (m + t)).PathFamily)
    (hQ : Q.Boring (fun _ => True) h)
    (colour : E.BoringRootTuple ((m + t) + h) → κ) (c : κ) : Prop :=
  ∀ y : E.BoringRootTuple (m + t), RootTuple.Extends E D base.1 y.1 →
    colour (RootTuple.image E y Q hQ) = c

end LevelEvolution
end BoringMilliken
