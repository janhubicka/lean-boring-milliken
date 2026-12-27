import BoringMilliken.ForestLongMaps
import BoringMilliken.EndpointPaths

/-! # Actual endpoint-defined extension maps

Every endpoint above an initial node determines its actual ambient path,
at any starting level. The induced basic maps are independent of choices.
Restrictions, safe one-node extensions and full boring completion are
proved for endpoint-defined maps in the existing forest interface.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Each next-level node has a unique parent together with its actual edge. -/
noncomputable def stageEquiv (k : Nat) :
    (Σ x : Fin (O.width k), O.Child k x) ≃ Fin (O.width (k + 1)) :=
  ((Equiv.sigmaCongrLeft (O.enum k)).trans (T.childEquiv k)).trans (O.enum (k + 1)).symm

theorem stageEquiv_apply (k : Nat) (x : Fin (O.width k)) (v : O.Child k x) :
    O.stageEquiv k ⟨x, v⟩ = (O.toLevelEvolution B).target k x v := rfl

/-- The order-respecting forest presentation has the exact parent decoder
required to reconstruct paths from endpoints. -/
noncomputable def parentEdges : (O.toLevelEvolution B).ParentEdges where
  parent k y := ((O.stageEquiv k).symm y).1
  child k y := ((O.stageEquiv k).symm y).2
  target_eq := by
    intro k y
    change O.stageEquiv k ((O.stageEquiv k).symm y) = y
    exact (O.stageEquiv k).apply_symm_apply y

theorem parent_component (k : Nat) (y : Fin (O.width (k + 1))) :
    (O.enum k ((O.parentEdges B).parent k y)).1 = (O.enum (k + 1) y).1 := by
  let D := O.parentEdges B
  let p := D.parent k y
  let v := D.child k y
  have hn : T.nextNode (O.enum k p) v = O.enum (k + 1) y := by
    calc
      T.nextNode (O.enum k p) v = O.enum (k + 1) ((O.toLevelEvolution B).target k p v) :=
        (O.target_node B k p v).symm
      _ = O.enum (k + 1) y := congrArg (O.enum (k + 1)) (D.target_eq k y)
  exact congrArg Sigma.fst hn

theorem root_component (h : Nat) (y : Fin (O.width h)) :
    (O.enum 0 ((O.parentEdges B).root h y)).1 = (O.enum h y).1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change (O.enum 0 ((O.parentEdges B).root h ((O.parentEdges B).parent h y))).1 = _
      exact (ih ((O.parentEdges B).parent h y)).trans (O.parent_component B h y)

theorem root_eq_of_component (h : Nat) (a : Fin (O.width 0)) (y : Fin (O.width h))
    (ha : (O.enum 0 a).1 = (O.enum h y).1) : (O.parentEdges B).root h y = a := by
  apply (O.enum 0).injective
  apply T.rootEquiv.symm.injective
  change (O.enum 0 ((O.parentEdges B).root h y)).1 = (O.enum 0 a).1
  exact (O.root_component B h y).trans ha.symm

theorem endpointPaths_spec (h : Nat)
    (f : Fin (O.width 0) → Option (Fin (O.width h)))
    (a : Fin (O.width 0)) (z : Fin (O.width h)) (hf : f a = some z)
    (ha : (O.enum 0 a).1 = (O.enum h z).1) :
    ((O.parentEdges B).endpointPaths h f).node a h = z :=
  (O.parentEdges B).endpointPaths_spec h f a z hf (O.root_eq_of_component B h a z ha)

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest d)

def Ancestor {k l : Nat} (x : T.Level k) (y : T.Level l) : Prop :=
  ∃ h : x.1 = y.1, (h ▸ x.2.1) ≤ y.2.1

theorem ancestor_refl {k : Nat} (x : T.Level k) : T.Ancestor x x :=
  ⟨rfl, le_rfl⟩

theorem ancestor_trans {k l m : Nat} {x : T.Level k} {y : T.Level l} {z : T.Level m}
    (hxy : T.Ancestor x y) (hyz : T.Ancestor y z) : T.Ancestor x z := by
  rcases x with ⟨i, ⟨x, hx⟩⟩
  rcases y with ⟨j, ⟨y, hy⟩⟩
  rcases z with ⟨q, ⟨z, hz⟩⟩
  rcases hxy with ⟨hij, hxy⟩
  rcases hyz with ⟨hjq, hyz⟩
  cases hij
  cases hjq
  exact ⟨rfl, le_trans hxy hyz⟩

theorem ancestor_next {k : Nat} (x : T.Level k) (v : T.ChildAt x) :
    T.Ancestor x (T.nextNode x v) := ⟨rfl, v.2.le⟩

theorem ancestor_unique {k l : Nat} (x y : T.Level k) (z : T.Level l)
    (hx : T.Ancestor x z) (hy : T.Ancestor y z) : x = y := by
  rcases x with ⟨i, ⟨x, hxlevel⟩⟩
  rcases y with ⟨j, ⟨y, hylevel⟩⟩
  rcases z with ⟨q, ⟨z, hzlevel⟩⟩
  rcases hx with ⟨hiq, hxz⟩
  rcases hy with ⟨hjq, hyz⟩
  cases hiq
  cases hjq
  have hxy : x = y := by
    rcases le_total_of_directed hxz hyz with hyx | hxy
    · exact ((T _).eq_of_le_of_level_eq hyx (hylevel.trans hxlevel.symm)).symm
    · exact (T _).eq_of_le_of_level_eq hxy (hxlevel.trans hylevel.symm)
  cases hxy
  rfl

end Forest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The actual parent decoder starting at any prescribed ambient level. -/
noncomputable def shiftedEdges (s : Nat) : ((O.toLevelEvolution B).tail s).ParentEdges where
  parent k y := (O.parentEdges B).parent (s + k) y
  child k y := (O.parentEdges B).child (s + k) y
  target_eq k y := (O.parentEdges B).target_eq (s + k) y

theorem shifted_parent_ancestor (s k : Nat) (y : Fin (O.width (s + (k + 1)))) :
    T.Ancestor (O.enum (s + k) ((O.shiftedEdges B s).parent k y)) (O.enum (s + (k + 1)) y) := by
  let D := O.parentEdges B
  let p := D.parent (s + k) y
  let v := D.child (s + k) y
  have hn : T.nextNode (O.enum (s + k) p) v = O.enum (s + (k + 1)) y := by
    calc
      T.nextNode (O.enum (s + k) p) v =
          O.enum (s + k + 1) ((O.toLevelEvolution B).target (s + k) p v) :=
        (O.target_node B (s + k) p v).symm
      _ = O.enum (s + (k + 1)) y := congrArg (O.enum (s + k + 1)) (D.target_eq (s + k) y)
  change T.Ancestor (O.enum (s + k) p) (O.enum (s + (k + 1)) y)
  rw [← hn]
  exact T.ancestor_next (O.enum (s + k) p) v

theorem shifted_root_ancestor (s h : Nat) (y : Fin (O.width (s + h))) :
    T.Ancestor (O.enum s ((O.shiftedEdges B s).root h y)) (O.enum (s + h) y) := by
  induction h with
  | zero => exact T.ancestor_refl (O.enum s y)
  | succ h ih =>
      change T.Ancestor (O.enum s ((O.shiftedEdges B s).root h ((O.shiftedEdges B s).parent h y)))
        (O.enum (s + (h + 1)) y)
      exact T.ancestor_trans (ih ((O.shiftedEdges B s).parent h y)) (O.shifted_parent_ancestor B s h y)

theorem shifted_root_eq_of_ancestor (s h : Nat) (a : Fin (O.width s)) (y : Fin (O.width (s + h)))
    (ha : T.Ancestor (O.enum s a) (O.enum (s + h) y)) : (O.shiftedEdges B s).root h y = a := by
  apply (O.enum s).injective
  exact T.ancestor_unique _ _ _ (O.shifted_root_ancestor B s h y) ha

/-- Any endpoint assignment to actual descendants is realized by a family
of actual ambient paths, from any initial level. -/
theorem shiftedEndpointPaths_spec (s h : Nat)
    (f : Fin (O.width s) → Option (Fin (O.width (s + h))))
    (a : Fin (O.width s)) (z : Fin (O.width (s + h))) (hf : f a = some z)
    (ha : T.Ancestor (O.enum s a) (O.enum (s + h) z)) :
    ((O.shiftedEdges B s).endpointPaths h f).node a h = z :=
  (O.shiftedEdges B s).endpointPaths_spec h f a z hf (O.shifted_root_eq_of_ancestor B s h a z ha)

/-- In the actual forest even children of the same parent are distinct. -/
theorem shifted_edges_injective (s k : Nat) :
    Function.Injective (fun p : Σ x : Fin (((O.toLevelEvolution B).tail s).width k),
        ((O.toLevelEvolution B).tail s).child k x =>
      ((O.toLevelEvolution B).tail s).target k p.1 p.2) := by
  intro p q hpq
  apply (O.stageEquiv (s + k)).injective
  exact hpq

/-- The boringness of an endpoint assignment is independent of the family
of paths used to represent it. -/
theorem shifted_boring_iff_endpoints (s h : Nat)
    (f : Fin (O.width s) → Option (Fin (O.width (s + h))))
    (P : ((O.toLevelEvolution B).tail s).PathFamily) (active : Fin (O.width s) → Prop)
    (hf : ∀ a, active a → f a = some (P.node a h)) :
    P.Boring active h ↔ ((O.shiftedEdges B s).endpointPaths h f).Boring active h := by
  apply (O.shiftedEdges B s).boring_iff_of_endpoints P _ active h
    (O.shifted_edges_injective B s)
  intro a ha
  symm
  exact (O.shiftedEdges B s).endpointPaths_spec h f a (P.node a h) (hf a ha)
    ((O.shiftedEdges B s).root_node P a h)

/-- A partial extension map between actual levels of the ambient forest. -/
structure EndpointMap (s h : Nat) where
  endpoint : Fin (O.width s) → Option (Fin (O.width (s + h)))
  descends : ∀ a z, endpoint a = some z → T.Ancestor (O.enum s a) (O.enum (s + h) z)

namespace EndpointMap

variable {O} {s h : Nat} (F : O.EndpointMap s h)

def active : Fin (O.width s) → Prop := fun a => F.endpoint a ≠ none

/-- A canonical path family realizing every prescribed endpoint. -/
noncomputable def paths : ((O.toLevelEvolution B).tail s).PathFamily :=
  (O.shiftedEdges B s).endpointPaths h F.endpoint

theorem paths_agree (a : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (hz : F.endpoint a = some z) : (F.paths B).node a h = z :=
  O.shiftedEndpointPaths_spec B s h F.endpoint a z hz (F.descends a z hz)

def Boring : Prop := (F.paths B).Boring F.active h

/-- Boringness is the same for any family of paths with the same endpoints. -/
theorem boring_iff_paths (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (hP : ∀ a z, F.endpoint a = some z → P.node a h = z) :
    F.Boring B ↔ P.Boring F.active h := by
  symm
  apply O.shifted_boring_iff_endpoints B s h F.endpoint P F.active
  intro a ha
  cases he : F.endpoint a with
  | none => exact False.elim (ha he)
  | some z =>
      have hp := hP a z he
      rw [hp]
      rfl

/-- Restrict an endpoint map to any collection of its source nodes. -/
noncomputable def restrict (keep : Fin (O.width s) → Prop) : O.EndpointMap s h := by
  classical
  exact
    { endpoint := fun a => if keep a then F.endpoint a else none
      descends := by
        intro a z hz
        by_cases ha : keep a
        · exact F.descends a z (by simpa [ha] using hz)
        · simp [ha] at hz }

theorem restrict_boring (keep : Fin (O.width s) → Prop) (hf : F.Boring B) :
    (F.restrict keep).Boring B := by
  classical
  have hP : ∀ a z, (F.restrict keep).endpoint a = some z → (F.paths B).node a h = z := by
    intro a z hz
    by_cases ha : keep a
    · have hF : F.endpoint a = some z := by simpa [restrict, ha] using hz
      exact F.paths_agree B a z hF
    · simp [restrict, ha] at hz
  have hsub : ∀ a, (F.restrict keep).active a → F.active a := by
    intro a ha
    by_cases hk : keep a
    · simpa [active, restrict, hk] using ha
    · simp [active, restrict, hk] at ha
  apply ((F.restrict keep).boring_iff_paths B (F.paths B) hP).2
  exact (F.paths B).boring_restrict F.active (F.restrict keep).active h hf hsub

/-- The full completion of an endpoint map at the same final level. -/
noncomputable def complete (a : Fin (O.width s)) : Fin (O.width (s + h)) :=
  ((O.toLevelEvolution B).tail s).walk ((F.paths B).induced F.active) a h

theorem complete_agrees (a : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (hz : F.endpoint a = some z) : F.complete B a = z := by
  have ha : F.active a := by
    intro he
    rw [hz] at he
    cases he
  exact ((F.paths B).completion_agrees F.active a ha h h (Nat.le_refl h)).trans (F.paths_agree B a z hz)

theorem complete_boring (hf : F.Boring B) :
    (((O.toLevelEvolution B).tail s).completedPaths ((F.paths B).induced F.active)).Boring
      (fun _ => True) h :=
  (F.paths B).completed_selection_boring F.active (fun _ => True) h hf

/-- Each newly adjoined ambient path uses the safe successor determined by
the original endpoint paths starting strictly before it. -/
theorem complete_missing_step (a : Fin (O.width s)) (ha : ¬ F.active a)
    (k : Nat) (hk : k < h) :
    let P := F.paths B
    let E := (O.toLevelEvolution B).tail s
    O.enum (s + (k + 1)) (E.walk (P.induced F.active) a (k + 1)) =
      T.nextNode (O.enum (s + k) (E.walk (P.induced F.active) a k))
        ((B (s + k)).safe (E.walk (P.induced F.active) a k)
          (P.induced (fun b => F.active b ∧ b < a) k)) := by
  have he := (F.paths B).completion_missing F.active a ha h k hk
  have hc := congrArg (O.enum (s + (k + 1))) he
  exact hc.trans (O.target_node B (s + k) _ _)

/-- A source node before the entire original domain follows the
distinguished left path all the way to the final level. -/
theorem complete_left (a : Fin (O.width s)) (ha : ∀ b, F.active b → a < b) :
    F.complete B a = ((O.toLevelEvolution B).tail s).walk (fun _ => Prescription.empty) a h := by
  let E := (O.toLevelEvolution B).tail s
  let P := F.paths B
  have hw : ∀ k ≤ h, E.walk (P.induced F.active) a k =
      E.walk (fun _ => Prescription.empty) a k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hp := P.completion_left F.active a ha h k (by omega)
        have hg : E.walk (fun _ => Prescription.empty) a (k + 1) =
            E.target k (E.walk (fun _ => Prescription.empty) a k)
              ((E.safety k).safe (E.walk (fun _ => Prescription.empty) a k) Prescription.empty) := by
          change E.target k (E.walk (fun _ => Prescription.empty) a k)
            ((E.safety k).completedChild Prescription.empty (E.walk (fun _ => Prescription.empty) a k)) = _
          exact congrArg (E.target k (E.walk (fun _ => Prescription.empty) a k))
            ((E.safety k).completedChild_left _ _ (by intro y hy; rfl))
        have hm := congrArg (fun y => E.target k y ((E.safety k).safe y Prescription.empty)) (ih (by omega))
        exact hp.trans (hm.trans hg.symm)
  exact hw h (Nat.le_refl h)

theorem complete_descends (a : Fin (O.width s)) :
    T.Ancestor (O.enum s a) (O.enum (s + h) (F.complete B a)) := by
  have hroot := (O.shiftedEdges B s).root_node
    (((O.toLevelEvolution B).tail s).completedPaths ((F.paths B).induced F.active)) a h
  have ha := O.shifted_root_ancestor B s h (F.complete B a)
  change (O.shiftedEdges B s).root h (F.complete B a) = a at hroot
  rw [hroot] at ha
  exact ha

/-- Package the completed endpoints as a full map on the original forest. -/
noncomputable def completionMap : O.EndpointMap s h where
  endpoint a := some (F.complete B a)
  descends := by
    intro a z hz
    have he : F.complete B a = z := Option.some.inj hz
    rw [← he]
    exact F.complete_descends B a

theorem completionMap_full (a : Fin (O.width s)) :
    ∃ z, (F.completionMap B).endpoint a = some z := ⟨F.complete B a, rfl⟩

theorem completionMap_agrees (a : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (hz : F.endpoint a = some z) : (F.completionMap B).endpoint a = some z := by
  change some (F.complete B a) = some z
  rw [F.complete_agrees B a z hz]

/-- A boring endpoint map has a full boring completion on the actual forest. -/
theorem completionMap_boring (hf : F.Boring B) : (F.completionMap B).Boring B := by
  let E := (O.toLevelEvolution B).tail s
  let P := E.completedPaths ((F.paths B).induced F.active)
  have hP : ∀ a z, (F.completionMap B).endpoint a = some z → P.node a h = z := by
    intro a z hz
    change some (F.complete B a) = some z at hz
    exact Option.some.inj hz
  apply ((F.completionMap B).boring_iff_paths B P hP).2
  exact (F.paths B).completed_selection_boring F.active (F.completionMap B).active h hf

/-- Add one new completed path, leaving all other missing nodes out. -/
noncomputable def adjoin (a : Fin (O.width s)) : O.EndpointMap s h :=
  (F.completionMap B).restrict (fun b => F.active b ∨ b = a)

theorem adjoin_boring (a : Fin (O.width s)) (hf : F.Boring B) : (F.adjoin B a).Boring B :=
  (F.completionMap B).restrict_boring B (fun b => F.active b ∨ b = a) (F.completionMap_boring B hf)

theorem adjoin_agrees (a b : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (hz : F.endpoint b = some z) : (F.adjoin B a).endpoint b = some z := by
  classical
  have hb : F.active b := by
    intro hn
    rw [hz] at hn
    cases hn
  simpa [adjoin, restrict, hb] using F.completionMap_agrees B b z hz

theorem adjoin_new (a : Fin (O.width s)) :
    (F.adjoin B a).endpoint a = some (F.complete B a) := by
  classical
  simp [adjoin, restrict, completionMap]

end EndpointMap

end OrderedForest
end BoringMilliken
