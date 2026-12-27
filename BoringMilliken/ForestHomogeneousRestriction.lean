import BoringMilliken.HomogeneousRestriction
import BoringMilliken.ForestTuples

/-! # Homogeneous maps on actual forest endpoints

Convert full path maps to actual forest endpoint maps, retaining boringness
and homogeneity. The restriction by default paths now applies directly to
the endpoint maps; product-tuple transport remains a separate interface.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Read a path family as a full endpoint map in the actual forest. -/
def fullEndpointOfPaths (s h : Nat) (P : ((O.toLevelEvolution B).tail s).PathFamily) :
    O.EndpointMap s h where
  endpoint a := some (P.node a h)
  descends := by
    intro a z hz
    have he : P.node a h = z := Option.some.inj hz
    subst z
    have ha := O.shifted_root_ancestor B s h (P.node a h)
    rw [(O.shiftedEdges B s).root_node P a h] at ha
    exact ha

@[simp] theorem fullEndpointOfPaths_endpoint (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily) (a : Fin (O.width s)) :
    (O.fullEndpointOfPaths B s h P).endpoint a = some (P.node a h) := rfl

@[simp] theorem fullEndpointOfPaths_active (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily) (a : Fin (O.width s)) :
    (O.fullEndpointOfPaths B s h P).active a := by
  simp [EndpointMap.active, fullEndpointOfPaths]

/-- The full forest endpoint map is boring exactly when its chosen path
family is boring on all starting nodes. -/
theorem fullEndpointOfPaths_boring_iff (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily) :
    (O.fullEndpointOfPaths B s h P).Boring B ↔ P.Boring (fun _ => True) h := by
  have he : (O.fullEndpointOfPaths B s h P).active = (fun _ => True) := by
    funext a
    apply propext
    simp
  have hb := (O.fullEndpointOfPaths B s h P).boring_iff_paths B P (by
    intro a z hz
    exact Option.some.inj hz)
  rw [he] at hb
  exact hb

/-- If an endpoint map is full and boring, its canonical path family is
boring on all starting nodes. -/
theorem EndpointMap.fullPaths_boring {s h : Nat} (F : O.EndpointMap s h)
    (hf : ∀ a, F.active a) (hb : F.Boring B) :
    (F.paths B).Boring (fun _ => True) h := by
  have he : F.active = (fun _ => True) := by
    funext a
    apply propext
    simp [hf a]
  change (F.paths B).Boring F.active h at hb
  rw [he] at hb
  exact hb

private theorem option_some_heq {α β : Type u} {a : α} {b : β}
    (h : HEq a b) : HEq (some a) (some b) := by
  cases h
  rfl

/-- A full endpoint map agrees with the endpoints of its canonical paths. -/
theorem EndpointMap.full_endpoint_spec {s h : Nat} (F : O.EndpointMap s h)
    (hf : ∀ a, F.active a) (a : Fin (O.width s)) :
    F.endpoint a = some ((F.paths B).node a h) := by
  cases he : F.endpoint a with
  | none => exact False.elim (hf a he)
  | some z =>
      rw [F.paths_agree B a z he]
      rfl

/-- Reconstructing canonical paths from the endpoints of a full path map
does not change homogeneity. -/
theorem fullEndpointOfPaths_homogeneous_iff {κ : Type u}
    (m t h : Nat) (base : (O.toLevelEvolution B).BoringRootTuple m)
    (P : ((O.toLevelEvolution B).tail (m + t)).PathFamily)
    (hP : P.Boring (fun _ => True) h)
    (colour : (O.toLevelEvolution B).BoringRootTuple ((m + t) + h) → κ) (c : κ) :
    RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m t h base
      ((O.fullEndpointOfPaths B (m + t) h P).paths B)
      (EndpointMap.fullPaths_boring O B (O.fullEndpointOfPaths B (m + t) h P)
        (fun a => O.fullEndpointOfPaths_active B (m + t) h P a)
        ((O.fullEndpointOfPaths_boring_iff B (m + t) h P).2 hP)) colour c ↔
    RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m t h base P hP colour c := by
  let F := O.fullEndpointOfPaths B (m + t) h P
  let hFP := EndpointMap.fullPaths_boring O B F (fun a => O.fullEndpointOfPaths_active B (m + t) h P a)
    ((O.fullEndpointOfPaths_boring_iff B (m + t) h P).2 hP)
  have himage (y : (O.toLevelEvolution B).BoringRootTuple (m + t)) :
      RootTuple.image (O.toLevelEvolution B) y (F.paths B) hFP =
      RootTuple.image (O.toLevelEvolution B) y P hP := by
    apply Subtype.ext
    funext a
    exact F.paths_agree B (y.1 a) (P.node (y.1 a) h) rfl
  constructor
  · intro hh y hy
    have hc := hh y hy
    rw [himage] at hc
    exact hc
  · intro hh y hy
    have hc := hh y hy
    rw [himage]
    exact hc

/-- Restriction by default paths produces a full boring endpoint map on
the actual forest, homogeneous above the same base in the same color. -/
theorem endpoint_homogeneous_restrict_default {κ : Type u} (m s t h : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple m)
    (F : O.EndpointMap (m + (s + t)) h) (hFfull : ∀ a, F.active a) (hF : F.Boring B)
    (colour : (O.toLevelEvolution B).BoringRootTuple ((m + (s + t)) + h) → κ) (c : κ)
    (hh : RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m (s + t) h base
      (F.paths B) (EndpointMap.fullPaths_boring O B F hFfull hF) colour c) :
    ∃ (G : O.EndpointMap (m + s) (t + h)) (hG : G.Boring B) (hGfull : ∀ a, G.active a),
      (∀ a : Fin (O.width (m + s)),
        HEq (G.endpoint a)
          (F.endpoint (castIndex (O.toLevelEvolution B) (Nat.add_assoc m s t)
            (((O.toLevelEvolution B).tail (m + s)).defaultPath a t)))) ∧
      RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m s (t + h) base
        (G.paths B) (EndpointMap.fullPaths_boring O B G hGfull hG)
        (fun z => colour (RootTuple.castBoringLevel (by omega) z)) c := by
  obtain ⟨R, hR, hends, hRhom⟩ := RootTuple.homogeneous_restrict_default
    (O.toLevelEvolution B) (O.parentEdges B) m s t h base (F.paths B)
    (EndpointMap.fullPaths_boring O B F hFfull hF) colour c hh
  let G := O.fullEndpointOfPaths B (m + s) (t + h) R
  have hG : G.Boring B := (O.fullEndpointOfPaths_boring_iff B (m + s) (t + h) R).2 hR
  have hGfull : ∀ a, G.active a := fun a => O.fullEndpointOfPaths_active B (m + s) (t + h) R a
  refine ⟨G, hG, hGfull, ?_, ?_⟩
  · intro a
    let x := castIndex (O.toLevelEvolution B) (Nat.add_assoc m s t)
      (((O.toLevelEvolution B).tail (m + s)).defaultPath a t)
    rw [EndpointMap.full_endpoint_spec O B F hFfull x]
    change HEq (some (R.node a (t + h))) (some ((F.paths B).node x h))
    exact option_some_heq (hends a)
  · apply (O.fullEndpointOfPaths_homogeneous_iff B m s (t + h) base R hR
      (fun z => colour (RootTuple.castBoringLevel (by omega) z)) c).2
    exact hRhom

/-- Existence of a full homogeneous map represented by actual forest
endpoints. -/
def EndpointHasHomogeneous {κ : Type u} (m : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple m)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (t : Nat) (c : κ) : Prop :=
  ∃ (h : Nat) (F : O.EndpointMap (m + t) h) (hF : F.Boring B) (hf : ∀ a, F.active a),
    RootTuple.Homogeneous (O.toLevelEvolution B) (O.parentEdges B) m t h base
      (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF) (colour ((m + t) + h)) c

/-- Path-family witnesses and full endpoint-map witnesses have the same
homogeneity property. -/
theorem endpointHasHomogeneous_iff {κ : Type u} (m : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple m)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (t : Nat) (c : κ) :
    O.EndpointHasHomogeneous B m base colour t c ↔
      RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B) m base colour t c := by
  constructor
  · rintro ⟨h, F, hF, hf, hh⟩
    exact ⟨h, F.paths B, EndpointMap.fullPaths_boring O B F hf hF, hh⟩
  · rintro ⟨h, P, hP, hh⟩
    let F := O.fullEndpointOfPaths B (m + t) h P
    have hF : F.Boring B := (O.fullEndpointOfPaths_boring_iff B (m + t) h P).2 hP
    have hf : ∀ a, F.active a := fun a => O.fullEndpointOfPaths_active B (m + t) h P a
    refine ⟨h, F, hF, hf, ?_⟩
    exact (O.fullEndpointOfPaths_homogeneous_iff B m t h base P hP (colour ((m + t) + h)) c).2 hh

/-- Restriction to an earlier source level preserves endpoint-map
homogeneity and its color. -/
theorem endpointHasHomogeneous_down {κ : Type u} (m : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple m)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    {s t : Nat} (hst : s ≤ t) (c : κ) (hh : O.EndpointHasHomogeneous B m base colour t c) :
    O.EndpointHasHomogeneous B m base colour s c := by
  apply (O.endpointHasHomogeneous_iff B m base colour s c).2
  exact RootTuple.hasHomogeneous_down (O.toLevelEvolution B) (O.parentEdges B) m base colour hst c
    ((O.endpointHasHomogeneous_iff B m base colour t c).1 hh)

/-- Cofinally many full homogeneous endpoint maps have one color that
works at every source level above the same base. -/
theorem endpoint_cofinal_homogeneous_one_colour {κ : Type u} [Fintype κ] (m : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple m)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (hcof : ∀ t, ∃ t', t ≤ t' ∧ ∃ c, O.EndpointHasHomogeneous B m base colour t' c) :
    ∃ c, ∀ t, O.EndpointHasHomogeneous B m base colour t c := by
  apply HLDiagonal.cofinal_one_colour (fun t c => O.EndpointHasHomogeneous B m base colour t c)
  · intro s t c hst hh
    exact O.endpointHasHomogeneous_down B m base colour hst c hh
  · exact hcof

end OrderedForest
end BoringMilliken
