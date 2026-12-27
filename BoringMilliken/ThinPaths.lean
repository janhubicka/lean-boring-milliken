import BoringMilliken.ForestThinning
import BoringMilliken.RootTuples
import BoringMilliken.PathFamilyTail

/-! # Sampling actual paths at retained levels

This module compares the thinned evolution directly to the original forest
evolution. It does not assume the boring Halpern--Läuchli theorem.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Restrict every original path to the specified retained levels. -/
def thinPathFamily (jump : Nat → Nat) (P : (O.toLevelEvolution B).PathFamily) :
    (O.thinEvolution B 0 jump).PathFamily where
  node a k := P.node a (retainedLevel 0 jump k)
  child a k := ⟨P.node a (retainedLevel 0 jump (k + 1)), by
    change ((O.parentEdges B).tail (retainedLevel 0 jump k)).root (jump k)
      (P.node a (retainedLevel 0 jump k + jump k)) = P.node a (retainedLevel 0 jump k)
    exact (O.parentEdges B).root_segment P a (retainedLevel 0 jump k) (jump k)⟩
  start := P.start
  step := by intro a k; rfl

theorem thinPathFamily_node (jump : Nat → Nat) (P : (O.toLevelEvolution B).PathFamily)
    (a : Fin (O.width 0)) (k : Nat) :
    (O.thinPathFamily B jump P).node a k = P.node a (retainedLevel 0 jump k) := rfl

/-- The sampled gap map has exactly the original path endpoints. -/
theorem thinPathFamily_endpoint (jump : Nat → Nat) (P : (O.toLevelEvolution B).PathFamily)
    (active : Fin (O.width 0) → Prop) (a : Fin (O.width 0)) (ha : active a) (k : Nat) :
    (O.thinEndpointMap B 0 jump k ((O.thinPathFamily B jump P).induced active k)).endpoint
      (P.node a (retainedLevel 0 jump k)) = some (P.node a (retainedLevel 0 jump (k + 1))) := by
  have h := (O.thinPathFamily B jump P).induced_selected active a ha k
  change ((O.thinPathFamily B jump P).induced active k)
    (P.node a (retainedLevel 0 jump k)) = some _ at h
  change Option.map Subtype.val ((O.thinPathFamily B jump P).induced active k
    (P.node a (retainedLevel 0 jump k))) = _
  rw [h]
  rfl

/-- The gap map's domain is exactly the set reached by the selected paths. -/
theorem thinPathFamily_active_iff (jump : Nat → Nat) (P : (O.toLevelEvolution B).PathFamily)
    (active : Fin (O.width 0) → Prop) (k : Nat)
    (x : Fin (O.width (retainedLevel 0 jump k))) :
    (O.thinEndpointMap B 0 jump k ((O.thinPathFamily B jump P).induced active k)).active x ↔
      ∃ a, active a ∧ P.node a (retainedLevel 0 jump k) = x := by
  let f := (O.thinPathFamily B jump P).induced active k
  have hmap : (Option.map Subtype.val (f x) ≠ none) ↔ f x ≠ none := by
    cases h : f x <;> simp [Option.map]
  change (Option.map Subtype.val (f x) ≠ none) ↔ _
  exact hmap.trans ((O.thinPathFamily B jump P).induced_domain active k x)

/-- A sampled basic map follows each selected thinned path to its next node. -/
theorem thinEndpointMap_induced_selected (jump : Nat → Nat)
    (Q : (O.thinEvolution B 0 jump).PathFamily)
    (active : Fin (O.width 0) → Prop) (a : Fin (O.width 0)) (ha : active a) (k : Nat) :
    (O.thinEndpointMap B 0 jump k (Q.induced active k)).endpoint (Q.node a k) =
      some (Q.node a (k + 1)) := by
  have h := Q.induced_selected active a ha k
  change Option.map Subtype.val (Q.induced active k (Q.node a k)) = _
  rw [h]
  exact congrArg some (Q.step a k).symm

/-- A boring original family remains boring across each sampled gap. -/
theorem thinPathFamily_gap_boring (jump : Nat → Nat) (P : (O.toLevelEvolution B).PathFamily)
    (active : Fin (O.width 0) → Prop) (k : Nat)
    (hf : P.Boring active (retainedLevel 0 jump (k + 1))) :
    ((O.thinEvolution B 0 jump).safety k).boring
      ((O.thinPathFamily B jump P).induced active k) := by
  let s := retainedLevel 0 jump k
  let F := O.thinEndpointMap B 0 jump k ((O.thinPathFamily B jump P).induced active k)
  let Q := P.tailCompletion active s
  have hQ : Q.Boring (fun _ => True) (jump k) := by
    apply P.tailCompletion_boring active s (jump k) (fun _ => True)
    exact hf
  have hF : F.Boring B := by
    apply (F.boring_iff_paths B Q ?_).2
    · exact Q.boring_restrict (fun _ => True) F.active (jump k) hQ (by intro x hx; trivial)
    · intro x z hxz
      have hactive : F.active x := by
        intro hn
        rw [hxz] at hn
        cases hn
      obtain ⟨a, ha, hax⟩ := (O.thinPathFamily_active_iff B jump P active k x).1 hactive
      have hend := O.thinPathFamily_endpoint B jump P active a ha k
      rw [hax] at hend
      have hz : z = P.node a (retainedLevel 0 jump (k + 1)) :=
        Option.some.inj (hxz.symm.trans hend)
      rw [← hax, hz]
      exact P.tailCompletion_node active s a ha (jump k)
  exact (O.thin_boring_iff B 0 jump k _).2 hF

/-- Sampling a boring original family along positive retained gaps preserves
joint boringness on every selected set of roots. -/
theorem thinPathFamily_boring (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (P : (O.toLevelEvolution B).PathFamily) (active : Fin (O.width 0) → Prop)
    (n : Nat) (hf : P.Boring active (retainedLevel 0 jump n)) :
    (O.thinPathFamily B jump P).Boring active n := by
  intro k hk
  apply O.thinPathFamily_gap_boring B jump P active k
  intro j hjj
  apply hf j
  exact lt_of_lt_of_le hjj ((retainedLevel_strict 0 jump hj).monotone (by omega))

/-- A boring original root tuple on a retained level is boring in the
thinned evolution. The reverse implication is a separate construction. -/
theorem thinRootTuple_boring_of_original (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) (x : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump n))
    (hx : RootTuple.Boring (O.toLevelEvolution B) x) :
    RootTuple.Boring (O.thinEvolution B 0 jump) x := by
  obtain ⟨P, hp, hb⟩ := hx
  refine ⟨O.thinPathFamily B jump P, ?_, O.thinPathFamily_boring B jump hj P (fun _ => True) n hb⟩
  intro a
  exact hp a

/-- A finite boring family in the thinned system lifts to original paths,
with the same endpoints on every selected root. -/
theorem thinPathFamily_lift (jump : Nat → Nat)
    (Q : (O.thinEvolution B 0 jump).PathFamily) (active : Fin (O.width 0) → Prop) :
    ∀ n, Q.Boring active n → ∃ P : (O.toLevelEvolution B).PathFamily,
      P.Boring active (retainedLevel 0 jump n) ∧
      ∀ a, active a → P.node a (retainedLevel 0 jump n) = Q.node a n := by
  let E := O.toLevelEvolution B
  intro n
  induction n with
  | zero =>
      intro hQ
      let P := E.completedPaths (fun _ => Prescription.empty)
      refine ⟨P, ?_, ?_⟩
      · intro k hk
        change k < 0 at hk
        omega
      · intro a ha
        exact (P.start a).trans (Q.start a).symm
  | succ n ih =>
      intro hQ
      have hQn : Q.Boring active n := by
        intro k hk
        exact hQ k (by omega)
      obtain ⟨P, hP, hp⟩ := ih hQn
      let s := retainedLevel 0 jump n
      let F := O.thinEndpointMap B 0 jump n (Q.induced active n)
      have hF : F.Boring B := (O.thin_boring_iff B 0 jump n _).1 (hQ n (by omega))
      have hend (a : Fin (O.width 0)) (ha : active a) :
          F.endpoint (Q.node a n) = some (Q.node a (n + 1)) :=
        O.thinEndpointMap_induced_selected B jump Q active a ha n
      have hdom (a : Fin (O.width 0)) (ha : active a) : F.active (P.node a s) := by
        rw [hp a ha]
        intro hn
        rw [hend a ha] at hn
        cases hn
      have hcomp : E.compDomain P s active F.active = active := by
        funext a
        apply propext
        constructor
        · intro h; exact h.1
        · intro ha; exact ⟨ha, hdom a ha⟩
      obtain ⟨R, hR, hRend⟩ := E.compose_paths P s (F.paths B) active F.active (jump n) hP hF
      refine ⟨R, ?_, ?_⟩
      · rw [← hcomp]
        exact hR
      · intro a ha
        have he := hRend a ⟨ha, hdom a ha⟩
        rw [hp a ha] at he
        exact he.trans (F.paths_agree B (Q.node a n) (Q.node a (n + 1)) (hend a ha))

/-- Boring root tuples agree on every retained level. -/
theorem thinRootTuple_boring_iff_original (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) (x : (O.toLevelEvolution B).RootTuple (retainedLevel 0 jump n)) :
    RootTuple.Boring (O.thinEvolution B 0 jump) x ↔
      RootTuple.Boring (O.toLevelEvolution B) x := by
  constructor
  · rintro ⟨Q, hQ, hb⟩
    obtain ⟨P, hp, he⟩ := O.thinPathFamily_lift B jump Q (fun _ => True) n hb
    refine ⟨P, ?_, hp⟩
    intro a
    exact (he a trivial).trans (hQ a)
  · exact O.thinRootTuple_boring_of_original B jump hj n x

end OrderedForest
end BoringMilliken
