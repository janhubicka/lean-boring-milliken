import BoringMilliken.ForestEndpoints
import BoringMilliken.PathComposition

/-! # Composition of endpoint-defined forest maps

Composition is ordinary partial-function composition, with a cast only
for reassociating level indices. Boring maps remain boring under
composition, and the zero-gap identity is a full boring map.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Reassociate two successive shifts of the same ambient evolution. -/
noncomputable def alignTailPaths (s h : Nat)
    (Q : ((O.toLevelEvolution B).tail (s + h)).PathFamily) :
    (((O.toLevelEvolution B).tail s).tail h).PathFamily :=
  ((O.toLevelEvolution B).tail_tail s h).symm ▸ Q

theorem alignTailPaths_boring (s h j : Nat)
    (Q : ((O.toLevelEvolution B).tail (s + h)).PathFamily)
    (C : Fin (O.width (s + h)) → Prop) (hq : Q.Boring C j) :
    (O.alignTailPaths B s h Q).Boring C j := by
  exact LevelEvolution.transport_path_boring ((O.toLevelEvolution B).tail_tail s h) Q C C HEq.rfl j hq

theorem alignTailPaths_node (s h : Nat)
    (Q : ((O.toLevelEvolution B).tail (s + h)).PathFamily)
    (z : Fin (O.width (s + h))) (k : Nat) : HEq ((O.alignTailPaths B s h Q).node z k) (Q.node z k) := by
  exact LevelEvolution.transport_path_node ((O.toLevelEvolution B).tail_tail s h) Q z z HEq.rfl k

namespace EndpointMap
variable {O} {s h j : Nat} (F : O.EndpointMap s h) (G : O.EndpointMap (s + h) j)

/-- Initial points at which the second map is defined on the first image. -/
def composeDomain : Fin (O.width s) → Prop := fun a =>
  F.active a ∧ G.active ((F.paths B).node a h)

/-- The full path family obtained by gluing the two partial path systems. -/
noncomputable def composedPaths : ((O.toLevelEvolution B).tail s).PathFamily :=
  let E := (O.toLevelEvolution B).tail s
  E.completedPaths (E.gluedMaps (F.paths B) h (O.alignTailPaths B s h (G.paths B)) F.active G.active)

/-- The partial map obtained by applying the first endpoint map and then the second. -/
noncomputable def compose : O.EndpointMap s (h + j) := by
  classical
  exact
    { endpoint := fun a => if F.composeDomain B G a then some ((F.composedPaths B G).node a (h + j)) else none
      descends := by
        intro a z hz
        by_cases ha : F.composeDomain B G a
        · simp only [ha, ite_true] at hz
          have he : (F.composedPaths B G).node a (h + j) = z := Option.some.inj hz
          subst z
          have hroot := (O.shiftedEdges B s).root_node (F.composedPaths B G) a (h + j)
          have hx := O.shifted_root_ancestor B s (h + j) ((F.composedPaths B G).node a (h + j))
          rw [hroot] at hx
          exact hx
        · simp [ha] at hz }

theorem composedPaths_boring (hf : F.Boring B) (hg : G.Boring B) :
    (F.composedPaths B G).Boring (F.composeDomain B G) (h + j) := by
  have hQ : (O.alignTailPaths B s h (G.paths B)).Boring G.active j :=
    O.alignTailPaths_boring B s h j (G.paths B) G.active hg
  exact ((O.toLevelEvolution B).tail s).glued_completed_boring (F.paths B) h
    (O.alignTailPaths B s h (G.paths B)) F.active G.active j hf hQ

theorem compose_boring (hf : F.Boring B) (hg : G.Boring B) : (F.compose B G).Boring B := by
  classical
  have hp : ∀ a z, (F.compose B G).endpoint a = some z → (F.composedPaths B G).node a (h + j) = z := by
    intro a z hz
    by_cases ha : F.composeDomain B G a
    · simp only [compose, ha, ite_true] at hz
      exact Option.some.inj hz
    · simp [compose, ha] at hz
  have hsub : ∀ a, (F.compose B G).active a → F.composeDomain B G a := by
    intro a ha
    by_cases hb : F.composeDomain B G a
    · exact hb
    · simp [EndpointMap.active, compose, hb] at ha
  apply ((F.compose B G).boring_iff_paths B (F.composedPaths B G) hp).2
  exact (F.composedPaths B G).boring_restrict (F.composeDomain B G) (F.compose B G).active (h + j)
    (F.composedPaths_boring B G hf hg) hsub

theorem compose_some (a : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (w : Fin (O.width ((s + h) + j))) (hf : F.endpoint a = some z) (hg : G.endpoint z = some w) :
    (F.compose B G).endpoint a = some (cast (congrArg (fun n => Fin (O.width n)) (Nat.add_assoc s h j)) w) := by
  classical
  have hFa : F.active a := by
    intro hn
    rw [hf] at hn
    cases hn
  have hGa : G.active z := by
    intro hn
    rw [hg] at hn
    cases hn
  have hmid := F.paths_agree B a z hf
  have hdom : F.composeDomain B G a := ⟨hFa, by rw [hmid]; exact hGa⟩
  have he := ((O.toLevelEvolution B).tail s).glued_after_agrees (F.paths B) h
    (O.alignTailPaths B s h (G.paths B)) F.active G.active a hdom j
  change (F.composedPaths B G).node a (h + j) = (O.alignTailPaths B s h (G.paths B)).node ((F.paths B).node a h) j at he
  rw [hmid] at he
  have ht := O.alignTailPaths_node B s h (G.paths B) z j
  have hfinal : HEq ((O.alignTailPaths B s h (G.paths B)).node z j) w := ht.trans (heq_of_eq (G.paths_agree B z w hg))
  have hcast : HEq (cast (congrArg (fun n => Fin (O.width n)) (Nat.add_assoc s h j)) w) w := cast_heq _ _
  have hq : (O.alignTailPaths B s h (G.paths B)).node z j = cast (congrArg (fun n => Fin (O.width n)) (Nat.add_assoc s h j)) w :=
    eq_of_heq (hfinal.trans hcast.symm)
  simp [compose, hdom, he, hq]

theorem compose_none_left (a : Fin (O.width s)) (hf : F.endpoint a = none) :
    (F.compose B G).endpoint a = none := by
  classical
  have hn : ¬ F.composeDomain B G a := fun ha => ha.1 hf
  simp [compose, hn]

theorem compose_none_right (a : Fin (O.width s)) (z : Fin (O.width (s + h)))
    (hf : F.endpoint a = some z) (hg : G.endpoint z = none) :
    (F.compose B G).endpoint a = none := by
  classical
  have hn : ¬ F.composeDomain B G a := by
    intro ha
    change F.active a ∧ G.active ((F.paths B).node a h) at ha
    have hmid := F.paths_agree B a z hf
    rw [hmid] at ha
    exact ha.2 hg
  simp [compose, hn]

/-- The endpoint function is ordinary partial-map composition, with only
the unavoidable reassociation of the ambient level index. -/
theorem compose_endpoint (a : Fin (O.width s)) :
    (F.compose B G).endpoint a =
      (F.endpoint a).bind (fun z => (G.endpoint z).map
        (fun w => cast (congrArg (fun n => Fin (O.width n)) (Nat.add_assoc s h j)) w)) := by
  cases hf : F.endpoint a with
  | none =>
      simpa [hf] using F.compose_none_left B G a hf
  | some z =>
      cases hg : G.endpoint z with
      | none => simpa [hf, hg] using F.compose_none_right B G a z hf hg
      | some w => simpa [hf, hg] using F.compose_some B G a z w hf hg

theorem compose_active (a : Fin (O.width s)) :
    (F.compose B G).active a ↔ ∃ z, F.endpoint a = some z ∧ G.active z := by
  classical
  unfold EndpointMap.active
  rw [F.compose_endpoint B G a]
  cases hf : F.endpoint a with
  | none => simp
  | some z =>
      cases hg : G.endpoint z with
      | none => simp [hg]
      | some w => simp [hg]

/-- Although its construction uses completions, the composite endpoint map
does not depend on which ordered-safe system supplies those completions. -/
theorem compose_endpoint_independent (B' : O.BoringSystem) :
    (F.compose B G).endpoint = (F.compose B' G).endpoint := by
  funext a
  rw [F.compose_endpoint B G a, F.compose_endpoint B' G a]

end EndpointMap

/-- The identity on any ambient level is a full boring extension map. -/
def identityEndpoint (s : Nat) : O.EndpointMap s 0 where
  endpoint a := some a
  descends := by
    intro a z hz
    have he : a = z := Option.some.inj hz
    subst z
    exact T.ancestor_refl (O.enum s a)

theorem identityEndpoint_boring (s : Nat) : (O.identityEndpoint s).Boring B := by
  intro k hk
  omega

theorem identityEndpoint_full (s : Nat) (a : Fin (O.width s)) :
    (O.identityEndpoint s).endpoint a = some a := rfl

end OrderedForest
end BoringMilliken
