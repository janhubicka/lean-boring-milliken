import BoringMilliken.LongMaps

/-! # Reconstructing paths from endpoint maps

An ordered level system with parent edges admits paths to precisely the
nodes with a given decoded source. When edges are injective, the endpoints
uniquely determine all intermediate basic maps and their boringness.
-/

universe u v

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- A way to decode the parent and child edge of every node after level 0. -/
structure ParentEdges where
  parent : (k : Nat) → Fin (E.width (k + 1)) → Fin (E.width k)
  child : (k : Nat) → (y : Fin (E.width (k + 1))) → E.child k (parent k y)
  target_eq : ∀ k y, E.target k (parent k y) (child k y) = y

namespace ParentEdges
variable {E} (D : E.ParentEdges)

def root : (h : Nat) → Fin (E.width h) → Fin (E.width 0)
  | 0, z => z
  | h + 1, z => root h (D.parent h z)

/-- The decoder's parent is forced by the order of the child blocks. -/
theorem parent_target (k : Nat) (x : Fin (E.width k)) (v : E.child k x) :
    D.parent k (E.target k x v) = x := by
  let y := E.target k x v
  have he := D.target_eq k y
  by_cases hp : D.parent k y = x
  · exact hp
  · have hc : D.parent k y < x ∨ x < D.parent k y := by omega
    cases hc with
    | inl h =>
        have hl := E.target_order k _ _ h (D.child k y) v
        rw [he] at hl
        dsimp [y] at hl
        omega
    | inr h =>
        have hl := E.target_order k _ _ h v (D.child k y)
        rw [he] at hl
        dsimp [y] at hl
        omega

/-- Every path starts at the decoded ancestor of each of its nodes. -/
theorem root_node (P : E.PathFamily) (a : Fin (E.width 0)) (k : Nat) :
    D.root k (P.node a k) = a := by
  induction k with
  | zero => exact P.start a
  | succ k ih =>
      change D.root k (D.parent k (P.node a (k + 1))) = a
      rw [P.step, D.parent_target]
      exact ih

/-- In a parent-decoded level system the endpoint determines every earlier
node of a path. -/
theorem node_eq_of_end (D : E.ParentEdges) (P Q : E.PathFamily) (a : Fin (E.width 0)) :
    ∀ h, P.node a h = Q.node a h → ∀ k ≤ h, P.node a k = Q.node a k := by
  intro h
  induction h with
  | zero =>
      intro he k hk
      have hk0 : k = 0 := by omega
      subst k
      exact he
  | succ h ih =>
      intro he k hk
      have hp : D.parent h (P.node a (h + 1)) = P.node a h := by
        rw [P.step, D.parent_target]
      have hq : D.parent h (Q.node a (h + 1)) = Q.node a h := by
        rw [Q.step, D.parent_target]
      have hprev : P.node a h = Q.node a h := hp.symm.trans ((congrArg (D.parent h) he).trans hq)
      by_cases hlast : k = h + 1
      · subst k; exact he
      · exact ih hprev k (by omega)

private theorem some_heq {α β : Type u} {a : α} {b : β} (hab : HEq a b) :
    HEq (some a) (some b) := by
  cases hab
  rfl

private theorem dependent_apply_heq {α : Type u} {β : α → Type v} (f : ∀ x, β x)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

/-- When edges have unique names, endpoint agreement determines every
intermediate basic map, independently of how the paths were chosen. -/
theorem induced_eq_of_endpoints (D : E.ParentEdges) (P Q : E.PathFamily)
    (active : Fin (E.width 0) → Prop) (h : Nat)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2))
    (hend : ∀ a, active a → P.node a h = Q.node a h)
    (k : Nat) (hk : k < h) : P.induced active k = Q.induced active k := by
  funext y
  by_cases hp : P.induced active k y = none
  · by_cases hq : Q.induced active k y = none
    · rw [hp, hq]
    · exfalso
      obtain ⟨a, ha, hay⟩ := (Q.induced_domain active k y).1 hq
      have hn := D.node_eq_of_end P Q a h (hend a ha) k (by omega)
      have hn' : P.node a k = y := hn.trans hay
      exact ((P.induced_domain active k y).2 ⟨a, ha, hn'⟩) hp
  · obtain ⟨a, ha, hay⟩ := (P.induced_domain active k y).1 hp
    have hn := D.node_eq_of_end P Q a h (hend a ha) k (by omega)
    have hnnext := D.node_eq_of_end P Q a h (hend a ha) (k + 1) (by omega)
    have htarget : E.target k (P.node a k) (P.child a k) =
        E.target k (Q.node a k) (Q.child a k) :=
      (P.step a k).symm.trans (hnnext.trans (Q.step a k))
    have hpair : (⟨P.node a k, P.child a k⟩ : Σ x : Fin (E.width k), E.child k x) =
        ⟨Q.node a k, Q.child a k⟩ := hE k htarget
    have hc : HEq (P.child a k) (Q.child a k) := (Sigma.mk.inj hpair).2
    have hpv := P.induced_selected active a ha k
    have hqv := Q.induced_selected active a ha k
    have hleft := dependent_apply_heq (P.induced active k) hay
    have hright := dependent_apply_heq (Q.induced active k) (hn.symm.trans hay)
    exact eq_of_heq (hleft.symm.trans
      ((heq_of_eq hpv).trans ((some_heq hc).trans ((heq_of_eq hqv).symm.trans hright))))

/-- Boringness of a finite long map is independent of the chosen paths
whenever the paths have the same endpoints. -/
theorem boring_iff_of_endpoints (D : E.ParentEdges) (P Q : E.PathFamily)
    (active : Fin (E.width 0) → Prop) (h : Nat)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2))
    (hend : ∀ a, active a → P.node a h = Q.node a h) :
    P.Boring active h ↔ Q.Boring active h := by
  constructor
  · intro hp k hk
    rw [← D.induced_eq_of_endpoints P Q active h hE hend k hk]
    exact hp k hk
  · intro hq k hk
    rw [D.induced_eq_of_endpoints P Q active h hE hend k hk]
    exact hq k hk

end ParentEdges

/-- Change just one basic prescription at one stage. -/
def replaceAt (f : E.Maps) (h : Nat) (x : Fin (E.width h)) (v : E.child h x) : E.Maps :=
  fun k => if hk : h = k then hk ▸ (f h).insert x v else f k

@[simp] theorem replaceAt_same (f : E.Maps) (h : Nat) (x : Fin (E.width h)) (v : E.child h x) :
    E.replaceAt f h x v h = (f h).insert x v := by simp [replaceAt]

theorem replaceAt_other (f : E.Maps) (h : Nat) (x : Fin (E.width h)) (v : E.child h x)
    (k : Nat) (hk : h ≠ k) : E.replaceAt f h x v k = f k := by simp [replaceAt, hk]

theorem walk_eq_until (f g : E.Maps) (h : Nat) (he : ∀ k < h, f k = g k)
    (a : Fin (E.width 0)) (k : Nat) (hk : k ≤ h) : E.walk f a k = E.walk g a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [E.walk_succ, E.walk_succ, ih (by omega)]
      unfold transition
      rw [he k (by omega)]

namespace ParentEdges
variable {E} (D : E.ParentEdges)

/-- Every node has an infinite extension path from its decoded initial node.
No boringness is claimed here. -/
theorem exists_route : ∀ h (z : Fin (E.width h)),
    ∃ f : E.Maps, E.walk f (D.root h z) h = z := by
  intro h
  induction h with
  | zero => intro z; exact ⟨fun _ => Prescription.empty, rfl⟩
  | succ h ih =>
      intro z
      let p := D.parent h z
      let v := D.child h z
      obtain ⟨f, hf⟩ := ih p
      let g := E.replaceAt f h p v
      refine ⟨g, ?_⟩
      have he : ∀ k < h, f k = g k := by
        intro k hk
        symm
        exact E.replaceAt_other f h p v k (by omega)
      have hp : E.walk g (D.root (h + 1) z) h = p := by
        change E.walk g (D.root h p) h = p
        rw [← E.walk_eq_until f g h he (D.root h p) h (by omega)]
        exact hf
      rw [E.walk_succ]
      unfold transition
      rw [hp]
      have hv : g h p = some v := by simp [g]
      rw [(E.safety h).completedChild_agrees (g h) p v hv]
      exact D.target_eq h z

noncomputable def route (h : Nat) (z : Fin (E.width h)) : E.Maps :=
  Classical.choose (D.exists_route h z)

theorem route_spec (h : Nat) (z : Fin (E.width h)) :
    E.walk (D.route h z) (D.root h z) h = z :=
  Classical.choose_spec (D.exists_route h z)

end ParentEdges

/-- Assemble independently chosen complete paths, one from each start.
Their children are still distinct at every level by ordered coherence. -/
noncomputable def assemble (frames : Fin (E.width 0) → E.Maps) : E.PathFamily where
  node a := E.walk (frames a) a
  child a k := (E.safety k).completedChild ((frames a) k) (E.walk (frames a) a k)
  start := by intro a; rfl
  step := by intro a k; rfl

namespace ParentEdges
variable {E} (D : E.ParentEdges)

/-- Turn an endpoint-defined partial map into paths, provided each endpoint
decodes back to its prescribed starting node. -/
noncomputable def endpointPaths (h : Nat) (f : Fin (E.width 0) → Option (Fin (E.width h))) :
    E.PathFamily :=
  E.assemble (fun a => match f a with
    | none => fun _ => Prescription.empty
    | some z => D.route h z)

theorem endpointPaths_spec (h : Nat) (f : Fin (E.width 0) → Option (Fin (E.width h)))
    (a : Fin (E.width 0)) (z : Fin (E.width h)) (hf : f a = some z)
    (hz : D.root h z = a) : (D.endpointPaths h f).node a h = z := by
  change E.walk (match f a with | none => fun _ => Prescription.empty | some y => D.route h y) a h = z
  rw [hf]
  rw [← hz]
  exact D.route_spec h z

end ParentEdges
end LevelEvolution
end BoringMilliken
