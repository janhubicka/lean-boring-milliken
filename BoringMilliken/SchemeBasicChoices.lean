import BoringMilliken.SchemeBlockPaths

/-! # Common boring basic maps on skipped levels -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- A full boring basic map on an absolute level. Its restriction to the
range of a preceding full map is a permissible omitted-level map. -/
structure BasicChoice (t : Nat) where
  child : (x : Fin (O.width t)) → O.Child t x
  boring : ((O.toLevelEvolution B).safety t).boring (fun x => some (child x))

namespace BasicChoice
variable {O B} {t : Nat} (p : O.BasicChoice B t)

def image (x : Fin (O.width t)) : Fin (O.width (t+1)) :=
  (O.toLevelEvolution B).target t x (p.child x)

theorem image_ancestor (x : Fin (O.width t)) :
    T.Ancestor (O.enum t x) (O.enum (t+1) (p.image x)) := by
  change T.Ancestor (O.enum t x) (O.enum (t+1) ((O.toLevelEvolution B).target t x (p.child x)))
  rw [O.target_node B]
  exact T.ancestor_next _ _

end BasicChoice

/-- The actual path through an arbitrary absolute shift. -/
theorem shiftedPath_ancestor (s : Nat) (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (a : Fin (O.width s)) (k l : Nat) (hkl : k ≤ l) :
    T.Ancestor (O.enum (s+k) (P.node a k)) (O.enum (s+l) (P.node a l)) := by
  induction l, hkl using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ l hkl ih =>
    have h : O.enum (s+(l+1)) (P.node a (l+1)) =
        T.nextNode (O.enum (s+l) (P.node a l)) (P.child a l) := by
      exact (congrArg (O.enum (s+(l+1))) (P.step a l)).trans (O.target_node B (s+l) _ _)
    rw [h]
    exact T.ancestor_trans ih (T.ancestor_next _ _)

variable {O B}
namespace EndpointMap

/-- At every level strictly inside a boring partial map, complete the
basic map simultaneously on the entire level while preserving each
active path. This includes the case of an empty prescribed domain. -/
theorem exists_basicChoice_at_offset {s h : Nat} (F : O.EndpointMap s h)
    (hf : F.Boring B) (k : Nat) (hk : k < h) :
    ∃ p : O.BasicChoice B (s+k), ∀ a : Fin (O.width s), F.active a →
      p.image ((F.paths B).node a k) = (F.paths B).node a (k+1) := by
  let P := F.paths B
  let C := ((O.toLevelEvolution B).tail s).safety k
  let f := P.induced F.active k
  let p : O.BasicChoice B (s+k) :=
    ⟨C.completedChild f, by
      have hb := C.complete_boring f (hf k hk)
      have he : (fun x => some (C.completedChild f x)) = C.complete f :=
        funext (fun x => (C.completedChild_spec f x).symm)
      change C.boring (fun x => some (C.completedChild f x))
      exact he.symm ▸ hb⟩
  refine ⟨p,?_⟩
  intro a ha
  have he : C.completedChild f (P.node a k) = P.child a k := by
    have hc := C.completedChild_spec f (P.node a k)
    have hpres := P.induced_selected F.active a ha k
    have h' := C.complete_extends f (P.node a k) (P.child a k) hpres
    rw [hc] at h'
    exact Option.some.inj h'
  change ((O.toLevelEvolution B).tail s).target k (P.node a k)
    (C.completedChild f (P.node a k)) = P.node a (k+1)
  rw [he]
  exact (P.step a k).symm

/-- The same completion, stated in absolute ambient levels and using only
the prescribed endpoint, independently of any chosen continuation. -/
theorem exists_basicChoice_preserving_endpoints {s h : Nat} (F : O.EndpointMap s h)
    (hf : F.Boring B) (t : Nat) (hs : s ≤ t) (ht : t < s+h) :
    ∃ p : O.BasicChoice B t, ∀ a z, F.endpoint a = some z →
      p.image (O.ancestorIndex B t (s+h) ht.le z) =
        O.ancestorIndex B (t+1) (s+h) (by omega) z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  have hk : k < h := by omega
  obtain ⟨p,hp⟩ := F.exists_basicChoice_at_offset hf k hk
  refine ⟨p,?_⟩
  intro a z hz
  have ha : F.active a := by simp [EndpointMap.active,hz]
  have he (j : Nat) (hj : j ≤ h) :
      O.ancestorIndex B (s+j) (s+h) (by omega) z = (F.paths B).node a j := by
    apply O.ancestorIndex_unique
    have hc := O.shiftedPath_ancestor B s (F.paths B) a j h hj
    have hend := F.paths_agree B a z hz
    exact (congrArg (O.enum (s+h)) hend) ▸ hc
  change p.image (O.ancestorIndex B (s+k) (s+h) ht.le z) =
    O.ancestorIndex B (s+(k+1)) (s+h) _ z
  exact (congrArg p.image (he k hk.le)).trans
    ((hp a ha).trans (he (k+1) (by omega)).symm)

end EndpointMap

namespace ExtensionBlock

theorem pathAt_start (g : O.ExtensionBlock B) (a : Fin (O.width g.source)) :
    g.pathAt a g.source (by change g.source ≤ g.source + g.gap; omega) = a :=
  O.ancestorIndex_unique B _ _ _ _ _ (g.map.image_descends a)

theorem pathAt_finish (g : O.ExtensionBlock B) (a : Fin (O.width g.source)) :
    g.pathAt a g.finish le_rfl = g.map.image a :=
  O.ancestorIndex_unique B _ _ _ _ _ (T.ancestor_refl _)

theorem pathAt_offset (g : O.ExtensionBlock B) (a : Fin (O.width g.source))
    (k : Nat) (hk : k ≤ g.gap) :
    g.pathAt a (g.source+k) (by change g.source+k ≤ g.source+g.gap; omega) =
    (g.map.map.paths B).node a k :=
  O.ancestorIndex_unique B _ _ _ _ _
    (O.shiftedPath_ancestor B g.source (g.map.map.paths B) a k g.gap hk)

/-- All routes of a full boring block admit a single boring basic map
at each intermediate absolute level, not separate choices per root. -/
theorem exists_basicChoice (g : O.ExtensionBlock B) (t : Nat)
    (hs : g.source ≤ t) (ht : t < g.finish) :
    ∃ p : O.BasicChoice B t, ∀ a : Fin (O.width g.source),
      p.image (g.pathAt a t ht.le) = g.pathAt a (t+1) (by omega) := by
  obtain ⟨p,hp⟩ := g.map.map.exists_basicChoice_preserving_endpoints g.map.boring t hs ht
  exact ⟨p,fun a => hp a _ (g.map.endpoint_eq a)⟩

end ExtensionBlock
end OrderedForest
end BoringMilliken
