import BoringMilliken.GenericThinPaths
import BoringMilliken.PathFamilyTail

/-! # Sampling paths in a generic gap evolution

This complements gapEvolution_lift, and works from arbitrary starting
levels by taking the tail of the evolution before sampling.
-/
namespace BoringMilliken.LevelEvolution
open BoringMilliken
variable (E : LevelEvolution) (D : E.ParentEdges)
variable (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
    E.target k p.1 p.2)) (jump : Nat → Nat)

/-- Retain the same path endpoints at the prescribed levels. -/
def gapSample (P : E.PathFamily) : (E.gapEvolution D hE jump).PathFamily where
  node a k := P.node a (retainedLevel 0 jump k)
  child a k := ⟨P.node a (retainedLevel 0 jump (k+1)),
    D.root_segment P a (retainedLevel 0 jump k) (jump k)⟩
  start := P.start
  step := by intro a k; rfl

theorem gapSample_node (P : E.PathFamily) (a : Fin (E.width 0)) (k : Nat) :
    (E.gapSample D hE jump P).node a k = P.node a (retainedLevel 0 jump k) := rfl

/-- Sampling preserves the boringness of every selected family. -/
theorem gapSample_boring (hj : ∀ n, 0 < jump n) (P : E.PathFamily)
    (A : Fin (E.width 0) → Prop) (n : Nat)
    (hP : P.Boring A (retainedLevel 0 jump n)) :
    (E.gapSample D hE jump P).Boring A n := by
  intro k hk
  let s := retainedLevel 0 jump k
  let Q := E.gapSample D hE jump P
  let f := Q.induced A k
  let V := P.tailCompletion A s
  change (D.tail s).gapBoring f
  apply ((D.tail s).gapBoring_iff_paths f V (fun j => hE (s+j)) ?_).2
  · apply P.tailCompletion_boring A s (jump k)
    intro j hjj
    exact hP j (lt_of_lt_of_le hjj ((retainedLevel_strict 0 jump hj).monotone (by omega : k+1 ≤ n)))
  · intro x z hx
    have hact : f x ≠ none := by
      intro hn
      exact Option.some_ne_none z (hx.symm.trans hn)
    obtain ⟨a,ha,hax⟩ := (Q.induced_domain A k x).1 hact
    have he := Q.induced_selected A a ha k
    let endpoints (y : Fin ((E.tail s).width 0)) : Option (Fin ((E.tail s).width (jump k))) :=
      (f y).map Subtype.val
    have e1 : endpoints x = some z.val := congrArg (Option.map Subtype.val) hx
    have e2 : endpoints (Q.node a k) = some (Q.child a k).val :=
      congrArg (Option.map Subtype.val) he
    have hz : (Q.child a k).val = z.val :=
      Option.some.inj (e2.symm.trans ((congrArg endpoints hax).trans e1))
    have ht := P.tailCompletion_node A s a ha (jump k)
    change V.node (Q.node a k) (jump k) = (Q.child a k).val at ht
    exact (congrArg (fun y => V.node y (jump k)) hax).symm.trans (ht.trans hz)

end BoringMilliken.LevelEvolution
