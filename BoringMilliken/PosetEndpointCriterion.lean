import BoringMilliken.PosetSchemeProjection

/-! # A comparison criterion for binary endpoint maps
A partial map along a binary forest gap is boring exactly when the
componentwise comparisons of its assigned source nodes are preserved.
The reflection direction follows automatically from the path prefixes.
-/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest LevelEvolution

namespace BinaryForestModel

variable {T : Forest 2} {E : OrderedForest T} (M : BinaryForestModel E)
  {s : Nat} (P : ((E.toLevelEvolution M.boringSystem).tail s).PathFamily)

/-- Comparability at a later point along two paths implies comparability
at any earlier point. No boringness hypothesis is needed. -/
theorem path_star_of_later (a b : Fin (E.width s)) {k l : Nat} (hkl : k ≤ l)
    (h : StarLE (M.pathNode P a l) (M.pathNode P b l)) :
    StarLE (M.pathNode P a k) (M.pathNode P b k) := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hl ih =>
    apply ih
    rw [M.pathNode_step P a l,M.pathNode_step P b l,append_star_iff] at h
    exact h.1

/-- The joint boringness of the prescribed paths can be checked at their
endpoints, rather than at every intermediate level. -/
theorem path_boring_iff_endpoint_star (active : Fin (E.width s) → Prop) (h : Nat) :
    P.Boring active h ↔
      ∀ a b, active a → active b → StarLE (M.node s a) (M.node s b) →
        StarLE (M.pathNode P a h) (M.pathNode P b h) := by
  constructor
  · intro hp a b ha hb hab
    exact (M.path_star_iff P active hp ha hb h le_rfl).2 hab
  · intro hp k hk
    apply (M.boringSystem_iff _).2
    intro x y a b hxy ha hb
    have hxa : P.induced active k x ≠ none := by rw [ha]; exact Option.some_ne_none _
    have hyb : P.induced active k y ≠ none := by rw [hb]; exact Option.some_ne_none _
    obtain ⟨u,hu,rfl⟩ := (P.induced_domain active k x).1 hxa
    obtain ⟨v,hv,rfl⟩ := (P.induced_domain active k y).1 hyb
    have ha' : P.child u k = a := Option.some.inj ((P.induced_selected active u hu k).symm.trans ha)
    have hb' : P.child v k = b := Option.some.inj ((P.induced_selected active v hv k).symm.trans hb)
    subst a; subst b
    change Fin (E.width s) at u v
    have hs := M.path_star_of_later P u v (Nat.zero_le k) hxy
    rw [M.pathNode_zero,M.pathNode_zero] at hs
    have he := M.path_star_of_later P u v (Nat.succ_le_of_lt hk) (hp u v hu hv hs)
    rw [M.pathNode_step P u k,M.pathNode_step P v k,append_star_iff] at he
    exact he.2

/-- An actual partial endpoint map is boring exactly when it preserves
the binary comparison relation between assigned domain nodes. -/
theorem endpointMap_boring_iff {h : Nat} (F : E.EndpointMap s h) :
    F.Boring M.boringSystem ↔
      ∀ a b x y, F.endpoint a = some x → F.endpoint b = some y →
        StarLE (M.node s a) (M.node s b) → StarLE (M.node (s+h) x) (M.node (s+h) y) := by
  rw [EndpointMap.Boring,M.path_boring_iff_endpoint_star]
  constructor
  · intro hf a b x y ha hb hab
    have hu : F.active a := by intro he; rw [ha] at he; cases he
    have hv : F.active b := by intro he; rw [hb] at he; cases he
    have H := hf a b hu hv hab
    change StarLE (M.node (s+h) ((F.paths M.boringSystem).node a h))
      (M.node (s+h) ((F.paths M.boringSystem).node b h)) at H
    rwa [F.paths_agree M.boringSystem a x ha,F.paths_agree M.boringSystem b y hb] at H
  · intro hf a b ha hb hab
    cases hx : F.endpoint a with
    | none => exact (ha hx).elim
    | some x =>
      cases hy : F.endpoint b with
      | none => exact (hb hy).elim
      | some y =>
        change StarLE (M.node (s+h) ((F.paths M.boringSystem).node a h))
          (M.node (s+h) ((F.paths M.boringSystem).node b h))
        rw [F.paths_agree M.boringSystem a x hx,F.paths_agree M.boringSystem b y hy]
        exact hf a b x y hx hy hab

end BinaryForestModel

end BoringMilliken.PosetWords
