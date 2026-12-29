import BoringMilliken.FrozenPrefix

/-! # Colours, ancestry and default paths on common finite prefixes -/
namespace BoringMilliken
open LevelEvolution

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement)

/-- The raw ambient tuple projection is the underlying function of the
already boring ambient tuple projection. -/
theorem ambientTuple_val_eq_raw (m : Nat) (x : R.target.Tuple m) :
    (R.ambientTuple m x).1 = R.rawAmbientTuple m x.1 := by
  funext a
  let c := R.roots.symm a
  have he : R.roots c = a := R.roots.apply_symm_apply a
  have h1 := R.ambientTuple_index m x c
  have h2 := R.rawAmbientTuple_index m x.1 c
  rw [he] at h1 h2
  exact h1.trans h2.symm

namespace PrefixAgreement
variable {R : X.Refinement} {Q : X.Refinement} {N : Nat} (P : R.PrefixAgreement Q N)

private theorem boringTuple_heq {m n : Nat} (h : m = n)
    (x : X.Tuple m) (y : X.Tuple n) (he : HEq x.1 y.1) : HEq x y := by
  cases h
  exact heq_of_eq (Subtype.ext (eq_of_heq he))

private theorem originalColour_eq {m n : Nat} (h : m = n)
    (x : X.Tuple m) (y : X.Tuple n) (he : HEq x y) : X.colour m x = X.colour n y := by
  cases h
  cases eq_of_heq he
  rfl

/-- The ambient boring tuple pullbacks agree on the frozen level. -/
theorem tupleEquiv_ambient_heq (m : Nat) (hm : m ≤ N) (x : R.target.Tuple m) :
    HEq (R.ambientTuple m x) (Q.ambientTuple m (P.tupleEquiv m hm x)) := by
  apply boringTuple_heq (P.levels m hm)
  rw [R.ambientTuple_val_eq_raw, Q.ambientTuple_val_eq_raw]
  exact P.rawTuple_ambient_heq m hm x.1

/-- The original tuple colouring agrees exactly at every common level. -/
theorem tupleEquiv_colour (m : Nat) (hm : m ≤ N) (x : R.target.Tuple m) :
    R.target.colour m x = Q.target.colour m (P.tupleEquiv m hm x) :=
  (R.target_colour m x).trans
    ((originalColour_eq (P.levels m hm) _ _ (P.tupleEquiv_ambient_heq m hm x)).trans
      (Q.target_colour m (P.tupleEquiv m hm x)).symm)

private theorem originalAncestor_iff {a b c e : Nat} (h1 : a = b) (h2 : c = e)
    (x : X.forest.Level a) (x' : X.forest.Level b)
    (y : X.forest.Level c) (y' : X.forest.Level e)
    (hx : HEq x x') (hy : HEq y y') :
    X.forest.Ancestor x y ↔ X.forest.Ancestor x' y' := by
  cases h1
  cases h2
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact Iff.rfl

/-- Actual ancestry is invariant between any two common levels. -/
theorem ancestor_iff (m n : Nat) (hm : m ≤ N) (hn : n ≤ N)
    (a : Fin (R.target.ordered.width m)) (b : Fin (R.target.ordered.width n)) :
    R.target.forest.Ancestor (R.target.ordered.enum m a) (R.target.ordered.enum n b) ↔
      Q.target.forest.Ancestor (Q.target.ordered.enum m (P.index m hm a))
        (Q.target.ordered.enum n (P.index n hn b)) :=
  (R.targetAncestor_iff m n a b).trans
    ((originalAncestor_iff (P.levels m hm) (P.levels n hn) _ _ _ _
      (P.originalNode_heq m hm a) (P.originalNode_heq n hn b)).trans
      (Q.targetAncestor_iff m n (P.index m hm a) (P.index n hn b)).symm)

/-- Coordinatewise extension of boring tuples is invariant on the
entire common prefix. -/
theorem extends_iff (m h : Nat) (hm : m+h ≤ N)
    (x : R.target.Tuple m) (y : R.target.Tuple (m+h)) :
    RootTuple.Extends R.target.evolution (R.target.ordered.parentEdges R.target.boring) x.1 y.1 ↔
    RootTuple.Extends Q.target.evolution (Q.target.ordered.parentEdges Q.target.boring)
      (P.tupleEquiv m (by omega) x).1 (P.tupleEquiv (m+h) hm y).1 := by
  let x' := P.tupleEquiv m (by omega) x
  let y' := P.tupleEquiv (m+h) hm y
  let e := P.index 0 (Nat.zero_le N)
  constructor
  · intro hx b
    obtain ⟨a, rfl⟩ := e.surjective b
    have ha := R.target.ordered.shifted_root_ancestor R.target.boring m h (y.1 a)
    have hh := hx a
    change (R.target.ordered.shiftedEdges R.target.boring m).root h (y.1 a) = x.1 a at hh
    rw [hh] at ha
    have hc := (P.ancestor_iff m (m+h) (by omega) hm (x.1 a) (y.1 a)).1 ha
    rw [← P.tupleEquiv_val m (by omega) x a, ← P.tupleEquiv_val (m+h) hm y a] at hc
    exact Q.target.ordered.shifted_root_eq_of_ancestor Q.target.boring m h _ _ hc
  · intro hy a
    have ha := Q.target.ordered.shifted_root_ancestor Q.target.boring m h (y'.1 (e a))
    have hh := hy (e a)
    change (Q.target.ordered.shiftedEdges Q.target.boring m).root h (y'.1 (e a)) = x'.1 (e a) at hh
    rw [hh] at ha
    change Q.target.forest.Ancestor (Q.target.ordered.enum m ((P.tupleEquiv m (by omega) x).1
      (P.index 0 (Nat.zero_le N) a))) (Q.target.ordered.enum (m+h) ((P.tupleEquiv (m+h) hm y).1
      (P.index 0 (Nat.zero_le N) a))) at ha
    rw [P.tupleEquiv_val m (by omega) x a, P.tupleEquiv_val (m+h) hm y a] at ha
    have hc := (P.ancestor_iff m (m+h) (by omega) hm (x.1 a) (y.1 a)).2 ha
    exact R.target.ordered.shifted_root_eq_of_ancestor R.target.boring m h _ _ hc

/-- The distinguished first root agrees under the canonical root cast. -/
theorem first_eq : P.index 0 (Nat.zero_le N) R.target.first = Q.target.first := by
  apply Q.roots.injective
  exact (P.roots_eq R.target.first).symm.trans
    ((R.roots.apply_symm_apply X.first).trans (Q.roots.apply_symm_apply X.first).symm)

end PrefixAgreement
end Refinement
end StabilizationState
end BoringMilliken
