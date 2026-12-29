import BoringMilliken.FrozenBoundary

/-! # Exact comparison of refinements with a common finite prefix -/
namespace BoringMilliken
open Milliken.GeneralTree
open LevelEvolution

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- Enumerate any actual set of nodes at a specified ambient level. -/
noncomputable def sourceNodes (A : ∀ i, Set (T i)) (s : Nat) : Finset (Fin (O.width s)) :=
  by classical exact Finset.univ.filter (fun a => (O.enum s a).2.1 ∈ A (O.enum s a).1)

/-- The selected indices are determined by the actual source level. -/
theorem selectedNodes_eq_sourceNodes (S : ∀ i, StrongSubtree (T i))
    (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (n : Nat) :
    O.selectedNodes S L n = O.sourceNodes (fun i => (S i).sourceLevel n) (L n) := by
  classical
  ext a
  rw [O.selectedNodes_mem]
  change _ ↔ a ∈ Finset.univ.filter _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hm
    exact ⟨hm, (O.enum (L n) a).2.2.trans (congrFun (hs (O.enum (L n) a).1) n).symm⟩
  · exact And.left

private theorem sourceNodes_heq (A D : ∀ i, Set (T i)) (s t : Nat)
    (hA : A = D) (hs : s = t) :
    HEq (O.sourceNodes A s) (O.sourceNodes D t) := by
  subst D
  subst t
  rfl

/-- Equality of actual source levels gives heterogeneous equality of
the sorted finite sets in the common original enumeration. -/
theorem selectedNodes_heq_of_sourceLevel (S R : ∀ i, StrongSubtree (T i))
    (L K : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hr : ∀ i, (R i).levels = K)
    (n : Nat) (hL : L n = K n) (hsource : ∀ i, (S i).sourceLevel n = (R i).sourceLevel n) :
    HEq (O.selectedNodes S L n) (O.selectedNodes R K n) :=
  (heq_of_eq (O.selectedNodes_eq_sourceNodes S L hs n)).trans
    ((O.sourceNodes_heq _ _ _ _ (funext hsource) hL).trans
      (heq_of_eq (O.selectedNodes_eq_sourceNodes R K hr n).symm))

private theorem cardinal_eq_of_heq {m n : Nat} (h : m = n)
    (a : Finset (Fin m)) (b : Finset (Fin n)) (he : HEq a b) :
    a.card = b.card := by
  cases h
  cases eq_of_heq he
  rfl

private theorem sublevel_ofFinset_heq {m n : Nat} (h : m = n)
    (a : Finset (Fin m)) (b : Finset (Fin n)) (he : HEq a b) :
    HEq (OrderedSublevel.ofFinset a) (OrderedSublevel.ofFinset b) := by
  cases h
  cases eq_of_heq he
  rfl

/-- Selected widths and the entire order-preserving sublevel maps agree
under equality of the actual source levels. -/
theorem selectedWidth_eq_of_sourceLevel (S R : ∀ i, StrongSubtree (T i))
    (L K : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hr : ∀ i, (R i).levels = K)
    (n : Nat) (hL : L n = K n) (hsource : ∀ i, (S i).sourceLevel n = (R i).sourceLevel n) :
    (O.selectedNodes S L n).card = (O.selectedNodes R K n).card :=
  cardinal_eq_of_heq (congrArg O.width hL) _ _
    (O.selectedNodes_heq_of_sourceLevel S R L K hs hr n hL hsource)

theorem selectedSublevel_heq_of_sourceLevel (S R : ∀ i, StrongSubtree (T i))
    (L K : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hr : ∀ i, (R i).levels = K)
    (n : Nat) (hL : L n = K n) (hsource : ∀ i, (S i).sourceLevel n = (R i).sourceLevel n) :
    HEq (O.selectedSublevel S L n) (O.selectedSublevel R K n) :=
  sublevel_ofFinset_heq (congrArg O.width hL) _ _
    (O.selectedNodes_heq_of_sourceLevel S R L K hs hr n hL hsource)

private theorem sublevel_index_heq {a b s t : Nat}
    (hab : a = b) (hst : s = t) (e : OrderedSublevel a s) (f : OrderedSublevel b t)
    (he : HEq e f) (i : Fin a) :
    HEq (e.index i) (f.index (Fin.cast hab i)) := by
  cases hab
  cases hst
  cases eq_of_heq he
  rfl

end OrderedForest

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement

/-- Two refinements of the same original forest have a common prefix.
No identification of their entire infinite tails is assumed. -/
structure PrefixAgreement (R Q : X.Refinement) (N : Nat) : Prop where
  levels : ∀ m ≤ N, R.levels m = Q.levels m
  sourceLevel : ∀ m ≤ N, ∀ i, (R.trees i).sourceLevel m = (Q.trees i).sourceLevel m

namespace PrefixAgreement
variable {R Q : X.Refinement} {N : Nat} (P : R.PrefixAgreement Q N)
include P

theorem width_eq (m : Nat) (hm : m ≤ N) :
    R.target.ordered.width m = Q.target.ordered.width m :=
  X.ordered.selectedWidth_eq_of_sourceLevel R.trees Q.trees R.levels Q.levels
    R.levels_eq Q.levels_eq m (P.levels m hm) (P.sourceLevel m hm)

/-- The canonical correspondence on a common selected level. -/
noncomputable def index (m : Nat) (hm : m ≤ N) : Fin (R.target.ordered.width m) ≃ Fin (Q.target.ordered.width m) :=
  finCongr (P.width_eq m hm)

omit P in
private theorem finCast_heq {m n : Nat} (h : m = n) (a : Fin m) : HEq a (Fin.cast h a) := by
  cases h
  rfl

theorem index_heq (m : Nat) (hm : m ≤ N) (a : Fin (R.target.ordered.width m)) :
    HEq a (P.index m hm a) := by
  exact finCast_heq (P.width_eq m hm) a

/-- The selected index is the same original ambient node index in both
systems. -/
theorem originalIndex_heq (m : Nat) (hm : m ≤ N) (a : Fin (R.target.ordered.width m)) :
    HEq ((X.ordered.selectedSublevel R.trees R.levels m).index a)
      ((X.ordered.selectedSublevel Q.trees Q.levels m).index (P.index m hm a)) :=
  OrderedForest.sublevel_index_heq (P.width_eq m hm) (congrArg X.ordered.width (P.levels m hm)) _ _
    (X.ordered.selectedSublevel_heq_of_sourceLevel R.trees Q.trees R.levels Q.levels
      R.levels_eq Q.levels_eq m (P.levels m hm) (P.sourceLevel m hm)) a

omit P in
private theorem enum_heq {s t : Nat} (h : s = t) (a : Fin (X.ordered.width s))
    (b : Fin (X.ordered.width t)) (he : HEq a b) :
    HEq (X.ordered.enum s a) (X.ordered.enum t b) := by
  cases h
  cases eq_of_heq he
  rfl

/-- The correspondence preserves the actual original node, including
its original tree coordinate. -/
theorem originalNode_heq (m : Nat) (hm : m ≤ N) (a : Fin (R.target.ordered.width m)) :
    HEq (X.ordered.enum (R.levels m) ((X.ordered.selectedSublevel R.trees R.levels m).index a))
      (X.ordered.enum (Q.levels m) ((X.ordered.selectedSublevel Q.trees Q.levels m).index (P.index m hm a))) :=
  enum_heq (P.levels m hm) _ _ (P.originalIndex_heq m hm a)

omit P in
private theorem fin_orderEquiv_val {a b : Nat} (f : Fin a ≃ Fin b) (hf : StrictMono f)
    (x : Fin a) : (f x).val = x.val := by
  let e : Fin a ≃o Fin b := { toEquiv := f, map_rel_iff' := hf.le_iff_le }
  exact Fin.coe_orderIso_apply e x

/-- The two root-to-original-root equivalences have no permutation:
both preserve the original root order. -/
theorem roots_eq (a : Fin (R.target.ordered.width 0)) :
    R.roots a = Q.roots (P.index 0 (Nat.zero_le N) a) := by
  apply Fin.ext
  have hr := fin_orderEquiv_val R.roots
    (X.ordered.strongRootToAmbient_strictMono X.boring R.trees R.levels R.levels_eq R.strictMono) a
  have hq := fin_orderEquiv_val Q.roots
    (X.ordered.strongRootToAmbient_strictMono X.boring Q.trees Q.levels Q.levels_eq Q.strictMono)
    (P.index 0 (Nat.zero_le N) a)
  exact hr.trans hq.symm

/-- Canonical equivalence of raw endpoint tuples at a common level. -/
noncomputable def rawTupleEquiv (m : Nat) (hm : m ≤ N) :
    R.target.evolution.RootTuple m ≃ Q.target.evolution.RootTuple m :=
  Equiv.arrowCongr (P.index 0 (Nat.zero_le N)) (P.index m hm)

theorem rawTupleEquiv_val (m : Nat) (hm : m ≤ N) (x : R.target.evolution.RootTuple m)
    (a : Fin (R.target.ordered.width 0)) :
    P.rawTupleEquiv m hm x (P.index 0 (Nat.zero_le N) a) = P.index m hm (x a) := by
  change P.index m hm (x ((P.index 0 (Nat.zero_le N)).symm (P.index 0 (Nat.zero_le N) a))) = _
  rw [Equiv.symm_apply_apply]

/-- At every frozen level the corresponding raw tuples have the same
original ambient tuple. -/
theorem rawTuple_ambient_heq (m : Nat) (hm : m ≤ N) (x : R.target.evolution.RootTuple m) :
    HEq (R.rawAmbientTuple m x) (Q.rawAmbientTuple m (P.rawTupleEquiv m hm x)) := by
  apply Function.hfunext rfl
  intro a b hab
  cases hab
  let c := R.roots.symm a
  let e := P.index 0 (Nat.zero_le N) c
  have hr : R.roots c = a := R.roots.apply_symm_apply a
  have hq : Q.roots e = a := (P.roots_eq c).symm.trans hr
  have h1 := R.rawAmbientTuple_index m x c
  rw [hr] at h1
  have h2 := Q.rawAmbientTuple_index m (P.rawTupleEquiv m hm x) e
  rw [hq] at h2
  have h3 := P.originalIndex_heq m hm (x c)
  have he := P.rawTupleEquiv_val m hm x c
  change P.rawTupleEquiv m hm x e = P.index m hm (x c) at he
  rw [he] at h2
  exact (heq_of_eq h1).trans (h3.trans (heq_of_eq h2.symm))

/-- The actual selected systems have precisely corresponding boring
tuples at every common level. -/
theorem rawTuple_boring_iff (m : Nat) (hm : m ≤ N) (x : R.target.evolution.RootTuple m) :
    x.Boring ↔ (P.rawTupleEquiv m hm x).Boring :=
  (R.rawAmbientTuple_boring_iff m x).trans
    ((RootTuple.boring_heq rfl (P.levels m hm) (P.rawTuple_ambient_heq m hm x)).trans
      (Q.rawAmbientTuple_boring_iff m (P.rawTupleEquiv m hm x)).symm)

/-- Unconditional bijection of every boring tuple on a common level. -/
noncomputable def tupleEquiv (m : Nat) (hm : m ≤ N) : R.target.Tuple m ≃ Q.target.Tuple m where
  toFun x := ⟨P.rawTupleEquiv m hm x.1, (P.rawTuple_boring_iff m hm x.1).1 x.2⟩
  invFun y := ⟨(P.rawTupleEquiv m hm).symm y.1, by
    apply (P.rawTuple_boring_iff m hm _).2
    rw [Equiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext ((P.rawTupleEquiv m hm).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((P.rawTupleEquiv m hm).apply_symm_apply y.1)

theorem tupleEquiv_val (m : Nat) (hm : m ≤ N) (x : R.target.Tuple m)
    (a : Fin (R.target.ordered.width 0)) :
    (P.tupleEquiv m hm x).1 (P.index 0 (Nat.zero_le N) a) = P.index m hm (x.1 a) :=
  P.rawTupleEquiv_val m hm x.1 a

end PrefixAgreement
end Refinement
end StabilizationState
end BoringMilliken
