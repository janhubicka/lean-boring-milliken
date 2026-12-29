import BoringMilliken.FrozenPrefixStability

/-! # Default paths are local to the frozen prefix -/
namespace BoringMilliken
open LevelEvolution

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
namespace PrefixAgreement

variable {R Q : X.Refinement} {N : Nat} (P : R.PrefixAgreement Q N)

private theorem ambientDefaultTarget_heq {s t : Nat} (hs : s = t)
    (a : Fin (X.ordered.width s)) (b : Fin (X.ordered.width t)) (he : HEq a b) :
    HEq (X.evolution.target s a ((X.boring s).defaultChild a))
      (X.evolution.target t b ((X.boring t).defaultChild b)) := by
  cases hs
  cases eq_of_heq he
  rfl

private theorem endpoint_heq {s t h k : Nat} (hs : s = t) (hh : h = k)
    (F : X.ordered.EndpointMap s h) (G : X.ordered.EndpointMap t k)
    (he : HEq F G) (a : Fin (X.ordered.width s)) (b : Fin (X.ordered.width t)) (hab : HEq a b) :
    HEq (F.endpoint a) (G.endpoint b) := by
  cases hs
  cases hh
  cases eq_of_heq he
  cases eq_of_heq hab
  rfl

private theorem some_heq {s t : Nat} (he : s = t)
    (a : Fin (X.ordered.width s)) (b : Fin (X.ordered.width t)) (h : HEq (some a) (some b)) :
    HEq a b := by
  cases he
  exact heq_of_eq (Option.some.inj (eq_of_heq h))

private theorem castLevel_heq {s t : Nat} (he : s = t) (a : Fin (X.ordered.width s)) :
    HEq a (X.ordered.castLevel he a) := by
  cases he
  rfl

/-- On a common pair of adjacent levels the selected default edge has
the same actual target in the two unrelabeled selected evolutions. -/
theorem selectedDefaultTarget_eq (n : Nat) (hn : n+1 ≤ N)
    (a : Fin (R.selectedEvolution.width n)) :
    P.index (n+1) hn (R.selectedEvolution.target n a ((R.selectedEvolution.safety n).defaultChild a)) =
    Q.selectedEvolution.target n (P.index n (by omega) a)
      ((Q.selectedEvolution.safety n).defaultChild (P.index n (by omega) a)) := by
  let O := X.ordered
  let L := R.levels
  let K := Q.levels
  let e := O.selectedSublevel R.trees L n
  let f := O.selectedSublevel Q.trees K n
  let b := P.index n (by omega) a
  let h := OrderedForest.strongGap L n
  let k := OrderedForest.strongGap K n
  let hh := OrderedForest.strongGap_eq L R.strictMono n
  let hk := OrderedForest.strongGap_eq K Q.strictMono n
  let F := O.strongBoundaryMap X.boring R.trees L R.levels_eq n h hh
  let G := O.strongBoundaryMap X.boring Q.trees K Q.levels_eq n k hk
  let va := (R.selectedEvolution.safety n).defaultChild a
  let vb := (Q.selectedEvolution.safety n).defaultChild b
  let za := O.strongChildIndex X.boring R.trees L R.levels_eq n h hh a va
  let zb := O.strongChildIndex X.boring Q.trees K Q.levels_eq n k hk b vb
  have hL : L n = K n := P.levels n (by omega)
  have hK : L (n+1) = K (n+1) := P.levels (n+1) hn
  have hgap : h = k := by
    change L (n+1) - (L n+1) = K (n+1) - (K n+1)
    rw [hL, hK]
  have hF : HEq F G := O.strongBoundaryMap_heq_of_sourceLevels X.boring R.trees Q.trees L K
    R.levels_eq Q.levels_eq n h k hh hk hL hgap (P.sourceLevel n (by omega)) (P.sourceLevel (n+1) hn)
  have ha := O.strongEvolution_defaultChild X.boring R.trees L R.levels_eq R.strictMono n a
  have hb := O.strongEvolution_defaultChild X.boring Q.trees K Q.levels_eq Q.strictMono n b
  change va = (X.boring (L n)).defaultChild (e.index a) at ha
  change vb = (X.boring (K n)).defaultChild (f.index b) at hb
  have hi := ambientDefaultTarget_heq hL (e.index a) (f.index b) (P.originalIndex_heq n (by omega) a)
  have hinput : HEq (X.evolution.target (L n) (e.index a) va)
      (X.evolution.target (K n) (f.index b) vb) := by
    rw [ha, hb]
    exact hi
  have hends := endpoint_heq (congrArg (· + 1) hL) hgap F G hF _ _ hinput
  have hs := O.strongChildIndex_spec X.boring R.trees L R.levels_eq n h hh a va
  have ht := O.strongChildIndex_spec X.boring Q.trees K Q.levels_eq n k hk b vb
  change F.endpoint (X.evolution.target (L n) (e.index a) va) = some za at hs
  change G.endpoint (X.evolution.target (K n) (f.index b) vb) = some zb at ht
  change HEq (F.endpoint (X.evolution.target (L n) (e.index a) va))
    (G.endpoint (X.evolution.target (K n) (f.index b) vb)) at hends
  rw [hs, ht] at hends
  have he : (L n+1)+h = (K n+1)+k := congrArg₂ (· + ·) (congrArg (· + 1) hL) hgap
  have hz : HEq za zb := some_heq he za zb hends
  have hcast : HEq (O.castLevel hh za) (O.castLevel hk zb) :=
    (castLevel_heq hh za).symm.trans (hz.trans (castLevel_heq hk zb))
  have hi1 := O.strongEvolutionTarget_index X.boring R.trees L R.levels_eq R.strictMono n a va
  have hi2 := O.strongEvolutionTarget_index X.boring Q.trees K Q.levels_eq Q.strictMono n b vb
  have hi3 := P.originalIndex_heq (n+1) hn (R.selectedEvolution.target n a va)
  apply (O.selectedSublevel Q.trees K (n+1)).injective
  exact eq_of_heq (hi3.symm.trans ((heq_of_eq hi1).trans (hcast.trans (heq_of_eq hi2.symm))))

/-- Every path segment within the common frozen prefix follows exactly
the same specified default targets. -/
theorem selectedDefaultPath_eq (m h : Nat) (hm : m+h ≤ N)
    (a : Fin (R.selectedEvolution.width m)) :
    P.index (m+h) hm ((R.selectedEvolution.tail m).defaultPath a h) =
      (Q.selectedEvolution.tail m).defaultPath (P.index m (by omega) a) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let E := R.selectedEvolution
    let F := Q.selectedEvolution
    let x := (E.tail m).defaultPath a h
    let y := (F.tail m).defaultPath (P.index m (by omega) a) h
    have hx := (E.tail m).defaultPath_step a h
    have hy := (F.tail m).defaultPath_step (P.index m (by omega) a) h
    change (E.tail m).defaultPath a (h+1) = E.target (m+h) x ((E.safety (m+h)).defaultChild x) at hx
    change (F.tail m).defaultPath (P.index m (by omega) a) (h+1) = F.target (m+h) y ((F.safety (m+h)).defaultChild y) at hy
    change P.index (m+h+1) hm ((E.tail m).defaultPath a (h+1)) =
      (F.tail m).defaultPath (P.index m (by omega) a) (h+1)
    rw [hx, hy]
    exact (P.selectedDefaultTarget_eq (m+h) hm x).trans
      (congrArg (fun z => F.target (m+h) z ((F.safety (m+h)).defaultChild z)) (ih (by omega)))

/-- The actual selected forests (with their actual child labels) have
the same default paths on the common prefix. -/
theorem defaultPath_eq (m h : Nat) (hm : m+h ≤ N)
    (a : Fin (R.target.ordered.width m)) :
    P.index (m+h) hm ((R.target.evolution.tail m).defaultPath a h) =
      (Q.target.evolution.tail m).defaultPath (P.index m (by omega) a) h :=
  (congrArg (P.index (m+h) hm) (R.target_defaultPath_eq m a h)).trans
    ((P.selectedDefaultPath_eq m h hm a).trans (Q.target_defaultPath_eq m (P.index m (by omega) a) h).symm)

/-- Following the specified default path in the first component is
equivalent for corresponding boring tuples on the common prefix. -/
theorem firstDefault_iff (m h : Nat) (hm : m+h ≤ N) (x : R.target.Tuple m) (y : R.target.Tuple (m+h)) :
    y.1 R.target.first = (R.target.evolution.tail m).defaultPath (x.1 R.target.first) h ↔
      (P.tupleEquiv (m+h) hm y).1 Q.target.first =
        (Q.target.evolution.tail m).defaultPath ((P.tupleEquiv m (by omega) x).1 Q.target.first) h := by
  have hx := P.tupleEquiv_val m (by omega) x R.target.first
  have hy := P.tupleEquiv_val (m+h) hm y R.target.first
  rw [P.first_eq] at hx hy
  rw [hx, hy, ← P.defaultPath_eq m h hm (x.1 R.target.first)]
  constructor
  · exact congrArg (P.index (m+h) hm)
  · intro hh
    exact (P.index (m+h) hm).injective (show _ = _ from hh)

end PrefixAgreement
end Refinement
end StabilizationState
end BoringMilliken
