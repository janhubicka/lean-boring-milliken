import BoringMilliken.StrongTupleComparison

/-! # Boring product tuples on a strong-subtree boundary -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq z (O.castLevel he z) := by
  cases he
  rfl

/-- Every ambient boring immediate successor tuple of a selected base
has a corresponding boring selected successor tuple. The entire joint
tuple is treated at once; no independence hypothesis is required. -/
theorem strongBoundary_boring_successors
    (m : Nat) (base : (O.strongEvolution B S levels hs hlevels).RootTuple m)
    (y : (O.toLevelEvolution B).BoringRootTuple (levels m + 1))
    (hy : ∀ a, (O.parentEdges B).parent (levels m)
      (y.1 (O.strongRootToAmbient S levels hs B hlevels a)) =
        (O.selectedSublevel S levels m).index (base a))
    (hbound : let h := strongGap levels m
      let hh := strongGap_eq levels hlevels m
      (O.strongBoundaryMap B S levels hs m h hh).Boring B) :
    let E := O.strongEvolution B S levels hs hlevels
    let G := O.toLevelEvolution B
    let roots := O.strongRootToAmbient S levels hs B hlevels
    let e := O.selectedSublevel S levels m
    ∃ v : ∀ a, E.child m (base a),
      (∀ a, (G.tail (levels m)).target 0 (e.index (base a)) (v a) = y.1 (roots a)) ∧
      RootTuple.Boring E (fun a => E.target m (base a) (v a)) := by
  let E := O.strongEvolution B S levels hs hlevels
  let G := O.toLevelEvolution B
  let D := O.parentEdges B
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let e := O.selectedSublevel S levels m
  let v (a : Fin (E.width 0)) : E.child m (base a) := by
    let w : O.Child (levels m) (e.index (base a)) :=
      (hy a) ▸ D.child (levels m) (y.1 (roots a))
    exact w
  have htarget (a : Fin (E.width 0)) :
      (G.tail (levels m)).target 0 (e.index (base a)) (v a) = y.1 (roots a) := by
    have hpair : (⟨e.index (base a), v a⟩ : Σ x : Fin (O.width (levels m)), O.Child (levels m) x) =
        ⟨D.parent (levels m) (y.1 (roots a)), D.child (levels m) (y.1 (roots a))⟩ := by
      apply Sigma.ext (hy a).symm
      exact eqRec_heq (hy a) _
    change O.stageEquiv (levels m) ⟨e.index (base a), v a⟩ = y.1 (roots a)
    rw [hpair]
    exact D.target_eq (levels m) (y.1 (roots a))
  refine ⟨v, htarget, ?_⟩
  let gap := strongGap levels m
  let hh := strongGap_eq levels hlevels m
  let M := O.strongBoundaryMap B S levels hs m gap hh
  have hM : (M.paths B).Boring M.active gap := hbound
  have hactive (b : Fin (G.width 0)) : M.active (y.1 b) := by
    let a := roots.symm b
    have hr : roots a = b := roots.apply_symm_apply b
    rw [← hr, ← htarget a]
    apply (O.strongBoundaryMap_active B S levels hs m gap hh _).2
    exact ⟨base a, v a, rfl⟩
  have hbor := RootTuple.boring_image_of_active G y.2 (M.paths B) M.active hM hactive
  have htuple : HEq (fun b => (M.paths B).node (y.1 b) gap : G.RootTuple ((levels m + 1) + gap))
      (O.strongRootTupleToAmbient B S levels hs hlevels (m + 1)
        (fun a => E.target m (base a) (v a))) := by
    apply Function.hfunext rfl
    intro b c hbc
    cases hbc
    let a := roots.symm b
    let z := O.strongChildIndex B S levels hs m gap hh (base a) (v a)
    have hz : M.endpoint ((G.tail (levels m)).target 0 (e.index (base a)) (v a)) = some z :=
      O.strongChildIndex_spec B S levels hs m gap hh (base a) (v a)
    have hp := M.paths_agree B _ z hz
    have hi := O.strongEvolutionTarget_index B S levels hs hlevels m (base a) (v a)
    have hp' : HEq ((M.paths B).node (y.1 (roots a)) gap)
        ((O.selectedSublevel S levels (m + 1)).index (E.target m (base a) (v a))) := by
      rw [← htarget a]
      exact (heq_of_eq hp).trans ((O.castLevel_heq hh z).trans (heq_of_eq hi.symm))
    change HEq ((M.paths B).node (y.1 b) gap)
      ((O.selectedSublevel S levels (m + 1)).index (E.target m (base a) (v a)))
    rw [← roots.apply_symm_apply b]
    exact hp'
  have hambient := (RootTuple.boring_heq rfl hh htuple).1 hbor
  exact O.strongRootTuple_boring_of_ambient B S levels hs hlevels (m + 1) _ hambient

end OrderedForest
end BoringMilliken
