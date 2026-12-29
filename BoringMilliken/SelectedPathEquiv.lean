import BoringMilliken.SelectedPathTuples

/-! # Exact tuple transport through a protected level

If a full boring path map covers the selected level, it induces a bijection
on the selected nodes and hence on all jointly boring root tuples. This
gives the exact finite requirement list after a protected refinement.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (m s h : Nat) (he : levels m = s + h)
  (P : ((O.toLevelEvolution B).tail s).PathFamily)
  (hP : P.Boring (fun _ => True) h)
  (hselected : ∀ a, (O.enum (s + h) (P.node a h)).2.1 ∈
    (S (O.enum (s + h) (P.node a h)).1).carrier)
  (hcover : ∀ z : Fin (O.width (s + h)), (O.enum (s + h) z).2.1 ∈
    (S (O.enum (s + h) z).1).carrier → ∃ a, P.node a h = z)

private theorem castLevel_heq' {u v : Nat} (he : u = v) (z : Fin (O.width u)) :
    HEq z (O.castLevel he z) := by
  cases he
  rfl

private theorem castLevel_mem' (S : ∀ i, StrongSubtree (T i)) {u v : Nat}
    (he : u = v) (z : Fin (O.width u))
    (hz : (O.enum u z).2.1 ∈ (S (O.enum u z).1).carrier) :
    (O.enum v (O.castLevel he z)).2.1 ∈
    (S (O.enum v (O.castLevel he z)).1).carrier := by
  cases he
  exact hz

include hcover in
/-- A covering full path map gives a bijection onto the actual selected
level. -/
theorem selectedPathIndex_bijective :
    Function.Bijective (O.selectedPathIndex B S levels m s h he P hselected) := by
  constructor
  · intro a b hab
    apply P.node_injective h
    exact eq_of_heq ((O.selectedPathIndex_ambient B S levels m s h he P hselected a).symm.trans
      ((heq_of_eq (congrArg (O.selectedSublevel S levels m).index hab)).trans
        (O.selectedPathIndex_ambient B S levels m s h he P hselected b)))
  · intro j
    let x := (O.selectedSublevel S levels m).index j
    let z := O.castLevel he x
    have hz := O.castLevel_mem' S he x (O.selectedSublevel_mem S levels m j)
    obtain ⟨a, ha⟩ := hcover z hz
    refine ⟨a, (O.selectedSublevel S levels m).injective ?_⟩
    exact eq_of_heq ((O.selectedPathIndex_ambient B S levels m s h he P hselected a).trans
      ((heq_of_eq ha).trans (O.castLevel_heq' he x).symm))

/-- The bijection of a complete level with its protected image. -/
noncomputable def selectedPathIndexEquiv :
    Fin (O.width s) ≃ Fin (O.selectedNodes S levels m).card :=
  Equiv.ofBijective _ (O.selectedPathIndex_bijective B S levels m s h he P hselected hcover)

/-- The root-tuple transport is also a bijection on arbitrary tuples. -/
noncomputable def selectedPathTupleEquiv :
    (O.toLevelEvolution B).RootTuple s ≃ (O.strongEvolution B S levels hs hl).RootTuple m := by
  let e := O.selectedPathIndexEquiv B S levels m s h he P hselected hcover
  let roots := O.strongRootToAmbient S levels hs B hl
  exact {
    toFun := O.selectedPathTuple B S levels hs hl m s h he P hselected
    invFun := fun y a => e.symm (y (roots.symm a))
    left_inv := by
      intro x
      funext a
      change e.symm (e (x (roots (roots.symm a)))) = x a
      rw [roots.apply_symm_apply]
      exact e.symm_apply_apply (x a)
    right_inv := by
      intro y
      funext a
      change e (e.symm (y (roots.symm (roots a)))) = y a
      rw [roots.symm_apply_apply]
      exact e.apply_symm_apply (y a) }

/-- In particular, precisely the original boring tuples, not a larger
collection, occur at the protected image. -/
noncomputable def selectedPathBoringTupleEquiv
    (hS : O.BoringStrongProduct B S levels hs hl) :
    (O.toLevelEvolution B).BoringRootTuple s ≃ (O.strongEvolution B S levels hs hl).BoringRootTuple m := by
  let e := O.selectedPathTupleEquiv B S levels hs hl m s h he P hselected hcover
  have hb (x : (O.toLevelEvolution B).RootTuple s) : (e x).Boring ↔ x.Boring :=
    O.selectedPathTuple_boring_iff B S levels hs hl m s h he P hP hselected hS x
  exact {
    toFun := fun x => ⟨e x.1, (hb x.1).2 x.2⟩
    invFun := fun y => ⟨e.symm y.1, (hb (e.symm y.1)).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
    left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }

private theorem ancestor_transport_right {k u v : Nat} (he : u = v)
    (x : T.Level k) (p : Fin (O.width u)) (q : Fin (O.width v)) (hp : HEq p q) :
    T.Ancestor x (O.enum u p) ↔ T.Ancestor x (O.enum v q) := by
  cases he
  cases hp
  rfl

/-- The bijective tuple image is coordinatewise above the original tuple
in the actual ambient forest. -/
theorem selectedPathBoringTupleEquiv_ancestor
    (hS : O.BoringStrongProduct B S levels hs hl)
    (x : (O.toLevelEvolution B).BoringRootTuple s)
    (a : Fin ((O.toLevelEvolution B).width 0)) :
    T.Ancestor (O.enum s (x.1 a))
      (O.enum (levels m) ((O.strongBoringRootTupleToAmbient B S levels hs hl
        hS.ambient_root_boring hS.boundary_boring m
        (O.selectedPathBoringTupleEquiv B S levels hs hl m s h he P hP hselected hcover hS x)).1 a)) := by
  let roots := O.strongRootToAmbient S levels hs B hl
  let y := O.selectedPathBoringTupleEquiv B S levels hs hl m s h he P hP hselected hcover hS x
  have hp := O.selectedPathIndex_ambient B S levels m s h he P hselected (x.1 a)
  have heq : HEq ((O.strongBoringRootTupleToAmbient B S levels hs hl
      hS.ambient_root_boring hS.boundary_boring m y).1 a) (P.node (x.1 a) h) := by
    change HEq ((O.selectedSublevel S levels m).index (O.selectedPathIndex B S levels m s h he P hselected
      (x.1 (roots (roots.symm a))))) (P.node (x.1 a) h)
    rw [roots.apply_symm_apply]
    exact hp
  have ha := O.shifted_root_ancestor B s h (P.node (x.1 a) h)
  rw [(O.shiftedEdges B s).root_node P (x.1 a) h] at ha
  exact (O.ancestor_transport_right he _ _ _ heq).2 ha

end OrderedForest
end BoringMilliken
