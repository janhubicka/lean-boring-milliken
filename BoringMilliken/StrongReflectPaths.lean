import BoringMilliken.StrongRootCoordinate

/-! # Reflecting joint boring prescriptions to selected levels -/
namespace BoringMilliken
namespace OrderedSafety

variable {n : Nat} {C : Fin n → Type u} (D : OrderedSafety C)

/-- Heredity also applies to an arbitrary subprescription, not just one
given in advance by a Boolean mask. -/
theorem boring_of_extends (f g : Prescription C) (hg : D.boring g)
    (hgf : g.Extends f) : D.boring f := by
  let keep : Fin n → Bool := fun i => (f i).isSome
  have hr : g.restrict keep = f := by
    funext i
    cases hfi : f i with
    | none => simp [Prescription.restrict, keep, hfi]
    | some v =>
        have hgi := hgf i v hfi
        simp [Prescription.restrict, keep, hfi, hgi]
  exact hr ▸ D.hereditary g hg keep

end OrderedSafety

namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- A jointly boring ambient prescription reflects to any selected
prescription whose assignments it extends. No coordinatewise independence
is used. -/
theorem strongEvolution_boring_of_ambient_agrees (n : Nat)
    (f : Prescription ((O.strongEvolution B S levels hs hlevels).child n))
    (g : O.BasicMap (levels n)) (hg : (B (levels n)).boring g)
    (hagrees : ∀ i v, f i = some v →
      g ((O.selectedSublevel S levels n).index i) = some v) :
    ((O.strongEvolution B S levels hs hlevels).safety n).boring f := by
  let e := O.selectedSublevel S levels n
  let f' : Prescription (fun i => O.Child (levels n) (e.index i)) := f
  have hext : g.Extends (f'.liftSublevel e) := by
    intro x v hv
    by_cases h : ∃ i, e.index i = x
    · obtain ⟨i, rfl⟩ := h
      rw [Prescription.liftSublevel_selected] at hv
      exact hagrees i v hv
    · have hnot : ∀ i, e.index i ≠ x := not_exists.mp h
      rw [Prescription.liftSublevel_unselected e f' x hnot] at hv
      cases hv
  apply (O.strongEvolution_boring_iff B S levels hs hlevels n f).2
  exact (B (levels n)).boring_of_extends (f'.liftSublevel e) g hg hext

private theorem prescription_eq_of_heq {n : Nat} {C : Fin n → Type u}
    (f : Prescription C) {i j : Fin n} (hij : i = j) (v : C i) (w : C j)
    (hvw : HEq v w) (hf : f j = some w) : f i = some v := by
  cases hij
  cases hvw
  exact hf

/-- Matching a selected path family with a jointly boring ambient path
family reflects boringness, including all interactions among coordinates.
The node and child alignment hypotheses are stated explicitly. -/
theorem strongEvolution_path_boring_of_aligned
    (P : (O.strongEvolution B S levels hs hlevels).PathFamily)
    (Q : (O.toLevelEvolution B).PathFamily)
    (roots : Fin ((O.strongEvolution B S levels hs hlevels).width 0) →
      Fin ((O.toLevelEvolution B).width 0))
    (h : Nat)
    (hnodes : ∀ (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0)) k,
      k < h → (O.selectedSublevel S levels k).index (P.node a k) = Q.node (roots a) (levels k))
    (hchildren : ∀ (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0)) k,
      k < h → HEq (P.child a k) (Q.child (roots a) (levels k)))
    (hQ : Q.Boring (fun _ => True) (levels h)) :
    P.Boring (fun _ => True) h := by
  intro k hk
  let f := P.induced (fun _ => True) k
  let g := Q.induced (fun _ => True) (levels k)
  have hg : (B (levels k)).boring g := hQ (levels k) (hlevels hk)
  apply O.strongEvolution_boring_of_ambient_agrees B S levels hs hlevels k f g hg
  intro i v hv
  have hn : f i ≠ none := by rw [hv]; exact Option.some_ne_none _
  obtain ⟨a, _, ha⟩ := (P.induced_domain (fun _ => True) k i).1 hn
  subst i
  have hs : P.child a k = v := Option.some.inj ((P.induced_selected (fun _ => True) a trivial k).symm.trans hv)
  subst v
  have hq := Q.induced_selected (fun _ => True) (roots a) trivial (levels k)
  exact prescription_eq_of_heq g (hnodes a k hk) (P.child a k)
    (Q.child (roots a) (levels k)) (hchildren a k hk) hq

end OrderedForest
end BoringMilliken
