import BoringMilliken.SelectedForestSafety
import BoringMilliken.RelabelDefaultStability
import BoringMilliken.StableTupleExtension
import BoringMilliken.PartialConePrefix

/-! # Transporting individual stability to the actual selected forest

The selected evolution is the evolution of the selected forest up to edge
relabelling. The individual tuple requirements, not only the global
stability assertion, are invariant under this identification.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)
  (C : (k : Nat) → Fin (E.width k) → Type u)
  (e : ∀ k i, E.child k i ≃ C k i)

/-- Individual tuple stability is unchanged by child relabelling. -/
theorem defaultStableAt_relabel_iff {κ : Type v}
    (P : E.ParentEdges) (P' : (E.relabel C e).ParentEdges)
    (hinj : ∀ k x, Function.Injective (E.target k x))
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (m : Nat) (x : E.BoringRootTuple m) :
    (E.relabel C e).DefaultStableAt P' a (RootTuple.relabelColour E C e colour) m
      (RootTuple.relabelEquiv E C e m x) ↔ E.DefaultStableAt P a colour m x := by
  let F := E.relabel C e
  have hp : P' = P.relabel E C e := by
    apply ParentEdges.eq_of_child_target_injective
    intro k x a b h
    apply (e k x).symm.injective
    exact hinj k x h
  subst P'
  constructor
  · intro hs h y hxy hdef
    let yf := RootTuple.relabelEquiv E C e (m + h) y
    have hxyf := (RootTuple.relabel_extends_iff E C e P x.1 y.1).2 hxy
    have hd := (E.tail m).relabel_defaultPath
      (fun k i => C (m + k) i) (fun k i => e (m + k) i) (x.1 a) h
    have hc := hs h yf hxyf (hdef.trans hd.symm)
    change colour (m + h) ((RootTuple.relabelEquiv E C e (m + h)).symm yf) =
      colour m ((RootTuple.relabelEquiv E C e m).symm (RootTuple.relabelEquiv E C e m x)) at hc
    simpa only [yf, Equiv.symm_apply_apply] using hc
  · intro hs h yf hxyf hdeff
    let y := (RootTuple.relabelEquiv E C e (m + h)).symm yf
    have hxy := (RootTuple.relabel_extends_iff E C e P x.1 y.1).1 hxyf
    have hd := (E.tail m).relabel_defaultPath
      (fun k i => C (m + k) i) (fun k i => e (m + k) i) (x.1 a) h
    have hc := hs h y hxy (hdeff.trans hd)
    change colour (m + h) y = colour m ((RootTuple.relabelEquiv E C e m).symm
      (RootTuple.relabelEquiv E C e m x))
    simpa only [Equiv.symm_apply_apply] using hc

/-- Transport the individual stability assertion along equality of complete
evolutions, including the parent decoder and the chosen root. -/
theorem defaultStableAt_transport {G F : LevelEvolution} (h : G = F)
    (P : G.ParentEdges) {κ : Type v} (colour : (n : Nat) → F.BoringRootTuple n → κ)
    (a : Fin (F.width 0)) (b : Fin (G.width 0)) (hab : HEq a b)
    (m : Nat) (x : F.BoringRootTuple m) :
    F.DefaultStableAt (h ▸ P) a colour m x ↔
      G.DefaultStableAt P b (h.symm ▸ colour) m
        ((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple m) h)).symm x) := by
  cases h
  cases hab
  rfl

end LevelEvolution

namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1500000

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)

/-- The selected root indices have the original root order. -/
theorem strongRootToAmbient_strictMono :
    StrictMono (O.strongRootToAmbient S levels hs B hl) := by
  let roots := O.strongRootToAmbient S levels hs B hl
  have hroot (j : Fin ((O.strongEvolution B S levels hs hl).width 0)) :
      (O.parentEdges B).root (levels 0) ((O.selectedSublevel S levels 0).index j) = roots j := by
    apply O.root_eq_of_component B (levels 0)
    change O.rootIndexEquiv (roots j) = O.strongRootCoord S levels j
    exact O.strongRootToAmbient_coord S levels hs B hl j
  intro i j hij
  have he := ((O.selectedSublevel S levels 0).lt_iff i j).2 hij
  have hle := (O.parentEdges B).root_mono (levels 0) (le_of_lt he)
  rw [hroot i, hroot j] at hle
  exact lt_of_le_of_ne hle (fun he => (ne_of_lt hij) (roots.injective he))

/-- The selected first root remains first. -/
theorem strongRootToAmbient_first (a : Fin (O.width 0)) (ha : ∀ b, b ≠ a → a < b) :
    ∀ b, b ≠ (O.strongRootToAmbient S levels hs B hl).symm a →
      (O.strongRootToAmbient S levels hs B hl).symm a < b := by
  let roots := O.strongRootToAmbient S levels hs B hl
  intro b hb
  have he : roots b ≠ a := fun h => hb (roots.injective (h.trans (roots.apply_symm_apply a).symm))
  exact (O.strongRootToAmbient_strictMono B S levels hs hl).lt_iff_lt.mp
    (by
      change roots (roots.symm a) < roots b
      exact lt_of_eq_of_lt (roots.apply_symm_apply a) (ha _ he))

/-- Boring tuples of the selected evolution and of its actual forest
correspond bijectively at every level. -/
noncomputable def selectedForestBoringTupleEquiv (m : Nat) :
    (O.strongEvolution B S levels hs hl).BoringRootTuple m ≃
      ((O.selectedStrongOrdered B S levels hs hl).toLevelEvolution
        (O.selectedStrongBoringSystem B S levels hs hl)).BoringRootTuple m := by
  let E := O.strongEvolution B S levels hs hl
  let R := O.selectedStrongOrdered B S levels hs hl
  let BR := O.selectedStrongBoringSystem B S levels hs hl
  let e := fun k i => O.selectedForestChildEquiv B S levels hs hl k i
  exact (RootTuple.relabelEquiv E (fun k i => R.Child k i) e m).trans
    (Equiv.cast (congrArg (fun H : LevelEvolution => H.BoringRootTuple m)
      (O.selectedStrongEvolution_eq_relabel B S levels hs hl).symm))

/-- Pointwise pullback of a root-tuple colouring to the actual selected forest. -/
noncomputable def selectedForestRootColour {κ : Type v}
    (colour : (m : Nat) → (O.strongEvolution B S levels hs hl).BoringRootTuple m → κ) :
    (m : Nat) → ((O.selectedStrongOrdered B S levels hs hl).toLevelEvolution
      (O.selectedStrongBoringSystem B S levels hs hl)).BoringRootTuple m → κ :=
  fun m x => colour m ((O.selectedForestBoringTupleEquiv B S levels hs hl m).symm x)

private theorem transport_colour_eq {G F : LevelEvolution} (h : G = F)
    {κ : Type v} (colour : (m : Nat) → F.BoringRootTuple m → κ) :
    (h.symm ▸ colour : (m : Nat) → G.BoringRootTuple m → κ) =
      fun m x => colour m ((Equiv.cast (congrArg (fun H : LevelEvolution => H.BoringRootTuple m) h)) x) := by
  cases h
  rfl

/-- Individual stability in the refinement agrees exactly with stability
in its actual ordered forest. -/
theorem selectedForest_defaultStableAt_iff {κ : Type v}
    (colour : (m : Nat) → (O.strongEvolution B S levels hs hl).BoringRootTuple m → κ)
    (a : Fin ((O.strongEvolution B S levels hs hl).width 0)) (m : Nat)
    (x : (O.strongEvolution B S levels hs hl).BoringRootTuple m) :
    ((O.selectedStrongOrdered B S levels hs hl).toLevelEvolution
        (O.selectedStrongBoringSystem B S levels hs hl)).DefaultStableAt
      ((O.selectedStrongOrdered B S levels hs hl).parentEdges (O.selectedStrongBoringSystem B S levels hs hl))
      a (O.selectedForestRootColour B S levels hs hl colour) m
        (O.selectedForestBoringTupleEquiv B S levels hs hl m x) ↔
      (O.strongEvolution B S levels hs hl).DefaultStableAt
        (O.strongEvolutionParentEdges B S levels hs hl) a colour m x := by
  let E := O.strongEvolution B S levels hs hl
  let P := O.strongEvolutionParentEdges B S levels hs hl
  let R := O.selectedStrongOrdered B S levels hs hl
  let BR := O.selectedStrongBoringSystem B S levels hs hl
  let G := R.toLevelEvolution BR
  let C := fun k i => R.Child k i
  let e := fun k i => O.selectedForestChildEquiv B S levels hs hl k i
  let F := E.relabel C e
  let he : G = F := O.selectedStrongEvolution_eq_relabel B S levels hs hl
  let PG := R.parentEdges BR
  let PF : F.ParentEdges := he ▸ PG
  let χF := RootTuple.relabelColour E C e colour
  let xf := RootTuple.relabelEquiv E C e m x
  have hcol : (he.symm ▸ χF : (m : Nat) → G.BoringRootTuple m → κ) =
      O.selectedForestRootColour B S levels hs hl colour := by
    rw [transport_colour_eq he χF]
    rfl
  have hx : (Equiv.cast (congrArg (fun H : LevelEvolution => H.BoringRootTuple m) he)).symm xf =
      O.selectedForestBoringTupleEquiv B S levels hs hl m x := rfl
  have ht := defaultStableAt_transport he PG χF a a HEq.rfl m xf
  rw [hcol, hx] at ht
  exact ht.symm.trans (E.defaultStableAt_relabel_iff C e P PF
    (O.strongEvolution_target_child_injective B S levels hs hl) a colour m x)

end OrderedForest
end BoringMilliken
