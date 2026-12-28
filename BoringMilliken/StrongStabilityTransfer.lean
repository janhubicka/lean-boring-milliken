import BoringMilliken.StableTupleExtension
import BoringMilliken.StrongHomogeneousTransfer
import BoringMilliken.PathFamilyTail

/-! # Transfer of stability into a selected strong product

If selected default paths agree with ambient defaults at the distinguished
coordinate, stability of an ambient tuple restricts to the corresponding
tuple in the selected strong product. Joint boringness is retained by the
existing path-lifting theorem.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1000000

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : O.BoringStrongProduct B S levels hs hl)

/-- Stability transfers to a selected tuple whenever its distinguished
selected default paths are the corresponding original default paths. -/
theorem strongSelected_defaultStableAt_of_ambient {κ : Type u}
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (m : Nat) (a : Fin ((O.strongEvolution B S levels hs hl).width 0))
    (x : (O.strongEvolution B S levels hs hl).BoringRootTuple m)
    (hpaths : ∀ t, HEq ((O.selectedSublevel S levels (m + t)).index
      (((O.strongEvolution B S levels hs hl).tail m).defaultPath (x.1 a) t))
      (((O.toLevelEvolution B).tail (levels m)).defaultPath
        ((O.selectedSublevel S levels m).index (x.1 a)) (strongOffset levels m t)))
    (hstable : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B)
      (O.strongRootToAmbient S levels hs B hl a) colour (levels m)
      (O.strongBoringRootTupleToAmbient B S levels hs hl hS.ambient_root_boring hS.boundary_boring m x)) :
    (O.strongEvolution B S levels hs hl).DefaultStableAt
      (O.strongEvolutionParentEdges B S levels hs hl) a
      (O.strongSelectedRootColour B S levels hs hl hS.ambient_root_boring hS.boundary_boring colour) m x := by
  let E := O.strongEvolution B S levels hs hl
  let D := O.strongEvolutionParentEdges B S levels hs hl
  let H := O.toLevelEvolution B
  let roots := O.strongRootToAmbient S levels hs B hl
  let xA := O.strongBoringRootTupleToAmbient B S levels hs hl hS.ambient_root_boring hS.boundary_boring m x
  intro t y hxy hydefault
  obtain ⟨P, hp, hbor⟩ := y.2
  have hprefix (j : Fin (E.width 0)) : P.node j m = x.1 j := by
    have he := D.root_segment P j m t
    rw [hp j, hxy j] at he
    exact he.symm
  let Q := P.tailCompletion (fun _ => True) m
  have hQ : Q.Boring (fun _ => True) t :=
    P.tailCompletion_boring (fun _ => True) m t (fun _ => True) hbor
  have hQend (j : Fin (E.width 0)) : Q.node (x.1 j) t = y.1 j := by
    rw [← hprefix j]
    exact (P.tailCompletion_node (fun _ => True) m j trivial t).trans (hp j)
  obtain ⟨R, hR, hRend⟩ := O.strongEvolution_fullLift B S levels hs hl hS.boundary_boring m Q t hQ
  let off := strongOffset levels m t
  let z := RootTuple.image H xA R hR
  have hlev : levels m + off = levels (m + t) := strongOffset_level levels hl m t
  have himage : RootTuple.castBoringLevel hlev z =
      O.strongBoringRootTupleToAmbient B S levels hs hl hS.ambient_root_boring hS.boundary_boring (m + t) y := by
    apply Subtype.ext
    funext b
    apply eq_of_heq
    have hc := RootTuple.castLevel_apply_heq hlev z.1 b
    let j := roots.symm b
    have hidx : xA.1 b = (O.selectedSublevel S levels m).index (x.1 j) := rfl
    have hr := hRend (x.1 j)
    have he := congrArg (O.selectedSublevel S levels (m + t)).index (hQend j)
    apply hc.trans
    change HEq (R.node (xA.1 b) off)
      ((O.selectedSublevel S levels (m + t)).index (y.1 j))
    rw [hidx]
    exact hr.trans (heq_of_eq he)
  have hxa : xA.1 (roots a) = (O.selectedSublevel S levels m).index (x.1 a) :=
    O.strongRootTupleToAmbient_apply B S levels hs hl m x.1 a
  have hdefault : R.node (xA.1 (roots a)) off =
      (H.tail (levels m)).defaultPath (xA.1 (roots a)) off := by
    apply eq_of_heq
    rw [hxa]
    have hr := hRend (x.1 a)
    have hy := congrArg (O.selectedSublevel S levels (m + t)).index (hQend a)
    have hd := congrArg (O.selectedSublevel S levels (m + t)).index hydefault
    exact hr.trans ((heq_of_eq hy).trans ((heq_of_eq hd).trans (hpaths t)))
  have hc := hstable off z (RootTuple.image_extends H (O.parentEdges B) xA R hR) hdefault
  change colour (levels (m + t))
    (O.strongBoringRootTupleToAmbient B S levels hs hl hS.ambient_root_boring hS.boundary_boring (m + t) y) =
      colour (levels m) xA
  rw [← himage]
  exact (RootTuple.colour_cast H colour hlev z).trans hc

end OrderedForest
end BoringMilliken
