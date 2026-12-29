import BoringMilliken.FreeConeSelection
import BoringMilliken.PathFamilyTail

/-! # Restricting boring paths to free cones

The free evolution inherits safety by hereditary restriction of the actual
joint ambient prescriptions. No independence of cones is required.
-/
namespace BoringMilliken
namespace LevelEvolution
namespace FreeConeSelection

variable {E : LevelEvolution} (F : E.FreeConeSelection) (P : E.PathFamily)

private theorem target_transport (k : Nat) {a b : Fin (E.width k)} (h : a = b)
    (v : E.child k b) : E.target k a (h.symm ▸ v) = E.target k b v := by
  cases h
  rfl

/-- Every ambient path starting at a free root stays in the free cones. -/
theorem path_mem (a : Fin (F.width 0)) (k : Nat) :
    ∃ z, (F.index k).index z = P.node ((F.index 0).index a) k := by
  induction k with
  | zero => exact ⟨a, (P.start _).symm⟩
  | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      let v : E.child k ((F.index k).index z) := hz.symm ▸ P.child ((F.index 0).index a) k
      obtain ⟨w, hw⟩ := F.child_closed k z v
      refine ⟨w, hw.trans ?_⟩
      rw [P.step]
      exact target_transport k hz _

/-- The selected index of an ambient path node. -/
noncomputable def restrictNode (a : Fin (F.width 0)) (k : Nat) : Fin (F.width k) :=
  Classical.choose (F.path_mem P a k)

theorem restrictNode_index (a : Fin (F.width 0)) (k : Nat) :
    (F.index k).index (F.restrictNode P a k) = P.node ((F.index 0).index a) k :=
  Classical.choose_spec (F.path_mem P a k)

private theorem restrictNode_step (a : Fin (F.width 0)) (k : Nat) :
    F.restrictNode P a (k + 1) = F.target k (F.restrictNode P a k)
      ((F.restrictNode_index P a k).symm ▸ P.child ((F.index 0).index a) k) := by
  apply (F.index (k + 1)).injective
  exact (F.restrictNode_index P a (k + 1)).trans
    ((P.step _ k).trans ((target_transport k (F.restrictNode_index P a k) _).symm.trans
      (F.target_index k _ _).symm))

/-- All free-root paths are exactly the ambient paths, in inherited indices. -/
noncomputable def restrictPaths : F.unconditionedEvolution.PathFamily where
  node := F.restrictNode P
  child a k := (show E.child k ((F.index k).index (F.restrictNode P a k)) from
    (F.restrictNode_index P a k).symm ▸ P.child ((F.index 0).index a) k)
  start a := (F.index 0).injective ((F.restrictNode_index P a 0).trans (P.start _))
  step a k := F.restrictNode_step P a k

private theorem induced_some_transport (k : Nat) (r : Fin (E.width 0))
    (active : Fin (E.width 0) → Prop) (hr : active r)
    (z : Fin (E.width k)) (hz : z = P.node r k) :
    P.induced active k z = some (hz.symm ▸ P.child r k) := by
  subst z
  exact P.induced_selected active r hr k

/-- The lifted free prescription is precisely the ambient prescription for
the starting nodes in the selected root set. -/
theorem restrictPaths_induced (k : Nat) :
    ((F.restrictPaths P).induced (fun _ => True) k).liftSublevel (F.index k) =
      P.induced (fun r => ∃ a : Fin (F.width 0), (F.index 0).index a = r) k := by
  classical
  let R := F.restrictPaths P
  let active : Fin (E.width 0) → Prop :=
    fun r => ∃ a : Fin (F.width 0), (F.index 0).index a = r
  change (R.induced (fun _ => True) k).liftSublevel (F.index k) = P.induced active k
  funext z
  by_cases he : ∃ a : Fin (F.width 0), P.node ((F.index 0).index a) k = z
  · obtain ⟨a, rfl⟩ := he
    have hz := F.restrictNode_index P a k
    have hR : (R.induced (fun _ => True) k) (F.restrictNode P a k) =
        some (R.child a k) := R.induced_selected _ a trivial k
    have hl := Prescription.liftSublevel_selected (F.index k) (R.induced (fun _ => True) k)
      (F.restrictNode P a k)
    rw [hR] at hl
    have hp := induced_some_transport P k ((F.index 0).index a) active ⟨a, rfl⟩ _ hz
    exact (congrArg (fun w => (R.induced (fun _ => True) k).liftSublevel (F.index k) w =
      P.induced active k w) hz) ▸ (hl.trans hp.symm)
  · have hp : P.induced active k z = none := by
      by_contra hn
      obtain ⟨r, hr, hnode⟩ := (P.induced_domain active k z).1 hn
      obtain ⟨a, rfl⟩ := hr
      exact he ⟨a, hnode⟩
    rw [hp]
    by_cases hz : ∃ i : Fin (F.width k), (F.index k).index i = z
    · obtain ⟨i, rfl⟩ := hz
      refine (Prescription.liftSublevel_selected (F.index k) (R.induced (fun _ => True) k) i).trans ?_
      by_contra hn
      obtain ⟨a, _, ha⟩ := (R.induced_domain (fun _ => True) k i).1 hn
      change F.restrictNode P a k = i at ha
      exact he ⟨a, (F.restrictNode_index P a k).symm.trans (congrArg (F.index k).index ha)⟩
    · exact Prescription.liftSublevel_unselected _ _ _ (fun i hi => hz ⟨i, hi⟩)

/-- Hereditary safety makes the restriction of any jointly boring ambient
path family jointly boring in the free evolution. -/
theorem restrictPaths_boring (h : Nat) (hb : P.Boring (fun _ => True) h) :
    (F.restrictPaths P).Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring (Prescription.empty.overlay
    (((F.restrictPaths P).induced (fun _ => True) k).liftSublevel (F.index k)))
  rw [F.restrictPaths_induced]
  have he : Prescription.empty.overlay
      (P.induced (fun r => ∃ a : Fin (F.width 0), (F.index 0).index a = r) k) =
      P.induced (fun r => ∃ a : Fin (F.width 0), (F.index 0).index a = r) k := by
    funext x
    simp [Prescription.empty, Prescription.overlay]
  rw [he]
  exact P.boring_restrict _ _ h hb (fun _ _ => trivial) k hk

/-- Any boring ambient tail extending the specified original prefix yields
a jointly boring free tuple with all the prescribed free endpoints. -/
theorem restrict_boring_extension {m h : Nat} {H : LevelEvolution}
    (D : H.ParentEdges) (F : (H.tail m).FreeConeSelection)
    (x : H.BoringRootTuple m) (y : H.BoringRootTuple (m + h))
    (hxy : RootTuple.Extends H D x.1 y.1) :
    ∃ v : F.unconditionedEvolution.BoringRootTuple h,
      ∀ a b, x.1 b = (F.index 0).index a →
        (F.index h).index (v.1 a) = y.1 b := by
  obtain ⟨Q, hQ, hb⟩ := y.2
  let R := Q.tailCompletion (fun _ => True) m
  have hR := Q.tailCompletion_boring (fun _ => True) m h (fun _ => True) hb
  let U := F.restrictPaths R
  refine ⟨⟨fun a => U.node a h, U, fun _ => rfl, F.restrictPaths_boring R h hR⟩, ?_⟩
  intro a b hab
  have hx : Q.node b m = x.1 b := by
    have he := D.root_segment Q b m h
    rw [hQ, hxy b] at he
    exact he.symm
  change (F.index h).index (F.restrictNode R a h) = y.1 b
  rw [F.restrictNode_index, ← hab, ← hx]
  exact (Q.tailCompletion_node (fun _ => True) m b trivial h).trans (hQ b)

end FreeConeSelection
end LevelEvolution
end BoringMilliken
