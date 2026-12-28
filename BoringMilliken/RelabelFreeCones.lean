import BoringMilliken.FreeConeSelection
import BoringMilliken.RelabelEvolution
import BoringMilliken.FreeConeForest

/-! # Free-cone selections under dependent edge relabellings

Relabelling the child choices changes neither the chosen level indices nor
the underlying free-cone geometry.
-/
universe u v w
namespace BoringMilliken
namespace Prescription

/-- Relabelling commutes with inserting a partial map into a sublevel. -/
theorem mapChildren_liftSublevel {m n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}
    (p : OrderedSublevel m n) (f : Prescription (fun i => C (p.index i)))
    (g : ∀ i, C i → D i) :
    mapChildren g (f.liftSublevel p) =
      (mapChildren (fun i => g (p.index i)) f).liftSublevel p := by
  classical
  funext x
  by_cases hx : ∃ i, p.index i = x
  · obtain ⟨i, rfl⟩ := hx
    change (f.liftSublevel p (p.index i)).map (g (p.index i)) = _
    rw [liftSublevel_selected, liftSublevel_selected]
    rfl
  · have hleft := liftSublevel_unselected p f x (not_exists.mp hx)
    have hright := liftSublevel_unselected p (mapChildren (fun i => g (p.index i)) f) x (not_exists.mp hx)
    change (f.liftSublevel p x).map (g x) = _
    rw [hleft, hright]
    rfl

/-- Successive dependent relabellings compose pointwise. -/
theorem mapChildren_comp {n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}
    {H : Fin n → Type w} (f : ∀ i, C i → D i) (g : ∀ i, D i → H i) (x : Prescription C) :
    mapChildren g (mapChildren f x) = mapChildren (fun i z => g i (f i z)) x := by
  funext i
  cases h : x i <;> simp [mapChildren, h]

end Prescription
namespace LevelEvolution.FreeConeSelection

variable {E : LevelEvolution} (F : E.FreeConeSelection)
  (D : (k : Nat) → Fin (E.width k) → Type)
  (e : ∀ k i, E.child k i ≃ D k i)

private theorem safety_ext {m : Nat} {C : Fin m → Type w} (A B : OrderedSafety C)
    (hbor : A.boring = B.boring) (hsafe : A.safe = B.safe) : A = B := by
  cases A
  cases B
  cases hbor
  cases hsafe
  rfl

/-- Transport a free-cone selection along a dependent child relabelling. -/
noncomputable def relabelSelection : (E.relabel D e).FreeConeSelection where
  width := F.width
  index := F.index
  child_closed k i v := by
    obtain ⟨j, hj⟩ := F.child_closed k i ((e k ((F.index k).index i)).symm v)
    exact ⟨j, hj⟩
  predecessor k j := by
    obtain ⟨i, v, hv⟩ := F.predecessor k j
    refine ⟨i, e k ((F.index k).index i) v, ?_⟩
    change E.target k ((F.index k).index i) ((e k ((F.index k).index i)).symm
      (e k ((F.index k).index i) v)) = (F.index (k + 1)).index j
    rw [Equiv.symm_apply_apply]
    exact hv

/-- The selected edge target is the original target after unlabelling. -/
theorem relabelSelection_target (k : Nat) (i : Fin (F.width k))
    (v : D k ((F.index k).index i)) :
    (F.relabelSelection D e).target k i v =
      F.target k i ((e k ((F.index k).index i)).symm v) := by
  apply (F.index (k + 1)).injective
  exact ((F.relabelSelection D e).target_index k i v).trans
    (F.target_index k i ((e k ((F.index k).index i)).symm v)).symm

/-- The induced free-cone boringness is preserved by child relabelling. -/
theorem relabelSelection_boring_iff (k : Nat)
    (f : Prescription (fun i : Fin (F.width k) => D k ((F.index k).index i))) :
    ((F.relabelSelection D e).unconditionedEvolution.safety k).boring f ↔
      (F.unconditionedEvolution.safety k).boring
        (Prescription.mapChildren (fun i => (e k ((F.index k).index i)).symm) f) := by
  change (E.safety k).boring
      (Prescription.mapChildren (fun i => (e k i).symm) (f.liftSublevel (F.index k))) ↔
    (E.safety k).boring
      ((Prescription.mapChildren (fun i => (e k ((F.index k).index i)).symm) f).liftSublevel (F.index k))
  exact Iff.of_eq (congrArg (E.safety k).boring
    (Prescription.mapChildren_liftSublevel (F.index k) f (fun i => (e k i).symm)))

/-- Relabelling the free selection also transports its original safe
choices, not merely the family of boring partial maps. -/
theorem relabelSelection_safety (k : Nat) :
    (F.relabelSelection D e).unconditionedEvolution.safety k =
      (F.unconditionedEvolution.safety k).transport (fun i => e k ((F.index k).index i)) := by
  apply safety_ext
  · funext f
    exact propext (F.relabelSelection_boring_iff D e k f)
  · funext i f
    let p := F.index k
    let g : ∀ j, D k j → E.child k j := fun j => (e k j).symm
    let u := Prescription.mapChildren (fun j => g (p.index j)) f
    have hleft : (Prescription.empty.before (p.index i)).overlay (f.liftSublevel p) = f.liftSublevel p := by
      funext j
      simp [Prescription.before, Prescription.restrict, Prescription.empty, Prescription.overlay]
    have hright : (Prescription.empty.before (p.index i)).overlay (u.liftSublevel p) = u.liftSublevel p := by
      funext j
      simp [Prescription.before, Prescription.restrict, Prescription.empty, Prescription.overlay]
    have hm : Prescription.mapChildren g ((Prescription.empty.before (p.index i)).overlay (f.liftSublevel p)) =
        (Prescription.empty.before (p.index i)).overlay (u.liftSublevel p) := by
      exact (congrArg (Prescription.mapChildren g) hleft).trans
        ((Prescription.mapChildren_liftSublevel p f g).trans hright.symm)
    change e k (p.index i) ((E.safety k).safe (p.index i)
      (Prescription.mapChildren g ((Prescription.empty.before (p.index i)).overlay (f.liftSublevel p)))) =
        e k (p.index i) ((E.safety k).safe (p.index i)
          ((Prescription.empty.before (p.index i)).overlay (u.liftSublevel p)))
    exact congrArg (e k (p.index i)) (congrArg ((E.safety k).safe (p.index i)) hm)

/-- Restriction to free cones commutes with relabelling the entire level
evolution, including its safe-choice operations. -/
theorem relabelSelection_evolution :
    (F.relabelSelection D e).unconditionedEvolution =
      F.unconditionedEvolution.relabel (fun k i => D k ((F.index k).index i))
        (fun k i => e k ((F.index k).index i)) := by
  have ht : (fun k i v => (F.relabelSelection D e).unconditionedEvolution.target k i v) =
      (fun k i v => F.unconditionedEvolution.target k i ((e k ((F.index k).index i)).symm v)) := by
    funext k i v
    exact F.relabelSelection_target D e k i v
  have hs : (fun k => (F.relabelSelection D e).unconditionedEvolution.safety k) =
      (fun k => (F.unconditionedEvolution.safety k).transport (fun i => e k ((F.index k).index i))) := by
    funext k
    exact F.relabelSelection_safety D e k
  change LevelEvolution.mk _ _ _ _ _ = LevelEvolution.mk _ _ _ _ _
  congr 1

/-- A realizing forest remains the same actual forest after relabelling. -/
noncomputable def ForestModel.relabel {q : Nat} (M : F.ForestModel q) :
    (F.relabelSelection D e).ForestModel q where
  forest := M.forest
  enum := M.enum
  target_ancestor := by
    intro k i v
    have h := M.target_ancestor k i ((e k ((F.index k).index i)).symm v)
    change M.forest.Ancestor (M.enum k i) (M.enum (k + 1) ((F.relabelSelection D e).target k i v))
    rw [F.relabelSelection_target D e k i v]
    exact h
  target_injective := by
    intro k i a b hab
    apply (e k ((F.index k).index i)).symm.injective
    apply M.target_injective k i
    exact (F.relabelSelection_target D e k i a).symm.trans
      (hab.trans (F.relabelSelection_target D e k i b))

/-- Relabelling does not alter the ordered forest realization. -/
theorem ForestModel.relabel_ordered {q : Nat} (M : F.ForestModel q) :
    (ForestModel.relabel F D e M).ordered = M.ordered := rfl

/-- The two child identifications agree after undoing the relabelling. -/
theorem ForestModel.relabel_child_unlabel {q : Nat} (M : F.ForestModel q)
    (k : Nat) (i : Fin (F.width k)) (v : M.ordered.Child k i) :
    (e k ((F.index k).index i)).symm
      (((ForestModel.relabel F D e M).childEquiv k i).symm v) =
        (M.childEquiv k i).symm v := by
  let N := ForestModel.relabel F D e M
  have hn := N.ordered_target k i v
  have hm := M.ordered_target k i v
  change (M.ordered.toLevelEvolution N.boringSystem).target k i v =
    (F.relabelSelection D e).target k i ((N.childEquiv k i).symm v) at hn
  rw [F.relabelSelection_target D e k i ((N.childEquiv k i).symm v)] at hn
  apply M.target_injective k i
  exact hn.symm.trans hm

/-- The new child equivalence composed with relabelling is the original
child equivalence. -/
theorem ForestModel.relabel_child_equiv {q : Nat} (M : F.ForestModel q)
    (k : Nat) (i : Fin (F.width k)) :
    (e k ((F.index k).index i)).trans ((ForestModel.relabel F D e M).childEquiv k i) =
      M.childEquiv k i := by
  apply Equiv.ext
  intro v
  let a := e k ((F.index k).index i)
  let b := (ForestModel.relabel F D e M).childEquiv k i
  let c := M.childEquiv k i
  change b (a v) = c v
  have h := ForestModel.relabel_child_unlabel F D e M k i (b (a v))
  change a.symm (b.symm (b (a v))) = c.symm (b (a v)) at h
  have h0 : a.symm (b.symm (b (a v))) = v :=
    (congrArg a.symm (b.symm_apply_apply (a v))).trans (a.symm_apply_apply v)
  have h1 : v = c.symm (b (a v)) := h0.symm.trans h
  have h2 := congrArg c h1
  exact (h2.trans (c.apply_symm_apply (b (a v)))).symm

/-- Successive transports by child equivalences equal transport by their
composition. -/
theorem safety_transport_trans {m : Nat} {C : Fin m → Type u} {D : Fin m → Type v} {H : Fin m → Type w}
    (A : OrderedSafety C) (a : ∀ i, C i ≃ D i) (b : ∀ i, D i ≃ H i) :
    (A.transport a).transport b = A.transport (fun i => (a i).trans (b i)) := by
  apply safety_ext
  · funext f
    change A.boring (Prescription.mapChildren (fun i => (a i).symm)
      (Prescription.mapChildren (fun i => (b i).symm) f)) =
      A.boring (Prescription.mapChildren (fun i => fun x => (a i).symm ((b i).symm x)) f)
    exact congrArg A.boring (Prescription.mapChildren_comp (fun i => (b i).symm)
      (fun i => (a i).symm) f)
  · funext i f
    change b i (a i (A.safe i (Prescription.mapChildren (fun j => (a j).symm)
      (Prescription.mapChildren (fun j => (b j).symm) f)))) =
      b i (a i (A.safe i (Prescription.mapChildren (fun j => fun x => (a j).symm ((b j).symm x)) f)))
    exact congrArg (fun x => b i (a i (A.safe i x)))
      (Prescription.mapChildren_comp (fun i => (b i).symm) (fun i => (a i).symm) f)

/-- Relabelling the free evolution leaves the actual realized ordered-safety
system unchanged, including its safe-choice operations. -/
theorem ForestModel.relabel_boringSystem {q : Nat} (M : F.ForestModel q) :
    (ForestModel.relabel F D e M).boringSystem = M.boringSystem := by
  funext k
  let N := ForestModel.relabel F D e M
  change ((F.relabelSelection D e).unconditionedEvolution.safety k).transport (N.childEquiv k) =
    (F.unconditionedEvolution.safety k).transport (M.childEquiv k)
  have hrel := congrArg (fun A => A.transport (N.childEquiv k)) (F.relabelSelection_safety D e k)
  have htrans := safety_transport_trans (F.unconditionedEvolution.safety k)
    (fun i => e k ((F.index k).index i)) (N.childEquiv k)
  have he : (fun i => (e k ((F.index k).index i)).trans (N.childEquiv k i)) = M.childEquiv k := by
    funext i
    exact ForestModel.relabel_child_equiv F D e M k i
  exact hrel.trans (htrans.trans (congrArg ((F.unconditionedEvolution.safety k).transport) he))

end LevelEvolution.FreeConeSelection
end BoringMilliken
