import BoringMilliken.PrioritySlices
import BoringMilliken.RelabelHasHomogeneous

/-! # Default stability is invariant under edge relabelling

Relabelling children changes neither node indices nor default paths. This
lets a stability claim for an ordered evolution be used on an actual forest
whose child labels are equivalent to those of the evolution.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)
variable (D : (k : Nat) → Fin (E.width k) → Type u)
variable (e : ∀ k x, E.child k x ≃ D k x)

/-- The selected default path has exactly the same nodes after relabelling. -/
theorem relabel_defaultPath (x : Fin (E.width 0)) (h : Nat) :
    (E.relabel D e).defaultPath x h = E.defaultPath x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
      have hF := (E.relabel D e).defaultPath_step x h
      have hE := E.defaultPath_step x h
      have hs : (E.relabel D e).target h ((E.relabel D e).defaultPath x h)
          (((E.relabel D e).safety h).defaultChild ((E.relabel D e).defaultPath x h)) =
          E.target h ((E.relabel D e).defaultPath x h)
            ((E.safety h).defaultChild ((E.relabel D e).defaultPath x h)) := by
        change E.target h ((E.relabel D e).defaultPath x h)
          ((e h ((E.relabel D e).defaultPath x h)).symm
            ((e h ((E.relabel D e).defaultPath x h)) ((E.safety h).safe _
              (Prescription.mapChildren (fun i => (e h i).symm) Prescription.empty)))) = _
        simp only [Prescription.mapChildren_empty, Equiv.symm_apply_apply, OrderedSafety.defaultChild]
      have hn := congrArg (fun z => E.target h z ((E.safety h).defaultChild z)) ih
      exact hF.trans (hs.trans (hn.trans hE.symm))

/-- Default stability for the original colouring is equivalent to default
stability for its pullback along the root-tuple relabelling. -/
theorem defaultStableColour_relabel_iff {κ : Type v}
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ) :
    (E.relabel D e).DefaultStableColour a (RootTuple.relabelColour E D e colour) ↔
      E.DefaultStableColour a colour := by
  let F := E.relabel D e
  constructor
  · intro hs n h x Q hQ hdef
    let xf := RootTuple.relabelEquiv E D e n x
    let Qf := Q.relabelTail E D e n
    have hQf : Qf.Boring (fun _ => True) h :=
      (Q.relabelTail_boring_iff E D e n _ h).2 hQ
    have hpath : ((F.tail n).defaultPath (xf.1 a) h) =
        ((E.tail n).defaultPath (x.1 a) h) :=
      (E.tail n).relabel_defaultPath (fun k i => D (n + k) i) (fun k i => e (n + k) i) (x.1 a) h
    have hdef' : Qf.node (xf.1 a) h = (F.tail n).defaultPath (xf.1 a) h :=
      hdef.trans hpath.symm
    have hc := hs n h xf Qf hQf hdef'
    have he := RootTuple.relabel_image E D e n h x Q hQ
    change colour (n + h) ((RootTuple.relabelEquiv E D e (n + h)).symm
      (RootTuple.image F xf Qf hQf)) = colour n ((RootTuple.relabelEquiv E D e n).symm xf) at hc
    rw [← he] at hc
    simpa only [xf, Equiv.symm_apply_apply] using hc
  · intro hs n h xf Qf hQf hdef
    let x := (RootTuple.relabelEquiv E D e n).symm xf
    let Q := Qf.unlabel (E.tail n) (fun k i => D (n + k) i) (fun k i => e (n + k) i)
    have hQ : Q.Boring (fun _ => True) h :=
      (Qf.unlabel_boring_iff (E.tail n) (fun k i => D (n + k) i) (fun k i => e (n + k) i) _ h).2 hQf
    have hpath : ((F.tail n).defaultPath (xf.1 a) h) =
        ((E.tail n).defaultPath (x.1 a) h) :=
      (E.tail n).relabel_defaultPath (fun k i => D (n + k) i) (fun k i => e (n + k) i) (x.1 a) h
    have hdef' : Q.node (x.1 a) h = (E.tail n).defaultPath (x.1 a) h := hdef.trans hpath
    have hc := hs n h x Q hQ hdef'
    have himage : (RootTuple.relabelEquiv E D e (n + h)).symm (RootTuple.image F xf Qf hQf) =
        RootTuple.image E x Q hQ := by
      apply Subtype.ext
      rfl
    change colour (n + h) ((RootTuple.relabelEquiv E D e (n + h)).symm
      (RootTuple.image F xf Qf hQf)) = colour n x
    rw [himage]
    exact hc



/-- Transport default stability across equality of complete level evolutions. -/
theorem defaultStableColour_transport_back {E F : LevelEvolution} (h : E = F)
    (a : Fin (E.width 0)) (b : Fin (F.width 0)) (hab : HEq a b)
    {κ : Type v} (colour : (n : Nat) → F.BoringRootTuple n → κ) :
    F.DefaultStableColour b colour ↔ E.DefaultStableColour a (h.symm ▸ colour) := by
  cases h
  have he : a = b := eq_of_heq hab
  subst b
  rfl

/-- Transport the existence of a homogeneous map across equality of
complete level evolutions, preserving the original colouring. -/
theorem exists_oneLevelHomogeneous_transport {E F : LevelEvolution} (h : E = F)
    (P : E.ParentEdges) {κ : Type v} (colour : (n : Nat) → F.BoringRootTuple n → κ) :
    (∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous E P m base (h.symm ▸ colour) 1 c) ↔
    (∃ (m : Nat) (base : F.BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous F (h ▸ P) m base colour 1 c) := by
  cases h
  rfl

end LevelEvolution
end BoringMilliken
