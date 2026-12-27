import BoringMilliken.RelabelEvolution
import BoringMilliken.HomogeneousRestriction
import BoringMilliken.ParentDecoderUniqueness

/-! # Transporting homogeneous witnesses across edge relabellings

The nodes and their indices remain fixed, while each parent's children are
relabelled by an equivalence. A single colour and the exact base tuple are
preserved when a full boring homogeneous witness is transported either way.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)
variable (D : (k : Nat) → Fin (E.width k) → Type u)
variable (e : ∀ k x, E.child k x ≃ D k x)

/-- Transport a level-indexed colouring to the relabelled evolution. -/
def RootTuple.relabelColour {κ : Type v}
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : (E.relabel D e).BoringRootTuple n) : κ :=
  colour n ((RootTuple.relabelEquiv E D e n).symm x)

/-- Existence of a full homogeneous witness is preserved and reflected by
relabeling, including its source level, base, and colour. -/
theorem RootTuple.relabel_hasHomogeneous_iff {κ : Type v} (P : E.ParentEdges)
    (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (t : Nat) (c : κ) :
    RootTuple.HasHomogeneous (E.relabel D e) (P.relabel E D e) m
      (RootTuple.relabelEquiv E D e m base) (RootTuple.relabelColour E D e colour) t c ↔
    RootTuple.HasHomogeneous E P m base colour t c := by
  let F := E.relabel D e
  constructor
  · rintro ⟨h, Qf, hQf, hf⟩
    let Q := Qf.unlabel (E.tail (m + t))
      (fun k a => D ((m + t) + k) a) (fun k a => e ((m + t) + k) a)
    have hQ : Q.Boring (fun _ => True) h :=
      ((Qf.unlabel_boring_iff (E.tail (m + t))
        (fun k a => D ((m + t) + k) a) (fun k a => e ((m + t) + k) a) _ h).2 hQf)
    refine ⟨h, Q, hQ, ?_⟩
    intro x hx
    let xf := RootTuple.relabelEquiv E D e (m + t) x
    have hxf : RootTuple.Extends F (P.relabel E D e)
        (RootTuple.relabelEquiv E D e m base).1 xf.1 :=
      (RootTuple.relabel_extends_iff E D e P base.1 x.1).2 hx
    have hc := hf xf hxf
    have himage : (RootTuple.relabelEquiv E D e ((m + t) + h)).symm
        (RootTuple.image F xf Qf hQf) = RootTuple.image E x Q hQ := by
      apply Subtype.ext
      rfl
    change colour ((m + t) + h)
      ((RootTuple.relabelEquiv E D e ((m + t) + h)).symm
        (RootTuple.image F xf Qf hQf)) = c at hc
    rw [himage] at hc
    exact hc
  · rintro ⟨h, Q, hQ, hh⟩
    let Qf := Q.relabelTail E D e (m + t)
    have hQf : Qf.Boring (fun _ => True) h :=
      ((Q.relabelTail_boring_iff E D e (m + t) _ h).2 hQ)
    refine ⟨h, Qf, hQf, ?_⟩
    intro xf hxf
    let x := (RootTuple.relabelEquiv E D e (m + t)).symm xf
    have hx : RootTuple.Extends E P base.1 x.1 :=
      (RootTuple.relabel_extends_iff E D e P base.1 x.1).1 hxf
    have hc := hh x hx
    have himage : (RootTuple.relabelEquiv E D e ((m + t) + h)).symm
        (RootTuple.image F xf Qf hQf) = RootTuple.image E x Q hQ := by
      apply Subtype.ext
      rfl
    change colour ((m + t) + h)
      ((RootTuple.relabelEquiv E D e ((m + t) + h)).symm
        (RootTuple.image F xf Qf hQf)) = c
    rw [himage]
    exact hc

/-- If edge targets are injective, the same result holds for any actual
parent decoder on the relabelled evolution. -/
theorem RootTuple.relabel_hasHomogeneous_iff_anyDecoder {κ : Type v}
    (P : E.ParentEdges) (P' : (E.relabel D e).ParentEdges)
    (hinj : ∀ k x, Function.Injective (E.target k x))
    (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (t : Nat) (c : κ) :
    RootTuple.HasHomogeneous (E.relabel D e) P' m
      (RootTuple.relabelEquiv E D e m base) (RootTuple.relabelColour E D e colour) t c ↔
    RootTuple.HasHomogeneous E P m base colour t c := by
  have hp : P' = P.relabel E D e := by
    apply ParentEdges.eq_of_child_target_injective
    intro k x a b h
    apply (e k x).symm.injective
    exact hinj k x h
  rw [hp]
  exact RootTuple.relabel_hasHomogeneous_iff E D e P m base colour t c

end LevelEvolution
end BoringMilliken
