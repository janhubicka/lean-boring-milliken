import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # Vector-colour reduction for finite envelopes

This elementary Ramsey transfer is independent of the kind of envelope.
Once every object in a copy is covered by one of a bounded collection of
patterns in a homogeneous envelope, the number of colours is bounded by
the number of patterns, not the number of envelope colours.
-/

namespace BoringMilliken

theorem envelope_colour_bound {Object Envelope Pattern Colour : Type*}
    [Fintype Pattern] [DecidableEq Colour]
    (χ : Object → Colour) (profile : Envelope → Pattern → Colour)
    (selected : Envelope → Prop) (inCopy : Object → Prop)
    (v : Pattern → Colour)
    (homogeneous : ∀ s, selected s → profile s = v)
    (cover : ∀ e, inCopy e →
      ∃ s p, selected s ∧ χ e = profile s p) :
    ∃ palette : Finset Colour,
      palette.card ≤ Fintype.card Pattern ∧ ∀ e, inCopy e → χ e ∈ palette := by
  refine ⟨Finset.univ.image v, Finset.card_image_le.trans (by simp), ?_⟩
  intro e he
  obtain ⟨s, p, hs, hc⟩ := cover e he
  rw [homogeneous s hs] at hc
  rw [hc]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

end BoringMilliken
