import BoringMilliken.DefaultSuccessors
import BoringMilliken.MonotoneSafety

namespace BoringMilliken.MonotoneExample

/-- Three comparable nodes with two labels at each node. -/
def data : MonotoneLabelData (fun _ : Fin 3 => Fin 2) (Fin 2) where
  precedes := (· < ·)
  trans := fun h₁ h₂ => lt_trans h₁ h₂
  ordered := fun h => h
  label := fun _ c => c
  choose := fun _ c => c
  label_choose := by intro a c; rfl

/-- The middle node really has no fixed universally safe successor. -/
example (v : Fin 2) : ¬ data.orderedSafety.UniversallySafe 1 v := by
  exact data.no_universallySafe_between (i := 0) (j := 2)
    (by change (0 : Fin 3) < 1; decide) (by change (1 : Fin 3) < 2; decide)
    (lo := 0) (hi := 1) (by decide) v

/-- A default successor need not be the least child in any lexical order. -/
def nonminimalDefault : OrderedSafety (fun _ : Fin 1 => Bool) where
  boring := fun _ => True
  nonempty := ⟨Prescription.empty, trivial⟩
  hereditary := by intro f hf keep; trivial
  safe := fun _ _ => true
  safety := by intro f hf x hx; trivial

example : nonminimalDefault.defaultChild 0 = true := rfl
example : nonminimalDefault.boring nonminimalDefault.defaultMap :=
  nonminimalDefault.defaultMap_boring

end BoringMilliken.MonotoneExample
