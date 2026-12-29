import BoringMilliken.PosetEnvelope
import BoringMilliken.PosetFiniteEmbedding
import BoringMilliken.SchemeCompression

/-! # Schedules and the common basic choices for bounded envelopes -/
namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest

namespace Envelope

variable {k : Nat} (w : Fin k → Word) (m : Nat)

theorem marks_pos : 0 < (marks w m).card :=
  Finset.card_pos.mpr ⟨0, zero_marked w m⟩

/-- Increasing enumeration of the marked levels, then consecutive levels
after the last mark. Padding this way costs no new omitted splits. -/
noncomputable def schedule : Nat → Nat :=
  extendFiniteLevels (marks_pos w m) ((marks w m).orderEmbOfFin rfl)

theorem schedule_strict : StrictMono (schedule w m) :=
  extendFiniteLevels_strict (marks_pos w m) _ ((marks w m).orderEmbOfFin rfl).strictMono

theorem schedule_marked {j : Nat} (hj : j ∈ marks w m) :
    ∃ n < (marks w m).card, schedule w m n = j := by
  have hr : j ∈ Set.range ((marks w m).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  obtain ⟨n,hn⟩ := hr
  exact ⟨n.val,n.isLt,(extendFiniteLevels_agrees (marks_pos w m) _ n).trans hn⟩

theorem schedule_zero : schedule w m 0 = 0 := by
  obtain ⟨n,hn,hzero⟩ := schedule_marked w m (zero_marked w m)
  have h := (schedule_strict w m).monotone (Nat.zero_le n)
  omega

/-- The selected height may be padded to the common bound; every word
ends on one of the first boundedly many selected levels. -/
theorem schedule_terminal (r : Fin k) :
    ∃ n < 1+k+4^k, schedule w m n = (w r).length := by
  obtain ⟨n,hn,he⟩ := schedule_marked w m (terminal_marked w m r)
  exact ⟨n,hn.trans_le (marks_card w m),he⟩

end Envelope

namespace BinaryForestModel

variable {T : Forest 2} {O : OrderedForest T} (M : BinaryForestModel O)

/-- Every monotone bit function defines a full boring basic choice. -/
noncomputable def bitChoice {n : Nat} (p : BinaryNode n → Bit)
    (hp : ∀ x y, StarLE x y → p x ≤ p y) :
    O.BasicChoice M.boringSystem n where
  child x := (M.childBit n x).symm (p (M.node n x))
  boring := by
    apply (M.boringSystem_iff _).2
    intro x y a b h ha hb
    have ha' := Option.some.inj ha
    have hb' := Option.some.inj hb
    rw [← ha',← hb',Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hp _ _ h

theorem bitChoice_image {n : Nat} (p : BinaryNode n → Bit)
    (hp : ∀ x y, StarLE x y → p x ≤ p y) (x : Fin (O.width n)) :
    M.node (n+1) ((M.bitChoice p hp).image x) = (M.node n x).append (p (M.node n x)) := by
  let c := (M.childBit n x).symm (p (M.node n x))
  have h := M.append_eq n x c
  rw [Equiv.apply_symm_apply] at h
  exact h

end BinaryForestModel

namespace BinaryScheme

variable (f : BinaryScheme)

noncomputable def repeatChoice (j : Nat) (i : Fin (f.levels j)) :
    binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (f.levels j) :=
  concreteBinaryModel.bitChoice (fun x => x.bits i) (fun _ _ h => h.2 i)

noncomputable def zeroChoice (j : Nat) :
    binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (f.levels j) :=
  concreteBinaryModel.bitChoice (fun _ => 0) (fun _ _ _ => le_rfl)

end BinaryScheme

namespace Envelope

variable {k : Nat} (w : Fin k → Word) (m : Nat)

/-- At every unmarked split before m, remember its first equal column.
The zero choice at all other levels is immaterial to the prescribed paths. -/
noncomputable def repeatIndex (j : Nat) (hj : j < m) (hs : j ∉ marks w m) : Nat :=
  Classical.choose (skipped_letter w m j hj hs)

theorem repeatIndex_spec (j : Nat) (hj : j < m) (hs : j ∉ marks w m) :
    repeatIndex w m j hj hs ∈ marks w m ∧ repeatIndex w m j hj hs < j ∧
      ∀ r : Fin k, j < (w r).length →
        letter (w r) (repeatIndex w m j hj hs) = letter (w r) j :=
  Classical.choose_spec (skipped_letter w m j hj hs)

noncomputable def choices (f : BinaryScheme) (j : Nat) :
    binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (f.levels j) := by
  classical
  exact if h : j < m ∧ j ∉ marks w m then
    f.repeatChoice j ⟨f.levels (repeatIndex w m j h.1 h.2),
      f.levels_strict (repeatIndex_spec w m j h.1 h.2).2.1⟩
    else f.zeroChoice j

theorem choices_eq_repeat (f : BinaryScheme) (j : Nat) (hj : j < m)
    (hs : j ∉ marks w m) :
    choices w m f j =
      f.repeatChoice j ⟨f.levels (repeatIndex w m j hj hs),
        f.levels_strict (repeatIndex_spec w m j hj hs).2.1⟩ := by
  classical
  simp [choices, hj, hs]

end Envelope
end BoringMilliken.PosetWords
