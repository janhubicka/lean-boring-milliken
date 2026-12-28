import BoringMilliken.RootSetDefaultVector
import BoringMilliken.TailPrefix

/-! # The original colouring above a family of boring prefixes

Different distinguished nodes may have different original boring prefixes.
Adjoin each one's default branch to the same free-cone tuple, then prepend
its own prefix before applying the original colouring. The construction
retains the actual free endpoints and makes no independence assumption.
-/
namespace BoringMilliken
namespace LevelEvolution
namespace ParentEdges

variable {E : LevelEvolution} (D : E.ParentEdges)

/-- At the initial level the selected ordered indices are precisely the
chosen root set. -/
theorem rootSetIndex_zero_mem_iff (roots : Finset (Fin (E.width 0)))
    (r : Fin (E.width 0)) :
    (∃ q, (D.rootSetIndex roots 0).index q = r) ↔ r ∈ roots := by
  constructor
  · rintro ⟨q, hq⟩
    have h := D.rootSetIndex_root roots 0 q
    change (D.rootSetIndex roots 0).index q ∈ roots at h
    rw [hq] at h
    exact h
  · intro hr
    apply (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots 0) r).2
    exact (D.mem_rootSetNodes roots 0 r).2 hr

/-- Safely adjoin a default branch to the common boring free-cone tuple. -/
noncomputable def rootSetAdjoinDefault
    (roots : Finset (Fin (E.width 0))) (branch : Fin (E.width 0))
    (hleft : ∀ r ∈ roots, branch < r) (h : Nat)
    (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    E.BoringRootTuple h :=
  (D.rootSetDefaultBranch roots branch hleft).defaultAdjoinBranch
    (D.rootSetDefaultBranch_child roots branch hleft) h x

/-- The distinguished endpoint is the original default path. -/
theorem rootSetAdjoinDefault_branch
    (roots : Finset (Fin (E.width 0))) (branch : Fin (E.width 0))
    (hleft : ∀ r ∈ roots, branch < r) (h : Nat)
    (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    (D.rootSetAdjoinDefault roots branch hleft h x).1 branch = E.defaultPath branch h := by
  exact (D.rootSetDefaultBranch roots branch hleft).defaultAdjoinBranch_branch
    (D.rootSetDefaultBranch_child roots branch hleft) h x

/-- Every chosen free-cone endpoint is preserved. -/
theorem rootSetAdjoinDefault_free
    (roots : Finset (Fin (E.width 0))) (branch : Fin (E.width 0))
    (hleft : ∀ r ∈ roots, branch < r) (h : Nat)
    (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h)
    (a : Fin ((D.rootSetFreeCones roots).width 0)) :
    (D.rootSetAdjoinDefault roots branch hleft h x).1 ((D.rootSetIndex roots 0).index a) =
      (D.rootSetIndex roots h).index (x.1 a) := by
  exact (D.rootSetDefaultBranch roots branch hleft).defaultAdjoinBranch_free
    (D.rootSetDefaultBranch_child roots branch hleft) h x a

end ParentEdges

variable (E : LevelEvolution) {m : Nat} (D : (E.tail m).ParentEdges)

/-- The actual original boring tuple above one specified boring prefix. -/
noncomputable def RootTuple.rootSetPrefixTuple
    (base : E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branch : Fin ((E.tail m).width 0)) (hleft : ∀ r ∈ roots, branch < r)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    E.BoringRootTuple (m + h) :=
  RootTuple.prependTail E base (D.rootSetAdjoinDefault roots branch hleft h x)

/-- The completed tuple extends its own original prefix. -/
theorem RootTuple.rootSetPrefixTuple_extends (D₀ : E.ParentEdges)
    (base : E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branch : Fin ((E.tail m).width 0)) (hleft : ∀ r ∈ roots, branch < r)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    RootTuple.Extends E D₀ base.1 (RootTuple.rootSetPrefixTuple E D base roots branch hleft h x).1 :=
  RootTuple.prependTail_extends E D₀ base (D.rootSetAdjoinDefault roots branch hleft h x)

/-- At the distinguished original root, the endpoint is its default path
above that prefix. -/
theorem RootTuple.rootSetPrefixTuple_branch
    (base : E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branch : Fin ((E.tail m).width 0)) (hleft : ∀ r ∈ roots, branch < r)
    (a : Fin (E.width 0)) (ha : base.1 a = branch)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    (RootTuple.rootSetPrefixTuple E D base roots branch hleft h x).1 a =
      (E.tail m).defaultPath branch h := by
  change (D.rootSetAdjoinDefault roots branch hleft h x).1 (base.1 a) = _
  rw [ha]
  exact D.rootSetAdjoinDefault_branch roots branch hleft h x

/-- Each original coordinate lying among the free roots receives precisely
the corresponding selected free endpoint. -/
theorem RootTuple.rootSetPrefixTuple_free
    (base : E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branch : Fin ((E.tail m).width 0)) (hleft : ∀ r ∈ roots, branch < r)
    (a : Fin (E.width 0)) (q : Fin ((D.rootSetFreeCones roots).width 0))
    (ha : base.1 a = (D.rootSetIndex roots 0).index q)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    (RootTuple.rootSetPrefixTuple E D base roots branch hleft h x).1 a =
      (D.rootSetIndex roots h).index (x.1 q) := by
  change (D.rootSetAdjoinDefault roots branch hleft h x).1 (base.1 a) = _
  rw [ha]
  exact D.rootSetAdjoinDefault_free roots branch hleft h x q

/-- Two boring prefixes with the same free source have the same free
endpoint, even if their distinguished default branches are different. -/
theorem RootTuple.rootSetPrefixTuple_free_eq
    (base₁ base₂ : E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branch₁ branch₂ : Fin ((E.tail m).width 0))
    (hleft₁ : ∀ r ∈ roots, branch₁ < r) (hleft₂ : ∀ r ∈ roots, branch₂ < r)
    (a : Fin (E.width 0)) (ha : base₁.1 a = base₂.1 a) (hmem : base₁.1 a ∈ roots)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) :
    (RootTuple.rootSetPrefixTuple E D base₁ roots branch₁ hleft₁ h x).1 a =
      (RootTuple.rootSetPrefixTuple E D base₂ roots branch₂ hleft₂ h x).1 a := by
  obtain ⟨q, hq⟩ := (D.rootSetIndex_zero_mem_iff roots (base₁.1 a)).2 hmem
  have h₁ : base₁.1 a = (D.rootSetIndex roots 0).index q := hq.symm
  have h₂ : base₂.1 a = (D.rootSetIndex roots 0).index q := ha.symm.trans h₁
  exact (RootTuple.rootSetPrefixTuple_free E D base₁ roots branch₁ hleft₁ a q h₁ h x).trans
    (RootTuple.rootSetPrefixTuple_free E D base₂ roots branch₂ hleft₂ a q h₂ h x).symm

/-- The finite vector of original colours, with a different boring prefix
for each default branch. -/
noncomputable def rootSetPrefixColourVector {ι : Type u} {κ : Type v}
    (base : ι → E.BoringRootTuple m) (roots : Finset (Fin ((E.tail m).width 0)))
    (branches : ι → Fin ((E.tail m).width 0))
    (hleft : ∀ i r, r ∈ roots → branches i < r)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (h : Nat) (x : (D.rootSetFreeCones roots).unconditionedEvolution.BoringRootTuple h) : ι → κ :=
  fun i => colour (m + h) (RootTuple.rootSetPrefixTuple E D (base i) roots
    (branches i) (hleft i) h x)

end LevelEvolution
end BoringMilliken
