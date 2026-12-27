import BoringMilliken.OrderedSafety
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-! # Monotone-label boring systems

Labels form a linear order with a least element. Each node offers a child
of each label, and the strict relation on nodes is transitive and refines
the given level order. Monotonicity of the labels gives ordered safety.
-/
namespace BoringMilliken

universe u v

namespace OrderedSafety
variable {n : Nat} {Child : Fin n → Type u}

/-- A fixed successor is safe against every boring prescription that does
not already prescribe the node. -/
def UniversallySafe (B : OrderedSafety Child) (x : Fin n) (v : Child x) : Prop :=
  ∀ f, B.boring f → f x = none → B.boring (f.insert x v)

end OrderedSafety

/-- Label data and an order-compatible transitive relation on one level. -/
structure MonotoneLabelData {n : Nat} (Child : Fin n → Type u) (C : Type v)
    [LinearOrder C] [OrderBot C] where
  precedes : Fin n → Fin n → Prop
  trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c
  ordered : ∀ {a b}, precedes a b → a < b
  label : ∀ a, Child a → C
  choose : ∀ a, C → Child a
  label_choose : ∀ a c, label a (choose a c) = c

namespace MonotoneLabelData
variable {n : Nat} {Child : Fin n → Type u} {C : Type v} [LinearOrder C] [OrderBot C]
  (P : MonotoneLabelData Child C)

/-- Every pair of prescribed comparable nodes receives monotone labels. -/
def Boring (f : Prescription Child) : Prop :=
  ∀ a b, P.precedes a b → ∀ u v, f a = some u → f b = some v → P.label a u ≤ P.label b v

/-- A missing prescription contributes the bottom label. -/
def labelOrBot (f : Prescription Child) (a : Fin n) : C :=
  (f a).elim ⊥ (P.label a)

/-- The maximum of labels prescribed at predecessors (or bottom). -/
noncomputable def maxBefore (x : Fin n) (f : Prescription Child) : C := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun a => P.precedes a x)).sup (P.labelOrBot f)

theorem labelOrBot_before (f : Prescription Child) {a x : Fin n} (hax : P.precedes a x) :
    P.labelOrBot (f.before x) a = P.labelOrBot f a := by
  have hlt : a < x := P.ordered hax
  simp [labelOrBot, Prescription.before, Prescription.restrict, hlt]

theorem le_maxBefore (f : Prescription Child) {a x : Fin n} (hax : P.precedes a x) :
    P.labelOrBot f a ≤ P.maxBefore x f := by
  classical
  unfold maxBefore
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)

theorem maxBefore_le_label (f : Prescription Child) (hf : P.Boring f)
    {x b : Fin n} (hxb : P.precedes x b) (v : Child b) (hv : f b = some v) :
    P.maxBefore x (f.before x) ≤ P.label b v := by
  classical
  unfold maxBefore
  apply Finset.sup_le
  intro a ha
  have hax : P.precedes a x := (Finset.mem_filter.mp ha).2
  rw [P.labelOrBot_before f hax]
  cases he : f a with
  | none => simp [labelOrBot, he]
  | some u =>
      simpa [labelOrBot, he] using hf a b (P.trans hax hxb) u v he hv

/-- The manuscript's monotone-label construction satisfies ordered safety. -/
noncomputable def orderedSafety : OrderedSafety Child where
  boring := P.Boring
  nonempty := ⟨Prescription.empty, by intro a b hab u v hu; simp [Prescription.empty] at hu⟩
  hereditary := by
    intro f hf keep a b hab u v hu hv
    apply hf a b hab u v
    · by_cases h : keep a = true
      · simpa [Prescription.restrict, h] using hu
      · have : keep a = false := by cases hk : keep a <;> simp_all
        simp [Prescription.restrict, this] at hu
    · by_cases h : keep b = true
      · simpa [Prescription.restrict, h] using hv
      · have : keep b = false := by cases hk : keep b <;> simp_all
        simp [Prescription.restrict, this] at hv
  safe := fun x f => P.choose x (P.maxBefore x f)
  safety := by
    intro f hf x hx a b hab u v hu hv
    by_cases hax : x = a
    · subst a
      have hv' : f b = some v := by
        have hne : x ≠ b := by intro h; subst b; exact (lt_irrefl _ (P.ordered hab))
        simpa [Prescription.insert_ne _ _ _ _ hne] using hv
      have hu' : P.choose x (P.maxBefore x (f.before x)) = u := by
        simpa using hu
      subst u
      rw [P.label_choose]
      exact P.maxBefore_le_label f hf hab v hv'
    · by_cases hbx : x = b
      · subst b
        have hu' : f a = some u := by
          simpa [Prescription.insert_ne _ _ _ _ hax] using hu
        have hv' : P.choose x (P.maxBefore x (f.before x)) = v := by
          simpa using hv
        subst v
        rw [P.label_choose]
        have hle := P.le_maxBefore (f.before x) hab
        rw [P.labelOrBot_before f hab] at hle
        simpa [labelOrBot, hu'] using hle
      · have hu' : f a = some u := by simpa [Prescription.insert_ne _ _ _ _ hax] using hu
        have hv' : f b = some v := by simpa [Prescription.insert_ne _ _ _ _ hbx] using hv
        exact hf a b hab u v hu' hv'

@[simp] theorem orderedSafety_boring (f : Prescription Child) :
    P.orderedSafety.boring f ↔ P.Boring f := Iff.rfl

/-- Any singleton prescription is monotone. -/
theorem singleton_boring (x : Fin n) (w : Child x) :
    P.Boring ((Prescription.empty : Prescription Child).insert x w) := by
  intro a b hab u v hu hv
  have hxa : x = a := by
    by_contra hne
    rw [Prescription.insert_ne _ _ _ _ hne] at hu
    simp [Prescription.empty] at hu
  have hxb : x = b := by
    by_contra hne
    rw [Prescription.insert_ne _ _ _ _ hne] at hv
    simp [Prescription.empty] at hv
  have he : a = b := hxa.symm.trans hxb
  have hlt : a < b := P.ordered hab
  rw [he] at hlt
  exact False.elim (lt_irrefl _ hlt)

/-- A node strictly between two comparable nodes has no universally safe
successor when at least two distinct labels are available. -/
theorem no_universallySafe_between {i x j : Fin n}
    (hix : P.precedes i x) (hxj : P.precedes x j)
    {lo hi : C} (hlohi : lo < hi) (v : Child x) :
    ¬ P.orderedSafety.UniversallySafe x v := by
  intro hsafe
  have hxi : x ≠ i := ne_of_gt (P.ordered hix)
  have hjx : j ≠ x := ne_of_gt (P.ordered hxj)
  let f : Prescription Child := Prescription.empty.insert i (P.choose i hi)
  have hf : P.orderedSafety.boring f := P.singleton_boring i (P.choose i hi)
  have hfx : f x = none := by
    simpa [f, Prescription.empty] using
      (Prescription.insert_ne (Prescription.empty : Prescription Child) i x (P.choose i hi) hxi.symm)
  have hleft := hsafe f hf hfx
  have hfi : (f.insert x v) i = some (P.choose i hi) := by
    rw [Prescription.insert_ne _ _ _ _ hxi]
    simp [f]
  have hfl : (f.insert x v) x = some v := by simp
  have hl : hi ≤ P.label x v := by
    have hh := hleft i x hix (P.choose i hi) v hfi hfl
    simpa [P.label_choose] using hh
  let g : Prescription Child := Prescription.empty.insert j (P.choose j lo)
  have hg : P.orderedSafety.boring g := P.singleton_boring j (P.choose j lo)
  have hgx : g x = none := by
    simpa [g, Prescription.empty] using
      (Prescription.insert_ne (Prescription.empty : Prescription Child) j x (P.choose j lo) hjx)
  have hright := hsafe g hg hgx
  have hgj : (g.insert x v) j = some (P.choose j lo) := by
    rw [Prescription.insert_ne _ _ _ _ hjx.symm]
    simp [g]
  have hgr : (g.insert x v) x = some v := by simp
  have hr : P.label x v ≤ lo := by
    have hh := hright x j hxj v (P.choose j lo) hgr hgj
    simpa [P.label_choose] using hh
  exact (not_le_of_gt hlohi) (le_trans hl hr)

end MonotoneLabelData
end BoringMilliken
