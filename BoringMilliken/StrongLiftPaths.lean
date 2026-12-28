import BoringMilliken.StrongLiftOne
import BoringMilliken.RootPrefix

/-! # Lifting finite path families through boring strong-tree boundaries -/
namespace BoringMilliken
namespace LevelEvolution

private def transportPred {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (C : Fin (E₂.width 0) → Prop) : Fin (E₁.width 0) → Prop := he.symm ▸ C

private theorem transportPred_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (C : Fin (E₂.width 0) → Prop) : HEq (transportPred he C) C := by
  cases he
  rfl

private theorem transportPred_mem {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (C : Fin (E₂.width 0) → Prop) (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0))
    (hab : HEq a b) (hb : C b) : transportPred he C a := by
  cases he
  cases hab
  exact hb


private theorem path_node_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {m n : Nat} (he : m = n) : HEq (P.node a m) (P.node a n) := by
  cases he
  rfl

end LevelEvolution

namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- The ambient distance between two selected levels, starting at index `s`. -/
def strongOffset (s k : Nat) : Nat := levels (s + k) - levels s

theorem strongOffset_level (hlevels : StrictMono levels) (s k : Nat) : levels s + strongOffset levels s k = levels (s + k) := by
  exact Nat.add_sub_of_le (hlevels.monotone (by omega))

theorem strongOffset_succ (hlevels : StrictMono levels) (s k : Nat) :
    strongOffset levels s (k + 1) = strongOffset levels s k + (strongGap levels (s + k) + 1) := by
  have h₁ : levels s ≤ levels (s + k) := hlevels.monotone (by omega)
  have h₂ : levels (s + k) < levels (s + k + 1) := hlevels (Nat.lt_succ_self _)
  have he : s + (k + 1) = (s + k) + 1 := by omega
  simp only [strongOffset, strongGap, he]
  omega

/-- A finite boring family of selected paths lifts to ambient boring paths,
with the same active sources and the same selected endpoints. -/
theorem strongEvolution_lift_paths (s : Nat)
    (hbound : ∀ n, let h := strongGap levels n
      let hh := strongGap_eq levels hlevels n
      (O.strongBoundaryMap B S levels hs n h hh).Boring B)
    (Q : ((O.strongEvolution B S levels hs hlevels).tail s).PathFamily)
    (C : Fin (((O.strongEvolution B S levels hs hlevels).tail s).width 0) → Prop) :
    ∀ t, Q.Boring C t →
      let F := (O.toLevelEvolution B).tail (levels s)
      let e := O.selectedSublevel S levels s
      let A : Fin (F.width 0) → Prop := fun a => ∃ i, C i ∧ e.index i = a
      ∃ P : F.PathFamily, P.Boring A (strongOffset levels s t) ∧
        ∀ i, C i → HEq (P.node (e.index i) (strongOffset levels s t))
          ((O.selectedSublevel S levels (s + t)).index (Q.node i t)) := by
  intro t
  induction t with
  | zero =>
      intro hQ
      let E := O.strongEvolution B S levels hs hlevels
      let F := (O.toLevelEvolution B).tail (levels s)
      let e := O.selectedSublevel S levels s
      let A : Fin (F.width 0) → Prop := fun a => ∃ i, C i ∧ e.index i = a
      let P := F.defaultPathFamily
      have hoff : strongOffset levels s 0 = 0 := by simp [strongOffset]
      refine ⟨P, ?_, ?_⟩
      · simpa [hoff] using F.defaultPathFamily_boring A 0
      · intro i hi
        rw [hoff]
        exact heq_of_eq ((P.start (e.index i)).trans (congrArg e.index (Q.start i)).symm)
  | succ t ih =>
      intro hQ
      let E := O.strongEvolution B S levels hs hlevels
      let F := (O.toLevelEvolution B).tail (levels s)
      let e := O.selectedSublevel S levels s
      let A : Fin (F.width 0) → Prop := fun a => ∃ i, C i ∧ e.index i = a
      have hQprev : Q.Boring C t := by
        intro k hk
        exact hQ k (by omega)
      obtain ⟨P, hP, hp⟩ := ih hQprev
      let off := strongOffset levels s t
      let n := s + t
      let gap := strongGap levels n
      let en := O.selectedSublevel S levels n
      let enext := O.selectedSublevel S levels (n + 1)
      let f := Q.induced C t
      have hf : (E.safety n).boring f := hQ t (by omega)
      obtain ⟨R₀, hR₀, hr⟩ := O.strongEvolution_lift_one B S levels hs hlevels n (hbound n) f hf
      let eorig := O.toLevelEvolution B
      have he : F.tail off = eorig.tail (levels n) :=
        (eorig.tail_tail (levels s) off).trans (congrArg eorig.tail (strongOffset_level levels hlevels s t))
      let C₀ : Fin ((eorig.tail (levels n)).width 0) → Prop := fun a =>
        (Prescription.liftSublevel (Child := O.Child (levels n)) en f) a ≠ none
      let C' : Fin ((F.tail off).width 0) → Prop := transportPred he C₀
      let R : (F.tail off).PathFamily := he.symm ▸ R₀
      have hR : R.Boring C' (gap + 1) :=
        transport_path_boring he R₀ C' C₀ (transportPred_heq he C₀) (gap + 1) hR₀
      have hdom (i : Fin ((E.tail s).width 0)) (hi : C i) : C' (P.node (e.index i) off) := by
        have hselected : f (Q.node i t) = some (Q.child i t) := Q.induced_selected C i hi t
        have hselected' : C₀ (en.index (Q.node i t)) := by
          intro hn
          have he := Prescription.liftSublevel_selected (Child := O.Child (levels n)) en f (Q.node i t)
          rw [hselected] at he
          rw [he] at hn
          cases hn
        exact transportPred_mem he C₀ _ _ (hp i hi) hselected'
      have hcomp : F.compDomain P off A C' = A := by
        funext a
        apply propext
        constructor
        · intro ha; exact ha.1
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi, rfl⟩, hdom i hi⟩
      obtain ⟨P', hP', hend⟩ := F.compose_paths P off R A C' (gap + 1) hP hR
      have hoff := strongOffset_succ levels hlevels s t
      refine ⟨P', ?_, ?_⟩
      · change P'.Boring A (strongOffset levels s (t + 1))
        rw [hoff, ← hcomp]
        exact hP'
      · intro i hi
        have h₁ := hend (e.index i) ⟨⟨i, hi, rfl⟩, hdom i hi⟩
        have h₂ := transport_path_node he R₀ (P.node (e.index i) off)
          (en.index (Q.node i t)) (hp i hi) (gap + 1)
        have hselected : f (Q.node i t) = some (Q.child i t) := Q.induced_selected C i hi t
        have h₃ := hr (Q.node i t) (Q.child i t) hselected
        have h₄ := congrArg enext.index (Q.step i t)
        have hfinal := (heq_of_eq h₁).trans (h₂.trans (h₃.trans (heq_of_eq h₄.symm)))
        have htime : HEq (P'.node (e.index i) (strongOffset levels s (t + 1)))
            (P'.node (e.index i) (off + (gap + 1))) := path_node_heq P' (e.index i) hoff
        exact htime.trans hfinal

end OrderedForest
end BoringMilliken
