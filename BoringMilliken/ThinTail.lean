import BoringMilliken.GenericThinPaths
import BoringMilliken.ParentDecoderUniqueness

/-! # Tails of retained-level systems -/

namespace BoringMilliken

/-- Accumulating the gaps after `m` gives the same retained levels as
starting again from the `m`th retained level. -/
theorem retainedLevel_shift (s : Nat) (jump : Nat → Nat) (m n : Nat) :
    retainedLevel s jump (m + n) =
      retainedLevel (retainedLevel s jump m) (fun k => jump (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change retainedLevel s jump (m + n) + jump (m + n) =
        retainedLevel (retainedLevel s jump m) (fun k => jump (m + k)) n + jump (m + n)
      rw [ih]

theorem retainedLevel_add (s : Nat) (jump : Nat → Nat) (n : Nat) :
    retainedLevel s jump n = s + retainedLevel 0 jump n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change retainedLevel s jump n + jump n = s + (retainedLevel 0 jump n + jump n)
      rw [ih, Nat.add_assoc]

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

private theorem parent_heq_of_evolution_eq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D₁ : E₁.ParentEdges) (D₂ : E₂.ParentEdges)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E₁.width k), E₁.child k x =>
      E₁.target k p.1 p.2)) : HEq D₁ D₂ := by
  cases he
  exact heq_of_eq (LevelEvolution.ParentEdges.eq_of_edges_injective D₁ D₂ hE)

private theorem gapChild_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D₁ : E₁.ParentEdges) (D₂ : E₂.ParentEdges) (hd : HEq D₁ D₂) (h : Nat) :
    HEq (fun x => D₁.GapChild h x) (fun x => D₂.GapChild h x) := by
  cases he
  cases hd
  rfl

private theorem gapTarget_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D₁ : E₁.ParentEdges) (D₂ : E₂.ParentEdges) (hd : HEq D₁ D₂) (h : Nat) :
    HEq (fun (x : Fin (E₁.width 0)) (v : D₁.GapChild h x) => v.1)
      (fun (x : Fin (E₂.width 0)) (v : D₂.GapChild h x) => v.1) := by
  cases he
  cases hd
  rfl

private theorem gapSafety_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (D₁ : E₁.ParentEdges) (D₂ : E₂.ParentEdges) (hd : HEq D₁ D₂) (h : Nat)
    (h₁ : ∀ k, Function.Injective (fun p : Σ x : Fin (E₁.width k), E₁.child k x =>
      E₁.target k p.1 p.2))
    (h₂ : ∀ k, Function.Injective (fun p : Σ x : Fin (E₂.width k), E₂.child k x =>
      E₂.target k p.1 p.2)) :
    HEq (D₁.gapOrderedSafety h h₁) (D₂.gapOrderedSafety h h₂) := by
  cases he
  cases hd
  rfl

/-- A tail of a retained-level evolution is itself the retained-level
evolution starting at the corresponding original level. -/
theorem thinEvolution_tail (s : Nat) (jump : Nat → Nat) (m : Nat) :
    (O.thinEvolution B s jump).tail m =
      O.thinEvolution B (retainedLevel s jump m) (fun k => jump (m + k)) := by
  simp only [LevelEvolution.tail, thinEvolution]
  apply (LevelEvolution.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    exact congrArg O.width (retainedLevel_shift s jump m k)
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    have he := retainedLevel_shift s jump m k
    exact dependent_heq (fun z : Nat => fun x : Fin (O.width z) =>
      (O.shiftedEdges B z).GapChild (jump (m + k)) x) he
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    have he := retainedLevel_shift s jump m k
    exact dependent_heq (fun z : Nat => fun (x : Fin (O.width z))
      (a : (O.shiftedEdges B z).GapChild (jump (m + k)) x) => a.1) he
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    have he := retainedLevel_shift s jump m k
    exact dependent_heq (fun z : Nat =>
      (O.shiftedEdges B z).gapOrderedSafety (jump (m + k))
        (O.shifted_edges_injective B z)) he

/-- Thinning from an arbitrary original level is generic gap thinning of the
tail evolution rooted at that level. -/
theorem thinEvolution_eq_gapEvolution_tail (s : Nat) (jump : Nat → Nat) :
    O.thinEvolution B s jump = ((O.toLevelEvolution B).tail s).gapEvolution
      (O.shiftedEdges B s) (O.shifted_edges_injective B s) jump := by
  let E := O.toLevelEvolution B
  have hevol (k : Nat) : E.tail (retainedLevel s jump k) =
      (E.tail s).tail (retainedLevel 0 jump k) := by
    rw [retainedLevel_add s jump k]
    exact (E.tail_tail s (retainedLevel 0 jump k)).symm
  have hdec (k : Nat) :
      HEq (O.shiftedEdges B (retainedLevel s jump k))
        ((O.shiftedEdges B s).tail (retainedLevel 0 jump k)) := by
    let m := retainedLevel s jump k
    let n := retainedLevel 0 jump k
    have he : E.tail m = (E.tail s).tail n := hevol k
    exact parent_heq_of_evolution_eq he (O.shiftedEdges B m)
      ((O.shiftedEdges B s).tail n) (O.shifted_edges_injective B m)
  simp only [thinEvolution, LevelEvolution.gapEvolution]
  apply (LevelEvolution.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    exact congrArg O.width (retainedLevel_add s jump k)
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    let m := retainedLevel s jump k
    let n := retainedLevel 0 jump k
    have he : E.tail m = (E.tail s).tail n := hevol k
    exact gapChild_heq he (O.shiftedEdges B m) ((O.shiftedEdges B s).tail n) (hdec k) (jump k)
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    let m := retainedLevel s jump k
    let n := retainedLevel 0 jump k
    have he : E.tail m = (E.tail s).tail n := hevol k
    exact gapTarget_heq he (O.shiftedEdges B m) ((O.shiftedEdges B s).tail n) (hdec k) (jump k)
  · apply Function.hfunext rfl
    intro k k' hk
    cases hk
    let m := retainedLevel s jump k
    let n := retainedLevel 0 jump k
    have he : E.tail m = (E.tail s).tail n := hevol k
    exact gapSafety_heq he (O.shiftedEdges B m) ((O.shiftedEdges B s).tail n) (hdec k)
      (jump k) (O.shifted_edges_injective B m)
      (fun j => O.shifted_edges_injective B s (n + j))

end OrderedForest
end BoringMilliken
