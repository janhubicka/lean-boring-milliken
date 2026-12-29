import Milliken.AmbientTree
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn

/-! # Regular word trees as Mathlib rooted trees

A reusable construction for every finite nonempty alphabet. The order is
prefix, the meet is the longest common prefix, the predecessor removes
the last letter, and the rank is word length. Thus we can apply the
actual ambient-forest API without assuming a binary-tree model.
-/

namespace BoringMilliken

structure WordNode (α : Type*) where
  word : List α
  deriving DecidableEq

namespace WordNode

variable {α : Type*}

instance : PartialOrder (WordNode α) where
  le x y := x.word <+: y.word
  le_refl x := List.prefix_refl _
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm x y h₁ h₂ := by
    cases x; cases y
    congr
    exact List.IsPrefix.eq_of_length h₁ (Nat.le_antisymm (List.IsPrefix.length_le h₁) (List.IsPrefix.length_le h₂))

theorem le_iff_prefix (x y : WordNode α) : x ≤ y ↔ x.word <+: y.word := Iff.rfl

theorem length_mono {x y : WordNode α} (h : x ≤ y) : x.word.length ≤ y.word.length :=
  (le_iff_prefix _ _).1 h |>.length_le

theorem eq_of_le_length {x y : WordNode α} (h : x ≤ y) (hl : x.word.length = y.word.length) :
    x = y := by
  cases x with
  | mk x =>
    cases y with
    | mk y =>
      have hp : x <+: y := h
      change x.length = y.length at hl
      congr
      rw [List.prefix_iff_eq_take.mp hp, hl, List.take_length]

theorem length_lt {x y : WordNode α} (h : x < y) : x.word.length < y.word.length :=
  lt_of_le_of_ne (length_mono h.le) (fun he => h.ne (eq_of_le_length h.le he))

def take (x : WordNode α) (n : Nat) : WordNode α := ⟨x.word.take n⟩

theorem take_le (x : WordNode α) (n : Nat) : x.take n ≤ x := List.take_prefix _ _

theorem le_take {x y : WordNode α} (h : x ≤ y) {n : Nat} (hn : x.word.length ≤ n) :
    x ≤ y.take n := by
  change x.word <+: y.word.take n
  exact List.prefix_take_iff.mpr ⟨(le_iff_prefix _ _).mp h, hn⟩

instance : OrderBot (WordNode α) where
  bot := ⟨[]⟩
  bot_le _ := List.nil_prefix

/-- The longest common prefix of two words. -/
def commonPrefix [DecidableEq α] : List α → List α → List α
  | a :: u, b :: v => if a = b then a :: commonPrefix u v else []
  | _, _ => []

theorem commonPrefix_left [DecidableEq α] (u v : List α) :
    commonPrefix u v <+: u := by
  induction u generalizing v with
  | nil => simp [commonPrefix]
  | cons a u ih =>
    cases v with
    | nil => simp [commonPrefix]
    | cons b v =>
      by_cases h : a = b
      · simp [commonPrefix, h, ih]
      · simp [commonPrefix, h]

theorem commonPrefix_right [DecidableEq α] (u v : List α) :
    commonPrefix u v <+: v := by
  induction u generalizing v with
  | nil => simp [commonPrefix]
  | cons a u ih =>
    cases v with
    | nil => simp [commonPrefix]
    | cons b v =>
      by_cases h : a = b
      · subst b; simp [commonPrefix, ih]
      · simp [commonPrefix, h]

theorem commonPrefix_greatest [DecidableEq α] (w u v : List α)
    (hu : w <+: u) (hv : w <+: v) : w <+: commonPrefix u v := by
  induction w generalizing u v with
  | nil => exact List.nil_prefix
  | cons a w ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      cases v with
      | nil => simp at hv
      | cons c v =>
        obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
        obtain ⟨rfl, hv'⟩ := List.cons_prefix_cons.mp hv
        simp [commonPrefix, ih u v hu' hv']

instance [DecidableEq α] : SemilatticeInf (WordNode α) where
  inf x y := ⟨commonPrefix x.word y.word⟩
  inf_le_left _ _ := commonPrefix_left _ _
  inf_le_right _ _ := commonPrefix_right _ _
  le_inf _ _ _ h₁ h₂ := commonPrefix_greatest _ _ _ h₁ h₂

instance : PredOrder (WordNode α) where
  pred x := x.take (x.word.length - 1)
  pred_le x := take_le _ _
  min_of_le_pred {x} h := by
    have hl := length_mono h
    change x.word.length ≤ (x.word.take (x.word.length - 1)).length at hl
    rw [List.length_take] at hl
    have hz : x.word.length = 0 := by omega
    have hx : x = ⊥ := by
      cases x with
      | mk w =>
        change w.length = 0 at hz
        have hw := List.length_eq_zero_iff.mp hz
        subst w
        rfl
    subst x
    exact isMin_bot
  le_pred_of_lt {x y} h := le_take h.le (by have := length_lt h; omega)

@[simp] theorem pred_length (x : WordNode α) :
    (Order.pred x).word.length = x.word.length - 1 := by
  change (x.word.take (x.word.length - 1)).length = _
  rw [List.length_take]
  omega

theorem iterate_pred_length (n : Nat) (x : WordNode α) :
    (Order.pred^[n] x).word.length = x.word.length - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pred_length, ih]
    omega

theorem iterate_pred_le (n : Nat) (x : WordNode α) : Order.pred^[n] x ≤ x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Order.pred_le _).trans ih

instance : IsPredArchimedean (WordNode α) where
  exists_pred_iterate_of_le {x y} h := by
    let n := y.word.length - x.word.length
    have hl : (Order.pred^[n] y).word.length = x.word.length := by
      rw [iterate_pred_length]
      have := length_mono h
      omega
    have hpre : x ≤ Order.pred^[n] y := by
      have hy := iterate_pred_le n y
      have he : Order.pred^[n] y = y.take x.word.length := by
        apply eq_of_le_length (le_take hy (by omega))
        change _ = (y.word.take x.word.length).length
        rw [List.length_take]
        have := length_mono h
        omega
      rw [he]
      exact le_take h le_rfl
    exact ⟨n, (eq_of_le_length hpre hl.symm).symm⟩

/-- Every cover is exactly one appended letter. -/
theorem covBy_iff_length (x y : WordNode α) :
    x ⋖ y ↔ x ≤ y ∧ y.word.length = x.word.length + 1 := by
  constructor
  · intro h
    have hxy := length_lt h.lt
    have hp : Order.pred y = x := Order.pred_eq_of_covBy h
    have hl := pred_length y
    rw [hp] at hl
    exact ⟨h.le, by omega⟩
  · rintro ⟨h, hl⟩
    refine ⟨lt_of_le_of_ne h ?_, ?_⟩
    · intro he
      rw [he] at hl
      omega
    · intro z hxz hzy
      have h₁ := length_lt hxz
      have h₂ := length_lt hzy
      omega

def append (x : WordNode α) (a : α) : WordNode α := ⟨x.word ++ [a]⟩

theorem covBy_append (x : WordNode α) (a : α) : x ⋖ x.append a := by
  apply (covBy_iff_length _ _).2
  exact ⟨x.word.prefix_append _, by simp [append]⟩

theorem child_exists_letter (x y : WordNode α) (h : x ⋖ y) :
    ∃ a : α, y = x.append a := by
  obtain ⟨hle, hlen⟩ := (covBy_iff_length x y).1 h
  obtain ⟨s, hs⟩ := (le_iff_prefix _ _).1 hle
  have hsl : s.length = 1 := by
    rw [← hs, List.length_append] at hlen
    omega
  cases s with
  | nil => simp at hsl
  | cons a s =>
    have hnil : s = [] := by simpa using hsl
    subst s
    exact ⟨a, by cases x; cases y; congr; exact hs.symm⟩

theorem append_injective (x : WordNode α) : Function.Injective x.append := by
  intro a b h
  have h' := congrArg WordNode.word h
  simpa [append] using h'

noncomputable def childEquiv (x : WordNode α) :
    α ≃ {y : WordNode α // x ⋖ y} :=
  Equiv.ofBijective (fun a => ⟨x.append a, covBy_append x a⟩)
    ⟨fun a b h => append_injective x (congrArg Subtype.val h),
      fun y => by
        obtain ⟨a, ha⟩ := child_exists_letter x y.1 y.2
        exact ⟨a, Subtype.ext ha.symm⟩⟩

/-- The actual Mathlib rooted tree of finite words. -/
def rootedTree (α : Type) [DecidableEq α] : RootedTree where
  α := WordNode α

/-- The regular word tree is a pruned finitely branching ambient tree. -/
def ambientTree (α : Type) [DecidableEq α] [Finite α] [Nonempty α] :
    Milliken.AmbientTree where
  toRootedTree := rootedTree α
  finite_children := by
    intro x
    refine (Set.finite_range x.append).subset ?_
    intro y hy
    obtain ⟨a, rfl⟩ := child_exists_letter x y hy
    exact ⟨a, rfl⟩
  has_child := by
    intro x
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨x.append a, covBy_append x a⟩

theorem ambient_level {α : Type} [DecidableEq α] [Finite α] [Nonempty α] (x : WordNode α) :
    (ambientTree α).level x = x.word.length := by
  let U := ambientTree α
  have h₁ : U.level x ≤ x.word.length := by
    apply U.level_minimal x
    have hl := iterate_pred_length x.word.length x
    have h := List.length_eq_zero_iff.mp (by omega : (Order.pred^[x.word.length] x).word.length = 0)
    cases he : (Order.pred^[x.word.length] x) with
    | mk w =>
      rw [he] at h
      change w = [] at h
      subst w
      exact he
  have h₂ : x.word.length ≤ U.level x := by
    have hp := U.pred_iterate_level x
    change (Order.pred^[U.level x] x : WordNode α) = ⟨[]⟩ at hp
    have hl := iterate_pred_length (U.level x) x
    change (Order.pred^[U.level x] x).word.length = _ at hl
    rw [hp] at hl
    change 0 = _ at hl
    omega
  exact le_antisymm h₁ h₂

end WordNode
end BoringMilliken
