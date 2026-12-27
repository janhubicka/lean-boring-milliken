import Lean

/-! # Ordered safety on a finite level

A partial assignment is a dependent optional child at each node, indexed by
its position in the lexicographic enumeration.  No uniform branching or
independence is imposed.  Completion proceeds from right to left, so the
safe choice at a missing node sees exactly the original earlier assignments.
-/

namespace BoringMilliken

abbrev Prescription {n : Nat} (Child : Fin n → Type u) :=
  (x : Fin n) → Option (Child x)

namespace Prescription

variable {n : Nat} {Child : Fin n → Type u}

def empty : Prescription Child := fun _ => none

def restrict (f : Prescription Child) (keep : Fin n → Bool) : Prescription Child :=
  fun x => if keep x then f x else none

def before (f : Prescription Child) (x : Fin n) : Prescription Child :=
  f.restrict (fun y => decide (y < x))

def insert (f : Prescription Child) (x : Fin n) (v : Child x) : Prescription Child :=
  fun y => if h : x = y then some (h ▸ v) else f y

@[simp] theorem insert_self (f : Prescription Child) (x : Fin n) (v : Child x) :
    f.insert x v x = some v := by simp [insert]

theorem insert_ne (f : Prescription Child) (x y : Fin n) (v : Child x)
    (h : x ≠ y) : f.insert x v y = f y := by simp [insert, h]

def Extends (g f : Prescription Child) : Prop :=
  ∀ x v, f x = some v → g x = some v

def Full (f : Prescription Child) : Prop := ∀ x, ∃ v, f x = some v

theorem extends_refl (f : Prescription Child) : f.Extends f := by
  intro x v h; exact h

theorem extends_trans {f g h : Prescription Child} (hg : g.Extends f)
    (hh : h.Extends g) : h.Extends f := by
  intro x v hv; exact hh x v (hg x v hv)

theorem insert_extends (f : Prescription Child) (x : Fin n) (v : Child x)
    (hx : f x = none) : (f.insert x v).Extends f := by
  intro y w hw
  by_cases h : x = y
  · subst y; simp [hx] at hw
  · rw [insert_ne f x y v h]; exact hw

theorem before_eq_of_lower_eq {f g : Prescription Child} {x : Fin n}
    (h : ∀ y, y < x → f y = g y) : f.before x = g.before x := by
  funext y
  by_cases hy : y < x
  · simp [before, restrict, hy, h y hy]
  · simp [before, restrict, hy]

end Prescription

/-- The two clauses of ordered safety (the safe choice may depend on the
whole prescription strictly before the chosen node).  `safe` is deliberately
only required to satisfy its law on admissible prescriptions. -/
structure OrderedSafety {n : Nat} (Child : Fin n → Type u) where
  boring : Prescription Child → Prop
  nonempty : ∃ f, boring f
  hereditary : ∀ f, boring f → ∀ keep, boring (f.restrict keep)
  safe : (x : Fin n) → Prescription Child → Child x
  safety : ∀ f, boring f → ∀ x, f x = none →
    boring (f.insert x (safe x (f.before x)))

namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

theorem boring_empty : B.boring Prescription.empty := by
  obtain ⟨f, hf⟩ := B.nonempty
  have h := B.hereditary f hf (fun _ => false)
  have he : f.restrict (fun _ => false) = Prescription.empty := by
    funext x; rfl
  rwa [he] at h

/-- Fill a single missing coordinate. -/
def fill (f : Prescription Child) (x : Fin n) : Prescription Child :=
  match f x with
  | none => f.insert x (B.safe x (f.before x))
  | some _ => f

theorem fill_boring (f : Prescription Child) (hf : B.boring f) (x : Fin n) :
    B.boring (B.fill f x) := by
  unfold fill
  split
  · exact B.safety f hf x ‹f x = none›
  · exact hf

theorem fill_extends (f : Prescription Child) (x : Fin n) :
    (B.fill f x).Extends f := by
  unfold fill
  split
  · exact f.insert_extends x _ ‹f x = none›
  · exact f.extends_refl

theorem fill_ne (f : Prescription Child) (x y : Fin n) (h : x ≠ y) :
    B.fill f x y = f y := by
  cases hx : f x with
  | none => simpa [fill, hx] using f.insert_ne x y (B.safe x (f.before x)) h
  | some v => simp [fill, hx]

theorem fill_some (f : Prescription Child) (x : Fin n) :
    ∃ v, B.fill f x x = some v := by
  cases hx : f x with
  | none => exact ⟨B.safe x (f.before x), by simp [fill, hx]⟩
  | some v => exact ⟨v, by simp [fill, hx]⟩

/-- Fill coordinates strictly below `k`, in decreasing order. -/
def completeBelow (B : OrderedSafety Child) : Nat → Prescription Child → Prescription Child
  | 0, f => f
  | k + 1, f => if hk : k < n then
      completeBelow B k (B.fill f ⟨k, hk⟩)
    else completeBelow B k f

theorem completeBelow_boring (k : Nat) (f : Prescription Child) (hf : B.boring f) :
    B.boring (B.completeBelow k f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    simp only [completeBelow]
    split
    · exact ih _ (B.fill_boring f hf _)
    · exact ih _ hf

theorem completeBelow_extends (k : Nat) (f : Prescription Child) :
    (B.completeBelow k f).Extends f := by
  induction k generalizing f with
  | zero => exact f.extends_refl
  | succ k ih =>
    simp only [completeBelow]
    split
    · exact Prescription.extends_trans (B.fill_extends f _) (ih _)
    · exact ih _

theorem completeBelow_eq_above (k : Nat) (f : Prescription Child) (x : Fin n)
    (hx : k ≤ x.val) : B.completeBelow k f x = f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [completeBelow]
    split
    · rw [ih _ (by omega)]
      apply B.fill_ne
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · exact ih _ (by omega)

theorem completeBelow_full_below (k : Nat) (f : Prescription Child) (x : Fin n)
    (hx : x.val < k) : ∃ v, B.completeBelow k f x = some v := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    simp only [completeBelow]
    split
    next hk =>
      by_cases h : x.val < k
      · exact ih _ h
      · have heq : x = ⟨k, hk⟩ := Fin.ext (by change x.val = k; omega)
        subst x
        obtain ⟨v, hv⟩ := B.fill_some f ⟨k, hk⟩
        exact ⟨v, B.completeBelow_extends k _ _ _ hv⟩
    next hk => exact ih _ (by have := x.isLt; omega)

/-- Right-to-left completion of a partial prescription on the whole level. -/
def complete (f : Prescription Child) : Prescription Child := B.completeBelow n f

theorem complete_boring (f : Prescription Child) (hf : B.boring f) :
    B.boring (B.complete f) := B.completeBelow_boring n f hf

theorem complete_extends (f : Prescription Child) : (B.complete f).Extends f :=
  B.completeBelow_extends n f

theorem complete_full (f : Prescription Child) : (B.complete f).Full :=
  fun x => B.completeBelow_full_below n f x x.isLt

/-- At every originally missing coordinate the chosen child depends only
on the original strictly earlier assignments, not on earlier completions. -/
theorem completeBelow_missing (k : Nat) (f : Prescription Child) (x : Fin n)
    (hx : x.val < k) (hm : f x = none) :
    B.completeBelow k f x = some (B.safe x (f.before x)) := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    simp only [completeBelow]
    split
    next hk =>
      by_cases h : x.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ x := by
          intro heq; have he := congrArg Fin.val heq; simp at he; omega
        have he : B.fill f ⟨k, hk⟩ x = none := (B.fill_ne f _ x hne).trans hm
        rw [ih _ h he]
        congr 2
        apply Prescription.before_eq_of_lower_eq
        intro y hy
        apply B.fill_ne
        intro heq
        have hv := congrArg Fin.val heq
        change k = y.val at hv
        have : y.val < x.val := hy
        omega
      · have heq : x = ⟨k, hk⟩ := Fin.ext (by change x.val = k; omega)
        subst x
        rw [B.completeBelow_eq_above k _ _ (by simp)]
        simp [fill, hm]
    next hk => exact ih _ (by have := x.isLt; omega) hm

theorem complete_missing (f : Prescription Child) (x : Fin n) (hm : f x = none) :
    B.complete f x = some (B.safe x (f.before x)) :=
  B.completeBelow_missing n f x x.isLt hm

/-- In particular, completion goes left before the entire old domain. -/
theorem complete_left (f : Prescription Child) (x : Fin n)
    (h : ∀ y, y ≤ x → f y = none) :
    B.complete f x = some (B.safe x Prescription.empty) := by
  rw [B.complete_missing f x (h x (by omega))]
  congr 2
  funext y
  by_cases hy : y < x
  · have hle : y ≤ x := by omega
    simp [Prescription.before, Prescription.restrict, Prescription.empty, hy, h y hle]
  · simp [Prescription.before, Prescription.restrict, Prescription.empty, hy]

end OrderedSafety
end BoringMilliken
