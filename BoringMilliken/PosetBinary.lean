import BoringMilliken.PosetWords
import BoringMilliken.PosetSafety
import BoringMilliken.Forest
import BoringMilliken.SafetyTransport

/-! # The two binary trees for poset coding

The level nodes are a tree index (lower tree before upper tree) together
with a binary string. The order used in the monotone boring predicate is
the componentwise order, not the tree's ancestor order.
-/

namespace BoringMilliken.PosetWords

structure BinaryNode (n : Nat) where
  tree : Fin 2
  bits : Fin n → Bit

namespace BinaryNode

variable {n : Nat}

def StarLE (x y : BinaryNode n) : Prop :=
  x.tree ≤ y.tree ∧ ∀ j, x.bits j ≤ y.bits j

theorem star_refl (x : BinaryNode n) : StarLE x x :=
  ⟨le_refl _, fun _ => le_refl _⟩

theorem star_trans {x y z : BinaryNode n} (hxy : StarLE x y) (hyz : StarLE y z) :
    StarLE x z := ⟨le_trans hxy.1 hyz.1, fun j => le_trans (hxy.2 j) (hyz.2 j)⟩

theorem star_antisymm {x y : BinaryNode n} (hxy : StarLE x y) (hyx : StarLE y x) :
    x = y := by
  cases x with
  | mk xt xb =>
    cases y with
    | mk yt yb =>
      have ht : xt = yt := le_antisymm hxy.1 hyx.1
      have hb : xb = yb := funext (fun j => le_antisymm (hxy.2 j) (hyx.2 j))
      cases ht; cases hb; rfl

def LexLess (x y : BinaryNode n) : Prop :=
  x.tree < y.tree ∨
    (x.tree = y.tree ∧ ∃ j : Fin n, x.bits j < y.bits j ∧
      ∀ i : Fin n, i < j → x.bits i = y.bits i)

theorem star_implies_lex {x y : BinaryNode n} (h : StarLE x y) (hne : x ≠ y) :
    LexLess x y := by
  classical
  rcases lt_or_eq_of_le h.1 with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hex : ∃ k : Nat, ∃ hk : k < n,
        x.bits ⟨k, hk⟩ ≠ y.bits ⟨k, hk⟩ := by
      by_contra hn
      apply hne
      apply star_antisymm h
      refine ⟨heq.ge, ?_⟩
      intro i
      have he : x.bits i = y.bits i := by
        by_contra hne'
        exact hn ⟨i.val, i.isLt, hne'⟩
      exact he.ge
    obtain ⟨hk, hdiff⟩ := Nat.find_spec hex
    let j : Fin n := ⟨Nat.find hex, hk⟩
    refine ⟨j, lt_of_le_of_ne (h.2 j) hdiff, ?_⟩
    intro i hi
    by_contra hne'
    have hmin := Nat.find_min' hex ⟨i.isLt, hne'⟩
    exact (not_le_of_gt hi) hmin

def append (x : BinaryNode n) (b : Bit) : BinaryNode (n+1) :=
  ⟨x.tree, Fin.snoc x.bits b⟩

/-- Appending a bit cannot erase a failed inequality, and preserves a
comparison exactly when the newly assigned bits are monotone. -/
theorem append_star_iff (x y : BinaryNode n) (a b : Bit) :
    StarLE (x.append a) (y.append b) ↔ StarLE x y ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro j
      simpa [append] using h.2 j.castSucc
    · simpa [append] using h.2 (Fin.last n)
  · rintro ⟨h, hab⟩
    refine ⟨h.1, ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [append] using hab
    · simpa [append] using h.2 i

def lowerNode (w : Fin n → Letter) : BinaryNode n :=
  ⟨0, fun j => lower (w j)⟩

def upperNode (w : Fin n → Letter) : BinaryNode n :=
  ⟨1, fun j => upper (w j)⟩

theorem word_valid (w : Fin n → Letter) : StarLE (lowerNode w) (upperNode w) :=
  ⟨by change (0 : Fin 2) ≤ 1; decide, fun j => endpoint_order (w j)⟩

theorem word_upper_iff (w v : Fin n → Letter) :
    (∀ j, w j ≤ v j) ↔
      StarLE (lowerNode w) (lowerNode v) ∧ StarLE (upperNode w) (upperNode v) := by
  constructor
  · intro h
    exact ⟨⟨le_refl _, fun j => ((letter_le_iff _ _).1 (h j)).1⟩,
      ⟨le_refl _, fun j => ((letter_le_iff _ _).1 (h j)).2⟩⟩
  · rintro ⟨hl, hu⟩ j
    exact (letter_le_iff _ _).2 ⟨hl.2 j, hu.2 j⟩

theorem word_cross_iff (w v : Fin n → Letter) :
    StarLE (lowerNode v) (upperNode w) ↔ ∀ j, ¬ (w j = L ∧ v j = R) := by
  constructor
  · intro h j
    exact (cross_le_iff _ _).1 (h.2 j)
  · intro h
    exact ⟨by change (0 : Fin 2) ≤ 1; decide, fun j => (cross_le_iff _ _).2 (h j)⟩

/-- The only permitted binary endpoint pairs decode uniquely to one letter. -/
theorem decode_endpoints (a b : Bit) (h : a ≤ b) :
    ∃! c : Letter, lower c = a ∧ upper c = b := by
  fin_cases a <;> fin_cases b <;> (try contradiction)
  · exact ⟨L, by decide, fun c hc => endpoints_injective c L hc.1 hc.2⟩
  · exact ⟨X, by decide, fun c hc => endpoints_injective c X hc.1 hc.2⟩
  · exact ⟨R, by decide, fun c hc => endpoints_injective c R hc.1 hc.2⟩

theorem decode_word (x y : BinaryNode n) (hx : x.tree = 0) (hy : y.tree = 1) :
    StarLE x y ↔ ∃ w : Fin n → Letter, lowerNode w = x ∧ upperNode w = y := by
  classical
  constructor
  · intro h
    have hex : ∀ j, ∃ c : Letter, lower c = x.bits j ∧ upper c = y.bits j :=
      fun j => (decode_endpoints _ _ (h.2 j)).exists
    let w : Fin n → Letter := fun j => Classical.choose (hex j)
    refine ⟨w, ?_, ?_⟩
    · cases x with
      | mk t b =>
        change t = 0 at hx
        subst t
        have hb : (fun j => lower (w j)) = b :=
          funext (fun j => (Classical.choose_spec (hex j)).1)
        simp only [lowerNode]
        rw [hb]
    · cases y with
      | mk t b =>
        change t = 1 at hy
        subst t
        have hb : (fun j => upper (w j)) = b :=
          funext (fun j => (Classical.choose_spec (hex j)).2)
        simp only [upperNode]
        rw [hb]
  · rintro ⟨w, rfl, rfl⟩
    exact word_valid w

/-- Repeat an earlier bit, the basic operation in the envelope argument. -/
theorem repeat_monotone (j : Fin n) {x y : BinaryNode n} (h : StarLE x y) :
    x.bits j ≤ y.bits j := h.2 j

def appendLetterBit (c : Letter) (x : BinaryNode n) : Bit :=
  if x.tree = 0 then lower c else upper c

theorem appendLetter_monotone (c : Letter) {x y : BinaryNode n} (h : StarLE x y) :
    appendLetterBit c x ≤ appendLetterBit c y := by
  unfold appendLetterBit
  by_cases hx : x.tree = 0 <;> by_cases hy : y.tree = 0
  · simp [hx, hy]
  · simpa [hx, hy] using endpoint_order c
  · have hf := h.1
    rw [hy] at hf
    exact False.elim (hx (le_antisymm hf (Fin.zero_le _)))
  · simp [hx, hy]

/-- Every lexicographic enumeration of a binary forest level supports the
ordered-safe monotone bit system. -/
noncomputable def orderedSystem {m : Nat} (e : Fin m ≃ BinaryNode n)
    (lex : ∀ x y, LexLess (e x) (e y) → x < y) :
    OrderedSafety (fun _ : Fin m => Bit) :=
  MonotoneBits.system (fun x y => StarLE (e x) (e y))
    (fun h₁ h₂ => star_trans h₁ h₂)
    (fun h hne => lex _ _ (star_implies_lex h (fun he => hne (e.injective he))))

end BinaryNode

open BinaryNode

/-- The explicit model data needed to connect binary words to the ambient
forest library. No existence of this model data is asserted here. -/
structure BinaryForestModel {T : Forest 2} (E : OrderedForest T) where
  node : ∀ n, Fin (E.width n) ≃ BinaryNode n
  childBit : ∀ n x, E.Child n x ≃ Bit
  lex : ∀ n x y, LexLess (node n x) (node n y) → x < y
  append_eq : ∀ n x b,
    node (n+1) ((E.enum (n+1)).symm (T.nextNode (E.enum n x) b)) =
      (node n x).append (childBit n x b)

namespace BinaryForestModel
variable {T : Forest 2} {E : OrderedForest T} (M : BinaryForestModel E)

/-- Instantiate the actual forest's boring system by transporting the
binary labels through the existing child equivalences. -/
noncomputable def boringSystem : E.BoringSystem := fun n =>
  (orderedSystem (M.node n) (M.lex n)).transport (fun x => (M.childBit n x).symm)

theorem boringSystem_iff {n : Nat} (f : E.BasicMap n) :
    (M.boringSystem n).boring f ↔
      ∀ x y a b, StarLE (M.node n x) (M.node n y) →
        f x = some a → f y = some b → M.childBit n x a ≤ M.childBit n y b := by
  change MonotoneBits.Boring (fun x y => StarLE (M.node n x) (M.node n y))
    (Prescription.mapChildren (fun x c => M.childBit n x c) f) ↔ _
  constructor
  · intro hf x y a b h ha hb
    exact hf x y _ _ h (by simp [Prescription.mapChildren, ha])
      (by simp [Prescription.mapChildren, hb])
  · intro hf x y a b h ha hb
    cases hx : f x with
    | none => simp [Prescription.mapChildren, hx] at ha
    | some a' =>
      cases hy : f y with
      | none => simp [Prescription.mapChildren, hy] at hb
      | some b' =>
        simp only [Prescription.mapChildren, hx, hy, Option.map_some, Option.some.injEq] at ha hb
        rw [← ha, ← hb]
        exact hf x y a' b' h hx hy

theorem preserves_reflects {n : Nat} (f : E.BasicMap n)
    (hf : (M.boringSystem n).boring f) {x y} {a : E.Child n x} {b : E.Child n y}
    (ha : f x = some a) (hb : f y = some b) :
    StarLE
      (M.node (n+1) ((E.enum (n+1)).symm (T.nextNode (E.enum n x) a)))
      (M.node (n+1) ((E.enum (n+1)).symm (T.nextNode (E.enum n y) b)))
      ↔ StarLE (M.node n x) (M.node n y) := by
  rw [M.append_eq, M.append_eq, append_star_iff]
  exact ⟨And.left, fun h => ⟨h, (M.boringSystem_iff f).1 hf x y a b h ha hb⟩⟩

end BinaryForestModel

end BoringMilliken.PosetWords
