import BoringMilliken.FiniteStabilizationStep

/-! # Finite stabilization by descent on the outstanding tuple requirements

Each actual protected step transports every tuple bijectively and preserves
previously stable tuples. Processing a remaining unstable tuple therefore
strictly decreases the number of outstanding requirements. A finite chain
of actual protected refinements stabilizes the whole frontier. This does
not yet compose the strong products into a single ambient strong product.
-/
namespace BoringMilliken
namespace StabilizationState

universe u

variable {d : Nat} {κ : Type u} (X : StabilizationState d κ)

/-- The finite type indexing currently unstable tuples. -/
abbrev Unstable (n : Nat) := {x : X.Tuple n // ¬ X.Stable n x}

/-- Count only the outstanding requirements, irrespective of how many
new ones a single aligned vector stage resolves. -/
noncomputable def unstableCount (n : Nat) : Nat := Nat.card (X.Unstable n)

namespace ProtectedStep
variable {X} {n : Nat} (P : X.ProtectedStep n)

/-- An unstable tuple after one step has a unique still-unstable
predecessor. -/
noncomputable def unstableEmbedding : P.target.Unstable n ↪ X.Unstable n where
  toFun y := ⟨(P.transport n (Nat.le_refl n)).symm y.1, by
    intro hs
    have h := P.preserves n (Nat.le_refl n) ((P.transport n (Nat.le_refl n)).symm y.1) hs
    change P.target.Stable n ((P.transport n (Nat.le_refl n)) ((P.transport n (Nat.le_refl n)).symm y.1)) at h
    exact y.2 ((P.transport n (Nat.le_refl n)).apply_symm_apply y.1 ▸ h)⟩
  inj' := by
    intro y z h
    apply Subtype.ext
    apply (P.transport n (Nat.le_refl n)).symm.injective
    exact congrArg Subtype.val h

/-- Resolving at least one unstable tuple strictly decreases the remaining
finite requirement count. No new unstable requirements can appear. -/
theorem unstableCount_lt (x : X.Tuple n) (hx : ¬ X.Stable n x)
    (hnew : P.target.Stable n (P.transport n (Nat.le_refl n) x)) :
    P.target.unstableCount n < X.unstableCount n := by
  classical
  let e := P.unstableEmbedding
  let bad : X.Unstable n := ⟨x, hx⟩
  have hn : bad ∉ Set.range e := by
    rintro ⟨y, hy⟩
    have he : (P.transport n (Nat.le_refl n)).symm y.1 = x := congrArg Subtype.val hy
    have he' : y.1 = P.transport n (Nat.le_refl n) x :=
      ((P.transport n (Nat.le_refl n)).apply_symm_apply y.1).symm.trans
        (congrArg (P.transport n (Nat.le_refl n)) he)
    exact y.2 (he'.symm ▸ hnew)
  let : Fintype (P.target.Unstable n) := Fintype.ofFinite _
  let : Fintype (X.Unstable n) := Fintype.ofFinite _
  simp only [unstableCount, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem e e.injective hn

end ProtectedStep

/-- A finite chain of actual protected refinements at the same frontier.
It retains each intermediate forest, strong product, and exact transport. -/
inductive ProtectedChain (n : Nat) :
    StabilizationState d κ → StabilizationState d κ → Type (max 1 u)
  | nil (A : StabilizationState d κ) : ProtectedChain n A A
  | cons {A D : StabilizationState d κ} (P : A.ProtectedStep n) (C : ProtectedChain n P.target D) :
      ProtectedChain n A D

namespace ProtectedChain
variable {X Y : StabilizationState d κ} {n : Nat}

/-- Number of actual protected steps. -/
noncomputable def length : {A D : StabilizationState d κ} → ProtectedChain n A D → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ C => length C + 1

/-- Compose the finite tuple-list bijections through the entire chain. -/
noncomputable def transport : {A D : StabilizationState d κ} → ProtectedChain n A D →
    (m : Nat) → m ≤ n → A.Tuple m ≃ D.Tuple m
  | _, _, .nil _, _, _ => Equiv.refl _
  | _, _, .cons P C, m, hm => (P.transport m hm).trans (transport C m hm)

/-- Every prior stable requirement survives the entire finite chain. -/
theorem preserves (C : ProtectedChain n X Y) (m : Nat) (hm : m ≤ n)
    (x : X.Tuple m) (hx : X.Stable m x) : Y.Stable m (C.transport m hm x) := by
  induction C with
  | nil => exact hx
  | cons P C ih => exact ih (P.transport m hm x) (P.preserves m hm x hx)

/-- In particular, a previously fully stable level stays fully stable. -/
theorem preserves_level (C : ProtectedChain n X Y) (m : Nat) (hm : m ≤ n)
    (hx : ∀ x : X.Tuple m, X.Stable m x) :
    ∀ y : Y.Tuple m, Y.Stable m y := by
  intro y
  obtain ⟨x, rfl⟩ := (C.transport m hm).surjective y
  exact C.preserves m hm x (hx x)

/-- The selected level numbers composed back into the original forest. -/
noncomputable def ambientLevels : {A D : StabilizationState d κ} → ProtectedChain n A D → Nat → Nat
  | _, _, .nil _, m => m
  | _, _, .cons P C, m => P.refinement.levels (ambientLevels C m)

/-- The composed levels remain strictly increasing. -/
theorem ambientLevels_strictMono (C : ProtectedChain n X Y) : StrictMono C.ambientLevels := by
  induction C with
  | nil => exact strictMono_id
  | cons P C ih => exact P.refinement.strictMono.comp ih

/-- All levels below the protected frontier retain their original numbers. -/
theorem ambientLevels_fixed (C : ProtectedChain n X Y) (m : Nat) (hm : m < n) :
    C.ambientLevels m = m := by
  induction C with
  | nil => rfl
  | cons P C ih =>
      change P.refinement.levels (C.ambientLevels m) = m
      rw [ih]
      exact P.levels_fixed m hm

/-- Compose the actual ambient boring-tuple maps through the finite chain. -/
noncomputable def ambientTuple : {A D : StabilizationState d κ} →
    (C : ProtectedChain n A D) → (m : Nat) → D.Tuple m → A.Tuple (C.ambientLevels m)
  | _, _, .nil _, _, y => y
  | _, _, .cons P C, m, y => P.refinement.ambientTuple (C.ambientLevels m) (ambientTuple C m y)

/-- Every later colour is the original colour of the composed ambient tuple.
This does not assume the eventual fusion. -/
theorem ambientTuple_colour (C : ProtectedChain n X Y) (m : Nat) (y : Y.Tuple m) :
    Y.colour m y = X.colour (C.ambientLevels m) (C.ambientTuple m y) := by
  induction C with
  | nil => rfl
  | cons P C ih =>
      exact (ih y).trans (P.refinement.target_colour (C.ambientLevels m) (C.ambientTuple m y))

end ProtectedChain

variable [Fintype κ]

/-- Every protected frontier becomes fully stable after at most its
original number of unstable tuples many actual strong-product steps. -/
theorem exists_finite_stabilization (n : Nat) (hstrong : VectorStrong d κ) :
    ∃ (Y : StabilizationState d κ) (C : ProtectedChain n X Y),
      (∀ y : Y.Tuple n, Y.Stable n y) ∧ C.length ≤ X.unstableCount n := by
  classical
  let p := fun k : Nat => ∀ Z : StabilizationState d κ, Z.unstableCount n = k →
    ∃ (Y : StabilizationState d κ) (C : ProtectedChain n Z Y),
      (∀ y : Y.Tuple n, Y.Stable n y) ∧ C.length ≤ k
  have hp (k : Nat) : p k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro Z hk
        by_cases hall : ∀ x : Z.Tuple n, Z.Stable n x
        · exact ⟨Z, .nil Z, hall, Nat.zero_le _⟩
        · obtain ⟨x, hx⟩ := not_forall.mp hall
          obtain ⟨P, hP⟩ := Z.exists_protectedStep n x hstrong
          have hlt : P.target.unstableCount n < k := by
            rw [← hk]
            exact P.unstableCount_lt x hx hP
          obtain ⟨Y, C, hY, hlen⟩ := ih _ hlt P.target rfl
          refine ⟨Y, .cons P C, hY, ?_⟩
          change C.length + 1 ≤ k
          omega
  exact hp _ X rfl

/-- If all earlier levels are stable, the finite stage ends with every
tuple through the frontier stable. -/
theorem exists_finite_stabilization_through (n : Nat) (hstrong : VectorStrong d κ)
    (hprev : ∀ m < n, ∀ x : X.Tuple m, X.Stable m x) :
    ∃ (Y : StabilizationState d κ) (C : ProtectedChain n X Y),
      (∀ m ≤ n, ∀ y : Y.Tuple m, Y.Stable m y) ∧ C.length ≤ X.unstableCount n := by
  obtain ⟨Y, C, hY, hlen⟩ := X.exists_finite_stabilization n hstrong
  refine ⟨Y, C, ?_, hlen⟩
  intro m hm
  by_cases h : m < n
  · exact C.preserves_level m hm (hprev m h)
  · have he : m = n := by omega
    subst m
    exact hY

end StabilizationState
end BoringMilliken
