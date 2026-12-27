import BoringMilliken.ProductHomogeneousRestriction

/-! # Failure bounds for the SD-to-DS thinning argument

If the dense homogeneous conclusion fails, finitely many boring products
on each level admit a common strictly increasing failure-bound schedule.
The contradiction is ready once the compressed-tree witness is transported.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Each level has finitely many actual boring product tuples. -/
@[instance_reducible] noncomputable def boringProductFintype (n : Nat) : Fintype (O.BoringProductTuple B n) := by
  classical
  letI : Fintype ((O.toLevelEvolution B).BoringRootTuple n) := Fintype.ofFinite _
  exact Fintype.ofEquiv _ (O.boringProductRootEquiv B n).symm

/-- Every level has a boring product tuple. -/
theorem boringProduct_nonempty (n : Nat) : Nonempty (O.BoringProductTuple B n) := by
  obtain ⟨x, hx⟩ := (O.toLevelEvolution B).exists_boring_rootTuple n
  exact ⟨(O.boringProductRootEquiv B n).symm ⟨x, hx⟩⟩

/-- The dense homogeneous conclusion fails above this base. -/
def NoDenseProduct {κ : Type u} (m : Nat) (base : O.BoringProductTuple B m)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) : Prop :=
  ¬ ∃ c, ∀ t, 0 < t → O.ProductEndpointHasHomogeneous B m base colour t c

/-- The dense homogeneous conclusion for actual boring products. -/
def ProductDenseConclusion {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) : Prop :=
  ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
    ∀ t, 0 < t → O.ProductEndpointHasHomogeneous B m base colour t c

theorem noDenseProduct_of_notDense {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ¬ O.ProductDenseConclusion B colour) (n : Nat) (v : O.BoringProductTuple B n) :
    O.NoDenseProduct B n v colour := by
  rintro ⟨c, hc⟩
  exact hno ⟨n, v, c, hc⟩

/-- Failure of the dense conclusion yields an eventual failure bound. -/
theorem productEndpoint_eventual_failure {κ : Type u} [Fintype κ] (m : Nat)
    (base : O.BoringProductTuple B m) (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : O.NoDenseProduct B m base colour) :
    ∃ cutoff, 0 < cutoff ∧ ∀ t, cutoff ≤ t → ∀ c,
      ¬ O.ProductEndpointHasHomogeneous B m base colour t c := by
  classical
  have hnot : ¬ ∃ c, ∀ t, O.ProductEndpointHasHomogeneous B m base colour t c := by
    rintro ⟨c, hc⟩
    exact hno ⟨c, fun t _ => hc t⟩
  by_contra hn
  have hcof : ∀ t, ∃ t', t ≤ t' ∧ ∃ c, O.ProductEndpointHasHomogeneous B m base colour t' c := by
    intro t
    by_contra hc
    apply hn
    refine ⟨max 1 t, by omega, ?_⟩
    intro t' ht c hh
    exact hc ⟨t', by omega, c, hh⟩
  exact hnot (O.productEndpoint_cofinal_homogeneous_one_colour B m base colour hcof)

/-- The absolute level beyond which this base has no homogeneous map. -/
noncomputable def productFailureBound {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour)
    (n : Nat) (v : O.BoringProductTuple B n) : Nat :=
  n + Classical.choose (O.productEndpoint_eventual_failure B n v colour (hno n v))

theorem productFailureBound_spec {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour)
    (n : Nat) (v : O.BoringProductTuple B n) :
    n < O.productFailureBound B colour hno n v ∧
      ∀ k, O.productFailureBound B colour hno n v ≤ k → ∀ c,
        ¬ O.ProductEndpointHasHomogeneous B n v colour (k - n) c := by
  let q := Classical.choose (O.productEndpoint_eventual_failure B n v colour (hno n v))
  have hq := Classical.choose_spec (O.productEndpoint_eventual_failure B n v colour (hno n v))
  constructor
  · change n < n + q
    omega
  · intro k hk c hh
    have hqk : q ≤ k - n := by
      change n + q ≤ k at hk
      omega
    exact hq.2 (k - n) hqk c hh

/-- A strictly increasing sequence that simultaneously exceeds all failure
bounds encountered so far. -/
noncomputable def productFailureLevels {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour) : Nat → Nat := by
  classical
  letI (n : Nat) : Fintype (O.BoringProductTuple B n) := O.boringProductFintype B n
  exact HLDiagonal.schedule (fun n => O.BoringProductTuple B n) (O.productFailureBound B colour hno)

theorem productFailureLevels_strict {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour) :
    StrictMono (O.productFailureLevels B colour hno) := by
  classical
  let (n : Nat) : Fintype (O.BoringProductTuple B n) := O.boringProductFintype B n
  exact HLDiagonal.schedule_strict (fun n => O.BoringProductTuple B n) (O.productFailureBound B colour hno)

theorem productFailureLevels_dominate {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour)
    (j : Nat) (v : O.BoringProductTuple B (O.productFailureLevels B colour hno j)) :
    O.productFailureBound B colour hno _ v ≤ O.productFailureLevels B colour hno (j + 1) := by
  classical
  let (n : Nat) : Fintype (O.BoringProductTuple B n) := O.boringProductFintype B n
  exact HLDiagonal.schedule_dominates (fun n => O.BoringProductTuple B n)
    (O.productFailureBound B colour hno) j _ (le_refl _) v

/-- The largest failure bound among boring product tuples through level n. -/
noncomputable def maxProductFailureBound {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour)
    (n : Nat) : Nat := by
  classical
  letI (k : Nat) : Fintype (O.BoringProductTuple B k) := O.boringProductFintype B k
  exact HLDiagonal.boundUpTo (fun k => O.BoringProductTuple B k)
    (O.productFailureBound B colour hno) n

/-- The extra successor bound in the generic schedule is redundant: its
next value is exactly the maximum failure bound on all earlier levels. -/
theorem productFailureLevels_succ_eq_boundUpTo {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour) (j : Nat) :
    O.productFailureLevels B colour hno (j + 1) =
      O.maxProductFailureBound B colour hno (O.productFailureLevels B colour hno j) := by
  classical
  let (n : Nat) : Fintype (O.BoringProductTuple B n) := O.boringProductFintype B n
  change max (O.productFailureLevels B colour hno j + 1)
    (HLDiagonal.boundUpTo (fun n => O.BoringProductTuple B n) (O.productFailureBound B colour hno)
      (O.productFailureLevels B colour hno j)) = _
  apply Nat.max_eq_right
  obtain ⟨v⟩ := O.boringProduct_nonempty B (O.productFailureLevels B colour hno j)
  have hv := (O.productFailureBound_spec B colour hno _ v).1
  have hb := HLDiagonal.bound_le_upTo (fun n => O.BoringProductTuple B n)
    (O.productFailureBound B colour hno) (m := O.productFailureLevels B colour hno j)
    (n := O.productFailureLevels B colour hno j) (le_refl _) v
  omega

/-- The contradiction step: no full homogeneous map can run from a later
retained level above a base on an earlier retained level. -/
theorem productFailureLevels_no_homogeneous {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ∀ n (v : O.BoringProductTuple B n), O.NoDenseProduct B n v colour)
    (j k : Nat) (hjk : j < k)
    (v : O.BoringProductTuple B (O.productFailureLevels B colour hno j)) (c : κ) :
    ¬ O.ProductEndpointHasHomogeneous B (O.productFailureLevels B colour hno j) v colour
      (O.productFailureLevels B colour hno k - O.productFailureLevels B colour hno j) c := by
  have hd := O.productFailureLevels_dominate B colour hno j v
  have hmono := (O.productFailureLevels_strict B colour hno).monotone (show j + 1 ≤ k by omega)
  have hbound := le_trans hd hmono
  exact (O.productFailureBound_spec B colour hno _ v).2 _ hbound c

/-- If the dense conclusion fails, there is a strictly increasing schedule
starting at zero that forbids every homogeneous map from a later scheduled
level above any boring base on an earlier scheduled level. -/
theorem productFailureSchedule_of_notDense {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hno : ¬ O.ProductDenseConclusion B colour) :
    ∃ levels : Nat → Nat, levels 0 = 0 ∧ StrictMono levels ∧
      ∀ j k, j < k → ∀ (v : O.BoringProductTuple B (levels j)) (c : κ),
        ¬ O.ProductEndpointHasHomogeneous B (levels j) v colour (levels k - levels j) c := by
  let hn := O.noDenseProduct_of_notDense B colour hno
  refine ⟨O.productFailureLevels B colour hn, ?_, O.productFailureLevels_strict B colour hn, ?_⟩
  · rfl
  · intro j k hjk v c
    exact O.productFailureLevels_no_homogeneous B colour hn j k hjk v c

end OrderedForest
end BoringMilliken
