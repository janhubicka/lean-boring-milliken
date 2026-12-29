import BoringMilliken.StrongStepRealization
import BoringMilliken.ProtectedDensityComposition

/-! # Exact parameterization of finite strong one-step approximations

The tuple and the finite strong extension determine one another.
The parameterization forgets all subsequent choices of realization.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
set_option quotPrecheck false

/-- Distinct cone nodes have distinct ambient values, even in the same
original coordinate. -/
theorem rootSetConeValue_injective (s : ℕ) (X : Finset (Fin (O.width s))) (k : ℕ) :
    Function.Injective (O.rootSetConeValue s X k) :=
  (O.allLevelConeValue_injective s k).comp (O.rootSetConeEmbed_injective s X k)

/-- The entire unordered image of a good tuple determines that tuple. -/
theorem rootSetGoodValue_image_injective (s : ℕ) (X : Finset (Fin (O.width s))) (k : ℕ)
    (u v : (goodForest ((O.rootSetConeModel B s X).ordered.singletonEdges
      (O.rootSetConeModel B s X).boringSystem)).ProductLevel k)
    (h : ∀ z : Fin (O.width (s+k)),
      (∃ i, O.rootSetGoodValue B s X k u i = O.enum (s+k) z) ↔
      (∃ i, O.rootSetGoodValue B s X k v i = O.enum (s+k) z)) :
    u = v := by
  let M := O.rootSetConeModel B s X
  funext i
  let y := O.rootSetGoodValue B s X k u i
  let z := (O.enum (s+k)).symm y
  have he : O.enum (s+k) z = y := (O.enum (s+k)).apply_symm_apply _
  obtain ⟨j,hj⟩ := (h z).1 ⟨i,he.symm⟩
  let a : (O.rootSetConeForest s X).Level k :=
    ⟨i,⟨(u i).val.val,(((M).ordered.singletonEdges (M).boringSystem i).kernel.ambient_level
      (u i).val).symm.trans (u i).property⟩⟩
  let b : (O.rootSetConeForest s X).Level k :=
    ⟨j,⟨(v j).val.val,(((M).ordered.singletonEdges (M).boringSystem j).kernel.ambient_level
      (v j).val).symm.trans (v j).property⟩⟩
  have hab : a = b := O.rootSetConeValue_injective s X k (he.symm.trans hj.symm)
  have hij : i = j := congrArg Sigma.fst hab
  subst j
  apply Subtype.ext
  apply Subtype.ext
  have hval : a.2 = b.2 := eq_of_heq (Sigma.mk.inj hab).2
  exact congrArg (fun x : {x : (O.rootSetConeForest s X) i // (O.rootSetConeForest s X i).level x = k} => x.val) hval

/-- Finite prefix equality determines its individual frontiers and levels. -/
theorem boringApprox_sourceLevel_eq (S U : O.BoringStrongPoint B) (n j : ℕ)
    (h : S.approx n = U.approx n) (hj : j<n) (i : Fin d) :
    (S.val.coordinate i).sourceLevel j = (U.val.coordinate i).sourceLevel j := by
  have he : r n (S.val.coordinate i) = r n (U.val.coordinate i) :=
    FiniteApprox.ext_carrier ((BoringStrongPoint.approx_eq_iff.mp h) i)
  have he' := r_coherent_le (S.val.coordinate i) (U.val.coordinate i) n he (j+1) (by omega)
  exact (maxLevel_r_succ (S.val.coordinate i) j).symm.trans
    ((congrArg maxLevel he').trans (maxLevel_r_succ (U.val.coordinate i) j))

theorem boringApprox_level_eq (S U : O.BoringStrongPoint B) (n j : ℕ)
    (h : S.approx n = U.approx n) (hj : j<n) : S.val.levels j = U.val.levels j := by
  let i : Fin d := ⟨0,S.val.dimension_pos⟩
  obtain ⟨x,hx⟩ := (S.val.coordinate i).sourceLevel_nonempty j
  have hy : x ∈ (U.val.coordinate i).sourceLevel j :=
    O.boringApprox_sourceLevel_eq B S U n j h hj i ▸ hx
  exact ((congrFun (S.val.synchronized i) j).symm.trans hx.2.symm).trans
    (hy.2.trans (congrFun (U.val.synchronized i) j))

/-- The good tuples describing the one-step extensions at relative
tail level k of the nonempty prefix of height n+1. -/
noncomputable abbrev StrongStepTuple (S : O.BoringStrongPoint B) (n k : ℕ) :=
  let X := O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n)
  let M := O.rootSetConeModel B (S.val.levels n+1) X
  (goodForest (M.ordered.singletonEdges M.boringSystem)).ProductLevel k

/-- Actual finite strong products extending the prefix, with their new
level fixed. Realizers are witnesses only; they are not stored data. -/
def StrongStepApproxAt (S : O.BoringStrongPoint B) (n k : ℕ) :=
  {a : O.BoringStrongApprox B (n+2) // ∃ U : O.BoringStrongPoint B,
    U.approx (n+1) = S.approx (n+1) ∧ U.val.levels (n+1) = S.val.levels n+1+k ∧
    U.approx (n+2) = a}

/-- The next level read from the actual finite carrier is exactly the
tuple image. -/
def StrongStepReads (S : O.BoringStrongPoint B) (n k : ℕ)
    (a : O.StrongStepApproxAt B S n k) (w : O.StrongStepTuple B S n k) : Prop :=
  ∀ z : Fin (O.width (S.val.levels n+1+k)),
    (O.enum (S.val.levels n+1+k) z).2.1 ∈
      a.val.val.carriers (O.enum (S.val.levels n+1+k) z).1 ↔
    ∃ i, O.rootSetGoodValue B (S.val.levels n+1)
      (O.boundaryRootSet B (S.val.levels n) (fun j => (S.val.coordinate j).sourceLevel n)) k w i =
      O.enum (S.val.levels n+1+k) z

private theorem next_mem_carrier_iff (U : StrongVectorSubtree T) (n : ℕ) (i : Fin d)
    (x : T i) (hx : (T i).level x = U.levels (n+1)) :
    x ∈ (U.coordinate i).initialPart (n+2) ↔ x ∈ (U.coordinate i).sourceLevel (n+1) := by
  constructor
  · rintro ⟨hm,j,hj,hjl⟩
    exact ⟨hm,hx.trans (congrFun (U.synchronized i) (n+1)).symm⟩
  · intro hm
    exact (U.coordinate i).sourceLevel_subset_initialPart (n:=n+1) (m:=n+2) (by omega) hm

/-- Every good tuple has a finite extension whose carrier reads exactly
that tuple. -/
theorem strongStepReads_exists_approx (hI : ∀ j, (B j).Independent)
    (S : O.BoringStrongPoint B) (n k : ℕ) (w : O.StrongStepTuple B S n k) :
    ∃ a : O.StrongStepApproxAt B S n k, O.StrongStepReads B S n k a w := by
  obtain ⟨U,hpre,hlev,hread⟩ := O.strongStep_realize_good B hI S n k w
  refine ⟨⟨U.approx (n+2),U,hpre,hlev,rfl⟩,?_⟩
  intro z
  exact (next_mem_carrier_iff U.val n _ _ ((O.enum _ z).2.2.trans hlev.symm)).trans (hread z)

/-- Conversely every actual finite extension of this prefix determines
a good tuple with exactly its new carrier. -/
theorem strongStepReads_exists_tuple (hI : ∀ j, (B j).Independent)
    (S : O.BoringStrongPoint B) (n k : ℕ) (a : O.StrongStepApproxAt B S n k) :
    ∃ w : O.StrongStepTuple B S n k, O.StrongStepReads B S n k a w := by
  obtain ⟨U,hpre,hlev,ha⟩ := a.property
  have hp := O.boringApprox_level_eq B U S (n+1) n hpre (by omega)
  have hZ := fun i => O.boringApprox_sourceLevel_eq B U S (n+1) n hpre (by omega) i
  let p := S.val.levels n
  let X := O.boundaryRootSet B p (fun i => (S.val.coordinate i).sourceLevel n)
  let M := O.rootSetConeModel B (p+1) X
  classical
  let C : Finset ((goodForest (M.ordered.singletonEdges M.boringSystem)).ProductLevel k) := Finset.univ
  have hC : O.ProtectedDensityAt B (p+1) X U.val k C := by
    intro w _
    exact Finset.mem_univ _
  obtain ⟨w,_,hw⟩ := O.protectedDensityAt_strongStep B hI p
    (fun i => (S.val.coordinate i).sourceLevel n) U.val U.val n k U.property hp hZ hlev.symm C hC
    (fun i _ hx => hx.1)
  refine ⟨w,?_⟩
  intro z
  have hcarrier : a.val.val.carriers (O.enum (p+1+k) z).1 =
      (U.val.coordinate (O.enum (p+1+k) z).1).initialPart (n+2) :=
    (congrArg (fun b : O.BoringStrongApprox B (n+2) => b.val.carriers (O.enum (p+1+k) z).1) ha).symm
  rw [hcarrier]
  exact (next_mem_carrier_iff U.val n _ _ ((O.enum _ z).2.2.trans hlev.symm)).trans (hw z)

/-- The finite carrier determines the good tuple uniquely. -/
theorem strongStepReads_tuple_unique (S : O.BoringStrongPoint B) (n k : ℕ)
    (a : O.StrongStepApproxAt B S n k) (u v : O.StrongStepTuple B S n k)
    (hu : O.StrongStepReads B S n k a u) (hv : O.StrongStepReads B S n k a v) : u=v := by
  exact O.rootSetGoodValue_image_injective B _ _ k u v (fun z => (hu z).symm.trans (hv z))

/-- Conversely the good tuple determines the entire finite approximation. -/
theorem strongStepReads_approx_unique (S : O.BoringStrongPoint B) (n k : ℕ)
    (a b : O.StrongStepApproxAt B S n k) (w : O.StrongStepTuple B S n k)
    (ha : O.StrongStepReads B S n k a w) (hb : O.StrongStepReads B S n k b w) : a=b := by
  obtain ⟨U,hUp,hUl,hUa⟩ := a.property
  obtain ⟨V,hVp,hVl,hVb⟩ := b.property
  have hpr : vectorApprox (n+1) U.val = vectorApprox (n+1) V.val :=
    congrArg Subtype.val (hUp.trans hVp.symm)
  have hnew (i : Fin d) : (U.val.coordinate i).sourceLevel (n+1) = (V.val.coordinate i).sourceLevel (n+1) := by
    ext x
    constructor
    · intro hx
      let z := (O.enum (S.val.levels n+1+k)).symm ⟨i,⟨x,hx.2.trans
        ((congrFun (U.val.synchronized i) (n+1)).trans hUl)⟩⟩
      have he := (O.enum (S.val.levels n+1+k)).apply_symm_apply
        (⟨i,⟨x,hx.2.trans ((congrFun (U.val.synchronized i) (n+1)).trans hUl)⟩⟩ : T.Level _)
      have hm : x ∈ a.val.val.carriers i := by
        rw [← hUa]
        exact (U.val.coordinate i).sourceLevel_subset_initialPart (by omega) hx
      have hz : (O.enum _ z).2.1 ∈ a.val.val.carriers (O.enum _ z).1 := by
        rw [he]
        exact hm
      have hz' := (hb z).2 ((ha z).1 hz)
      rw [he,← hVb] at hz'
      exact ⟨hz'.1,(hx.2.trans ((congrFun (U.val.synchronized i) (n+1)).trans hUl)).trans
        (hVl.symm.trans (congrFun (V.val.synchronized i) (n+1)).symm)⟩
    · intro hx
      let z := (O.enum (S.val.levels n+1+k)).symm ⟨i,⟨x,hx.2.trans
        ((congrFun (V.val.synchronized i) (n+1)).trans hVl)⟩⟩
      have he := (O.enum (S.val.levels n+1+k)).apply_symm_apply
        (⟨i,⟨x,hx.2.trans ((congrFun (V.val.synchronized i) (n+1)).trans hVl)⟩⟩ : T.Level _)
      have hm : x ∈ b.val.val.carriers i := by
        rw [← hVb]
        exact (V.val.coordinate i).sourceLevel_subset_initialPart (by omega) hx
      have hz : (O.enum _ z).2.1 ∈ b.val.val.carriers (O.enum _ z).1 := by
        rw [he]
        exact hm
      have hz' := (ha z).2 ((hb z).1 hz)
      rw [he,← hUa] at hz'
      exact ⟨hz'.1,(hx.2.trans ((congrFun (V.val.synchronized i) (n+1)).trans hVl)).trans
        (hUl.symm.trans (congrFun (U.val.synchronized i) (n+1)).symm)⟩
  apply Subtype.ext
  rw [← hUa,← hVb]
  exact Subtype.ext (vectorApprox_succ_eq_of_sourceLevel U.val V.val (n+1) hpr hnew)

/-- The bijection used in the definition of density on one-level
extensions. Both sides consist of actual finite data. -/
noncomputable def strongStepEquiv (hI : ∀ j, (B j).Independent)
    (S : O.BoringStrongPoint B) (n k : ℕ) :
    O.StrongStepTuple B S n k ≃ O.StrongStepApproxAt B S n k where
  toFun w := Classical.choose (O.strongStepReads_exists_approx B hI S n k w)
  invFun a := Classical.choose (O.strongStepReads_exists_tuple B hI S n k a)
  left_inv w := O.strongStepReads_tuple_unique B S n k _ _ _
    (Classical.choose_spec (O.strongStepReads_exists_tuple B hI S n k _))
    (Classical.choose_spec (O.strongStepReads_exists_approx B hI S n k w))
  right_inv a := O.strongStepReads_approx_unique B S n k _ _ _
    (Classical.choose_spec (O.strongStepReads_exists_approx B hI S n k _))
    (Classical.choose_spec (O.strongStepReads_exists_tuple B hI S n k a))

theorem strongStepEquiv_reads (hI : ∀ j, (B j).Independent)
    (S : O.BoringStrongPoint B) (n k : ℕ) (w : O.StrongStepTuple B S n k) :
    O.StrongStepReads B S n k (O.strongStepEquiv B hI S n k w) w :=
  Classical.choose_spec (O.strongStepReads_exists_approx B hI S n k w)

/-- Exact transport of the finite-approximation carrier under actual
strong composition. -/
theorem composeVector_initialPart (S : StrongVectorSubtree T)
    (Q : StrongVectorSubtree (T.selectedStrongForest S.coordinate)) (n : ℕ) (i : Fin d) :
    ((composeVector S Q).coordinate i).initialPart n =
      StrongComposition.value (S.coordinate i) '' (Q.coordinate i).initialPart n := by
  let R := S.coordinate i
  let V : StrongSubtree (StrongComposition.Compressed R) := Q.coordinate i
  change (StrongComposition.compose R V).initialPart n =
    StrongComposition.value R '' V.initialPart n
  induction n with
  | zero => rw [StrongSubtree.initialPart_zero,StrongSubtree.initialPart_zero,Set.image_empty]
  | succ n ih =>
    rw [StrongSubtree.initialPart_succ,StrongSubtree.initialPart_succ,ih,Set.image_union,
      StrongComposition.compose_sourceLevel]

/-- Equality of finite inner approximations is equivalent to equality
of their actual original-forest finite approximations. -/
theorem composeVector_approx_eq_iff (S : StrongVectorSubtree T)
    (Q R : StrongVectorSubtree (T.selectedStrongForest S.coordinate)) (n : ℕ) :
    vectorApprox n (composeVector S Q) = vectorApprox n (composeVector S R) ↔
      vectorApprox n Q = vectorApprox n R := by
  constructor
  · intro he
    apply FiniteVectorApprox.ext_carriers
    intro i
    have H := congrArg (fun a : FiniteVectorApprox T n => a.carriers i) he
    change ((composeVector S Q).coordinate i).initialPart n =
      ((composeVector S R).coordinate i).initialPart n at H
    rw [composeVector_initialPart,composeVector_initialPart] at H
    exact Set.image_injective.mpr (StrongComposition.value_injective (S.coordinate i)) H
  · intro he
    apply FiniteVectorApprox.ext_carriers
    intro i
    change ((composeVector S Q).coordinate i).initialPart n =
      ((composeVector S R).coordinate i).initialPart n
    rw [composeVector_initialPart,composeVector_initialPart]
    exact congrArg (fun A => StrongComposition.value (S.coordinate i) '' A)
      (congrArg (fun a : FiniteVectorApprox (T.selectedStrongForest S.coordinate) n => a.carriers i) he)

end OrderedForest
end BoringMilliken
