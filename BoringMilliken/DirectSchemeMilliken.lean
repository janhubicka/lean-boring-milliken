import BoringMilliken.SchemeMilliken
import BoringMilliken.RequirementFusion

/-! # Direct finite-colour fusion proof of Milliken

The finite-colour one-step pigeonhole axiom allows a finite family
of requirements at every protected depth. Fuse to make the colour
of each next approximation depend only on its preceding prefix,
then induct on the height. This is the direct induction used in the
manuscript, expressed with the reusable abstract fusion interface.
-/
namespace BoringMilliken
open RamseySpace
variable {S : ApproximationSystem}

/-- The two-colour one-step axiom suffices for arbitrary finite colours,
with exactly the same protected depth. -/
theorem oneStep_finiteColour (R : AbstractRamseySpace S)
    {κ : Type u} [Fintype κ] {n d : Nat} (a : S.Approx n)
    (B : S.Point) (hd : R.fin.HasDepth a B d) (χ : S.Approx (n+1) → κ) :
    ∃ G, G ∈ S.levelNeighborhood d B ∧ ∃ c : κ,
      ∀ b ∈ S.oneStepApproximations a G, χ b = c := by
  classical
  have aux (t : Finset κ) (B : S.Point) (hd : R.fin.HasDepth a B d) :
      ∃ G, G ∈ S.levelNeighborhood d B ∧
        ((∃ c : κ, ∀ b ∈ S.oneStepApproximations a G, χ b = c) ∨
          ∀ b ∈ S.oneStepApproximations a G, χ b ∉ t) := by
    induction t using Finset.induction_on generalizing B with
    | empty => exact ⟨B,S.self_mem_levelNeighborhood d B,Or.inr (by simp)⟩
    | @insert c t hc ih =>
      obtain ⟨Y,hY,hYχ⟩ := ih B hd
      rcases hYχ with hconst | havoid
      · exact ⟨Y,hY,Or.inl hconst⟩
      · have hdY := (R.fin.hasDepth_iff_of_mem_levelNeighborhood hY).mpr hd
        obtain ⟨Z,hZ,hZχ⟩ := R.pigeonhole a Y hdY {b | χ b = c}
        refine ⟨Z,S.levelNeighborhood_mono hY hZ,?_⟩
        rcases hZχ with hmono | hdis
        · exact Or.inl ⟨c,fun b hb => hmono hb⟩
        · right
          intro b hb hχ
          rcases Finset.mem_insert.mp hχ with he | ht
          · exact Set.disjoint_left.mp hdis hb he
          · exact havoid b (S.oneStepApproximations_mono hZ.1 hb) ht
  obtain ⟨G,hG,hχ⟩ := aux Finset.univ B hd
  rcases hχ with hconst | havoid
  · exact ⟨G,hG,hconst⟩
  · obtain ⟨X,hX⟩ := R.amalgamation_nonempty a B hd hG
    let b := S.approx (n+1) X
    exact False.elim (havoid b ⟨X,hX,rfl⟩ (Finset.mem_univ _))

/-- The height-n approximations of one finite depth form a finite
family, by A.2 of the abstract Ramsey space. -/
theorem fixedHeightDepth_finite (R : AbstractRamseySpace S) (n d : Nat) (Y : S.Point) :
    ({a : S.Approx n | R.fin.HasDepth a Y d} : Set (S.Approx n)).Finite := by
  let f : S.Approx n → S.FiniteApprox := fun a => ⟨n,a⟩
  have hf : Function.Injective f := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h := (R.fin.depthApproximations_finite Y d).preimage hf.injOn
  have he : f ⁻¹' R.fin.depthApproximations Y d = {a : S.Approx n | R.fin.HasDepth a Y d} := by
    ext a
    exact R.fin.mem_depthApproximations
  rwa [he] at h

/-- The requirements at a protected depth are the one-step
stabilizations of all height-n prefixes ending at that depth. -/
noncomputable def oneStepColourPlan (R : AbstractRamseySpace S)
    {κ : Type u} [Fintype κ] (n : Nat) (χ : S.Approx (n+1) → κ) :
    RequirementPlan S (S.Approx n) where
  holds a X := ∀ b ∈ S.oneStepApproximations a X,
    ∀ c ∈ S.oneStepApproximations a X, χ b = χ c
  requirements d Y := (fixedHeightDepth_finite R n d Y).toFinset
  hereditary := by
    intro a X Y hXY hYχ b hb c hc
    exact hYχ b (S.oneStepApproximations_mono hXY hb) c (S.oneStepApproximations_mono hXY hc)
  refine_one d Y a ha Z hZ := by
    have hd : a ∈ {a : S.Approx n | R.fin.HasDepth a Y d} :=
      (Set.Finite.mem_toFinset (fixedHeightDepth_finite R n d Y)).mp ha
    have hdZ := (R.fin.hasDepth_iff_of_mem_levelNeighborhood hZ).mpr hd
    obtain ⟨W,hW,c,hχ⟩ := oneStep_finiteColour R a Z hdZ χ
    exact ⟨W,hW,fun b hb b' hb' => (hχ b hb).trans (hχ b' hb').symm⟩

/-- The diagonal fusion makes the colour of the next approximation
depend only on the preceding height-n approximation. -/
theorem oneStep_colour_stabilizes (R : AbstractRamseySpace S) (C : FusionComplete S)
    {κ : Type u} [Fintype κ] (n : Nat) (χ : S.Approx (n+1) → κ) (B : S.Point) :
    ∃ G, S.le G B ∧ ∀ X Y, S.le X G → S.le Y G →
      S.approx n X = S.approx n Y → χ (S.approx (n+1) X) = χ (S.approx (n+1) Y) := by
  classical
  let P := oneStepColourPlan R n χ
  let F := P.sequence 0 B
  obtain ⟨G,hG⟩ := C.exists_limit (P.sequence_isFusion 0 B)
  refine ⟨G,(hG 0).1,?_⟩
  intro X Y hX hY he
  let a := S.approx n X
  have hXa : X ∈ S.neighborhood a G := ⟨hX,rfl⟩
  have hYa : Y ∈ S.neighborhood a G := ⟨hY,he.symm⟩
  obtain ⟨m,hm⟩ := R.fin.exists_hasDepth_of_mem_neighborhood hXa
  have hGF : G ∈ S.levelNeighborhood m (F m) := by
    simpa only [Nat.zero_add] using hG m
  have hmF := (R.fin.hasDepth_iff_of_mem_levelNeighborhood hGF).mp hm
  have ha : a ∈ P.requirements m (F m) :=
    (Set.Finite.mem_toFinset _).mpr hmF
  have hstage := P.step_holds m (F m) a ha
  have hGnext : S.le G (P.step m (F m)) := by
    simpa only [RequirementPlan.sequence,Nat.zero_add,F] using (hG (m+1)).1
  have hstable := P.hereditary a hGnext hstage
  exact hstable (S.approx (n+1) X) ⟨X,hXa,rfl⟩ (S.approx (n+1) Y) ⟨Y,hYa,rfl⟩

/-- Direct induction on the colour height, independent of the
abstract Baire theorem. -/
theorem directFiniteColourApproximation (R : AbstractRamseySpace S) (C : FusionComplete S)
    {κ : Type u} [Fintype κ] (n : Nat) (χ : S.Approx n → κ) (B : S.Point) :
    ∃ G, S.le G B ∧ ∃ c : κ, ∀ X, S.le X G → χ (S.approx n X) = c := by
  induction n generalizing B with
  | zero =>
    exact ⟨B,S.le_refl B,χ S.empty,fun X _ => congrArg χ (S.approx_zero X)⟩
  | succ n ih =>
    classical
    obtain ⟨G,hG,hstable⟩ := oneStep_colour_stabilizes R C n χ B
    let χ' (a : S.Approx n) : κ :=
      if h : (S.neighborhood a G).Nonempty then χ (S.approx (n+1) (Classical.choose h))
      else χ (S.approx (n+1) B)
    obtain ⟨H,hH,c,hχ⟩ := ih χ' G
    refine ⟨H,S.le_trans hH hG,c,?_⟩
    intro X hX
    have hXG := S.le_trans hX hH
    let a := S.approx n X
    have hne : (S.neighborhood a G).Nonempty := ⟨X,hXG,rfl⟩
    have hY := Classical.choose_spec hne
    have he := hstable X (Classical.choose hne) hXG hY.1 hY.2.symm
    have hh := hχ X hX
    change χ' a = c at hh
    dsimp only [χ'] at hh
    rw [dite_eq_left hne] at hh
    exact he.trans hh

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Direct finite-colour proof for boring full schemes (the
combinatorial proof, not the topological implication). -/
theorem schemeMilliken_direct (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (χ : O.FiniteScheme B n → κ) (f : O.FullScheme B) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ ∃ c : κ,
      ∀ a : O.FiniteScheme B n, (∃ m, a.RangeSubscheme (g.approx m)) → χ a = c := by
  obtain ⟨g,hg,c,hχ⟩ := directFiniteColourApproximation
    (O.schemeAbstractRamseySpace B hd) (O.schemeFusionComplete B) n χ f
  refine ⟨g,hg,c,?_⟩
  rintro a ⟨m,ha⟩
  obtain ⟨X,hX,hXa⟩ := FiniteScheme.exists_relativeExtension ha
  have h := hχ X hX
  change χ (X.approx n) = c at h
  rwa [hXa] at h

end OrderedForest
end BoringMilliken
