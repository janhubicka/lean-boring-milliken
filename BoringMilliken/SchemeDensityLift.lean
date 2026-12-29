import BoringMilliken.RelativeDensityLift
import BoringMilliken.SchemePigeonhole

/-! # Dense cone projections lift to genuine scheme refinements -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem cast_product_value {h k : Nat} (e : h=k) (v : O.BoringProductTuple B h) (i : Fin d) :
    (((e ▸ v : O.BoringProductTuple B k).1 i).1) = (v.1 i).1 := by
  cases e
  rfl

private theorem cast_boring_product_readout {κ : Type u}
    (χ : (h : Nat) → O.BoringProductTuple B h → κ)
    {h k : Nat} (e : h=k) (v : O.BoringProductTuple B h) :
    χ k (e ▸ v) = χ h v := by
  cases e
  rfl

variable {n m : ℕ}
    (a : (O.schemeApproximationSystem B).Approx n)
    (f : (O.schemeApproximationSystem B).Point)
    (hf : a.cut = (f.block m).source)
local notation "s" => a.cut
local notation "A" => O.allLevelConeModel B a.cut
local notation "p" => f.rebaseTail m a.cut hf

/-- A relative strong refinement whose boring products are in the target
event gives an actual scheme refinement, preserving exactly the prescribed
prefix and tail levels, with every one-step approximation in the event.
This is the geometric last step, independently of how the dense product
was obtained. -/
theorem schemeDensityLift (hd : 0 < d)
    (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (K : ℕ → ℕ) (hK : StrictMono K)
    (U : ∀ i, StrongSubtree ((A).forest i)) (hu : ∀ i, (U i).levels = K)
    (hU : (A).ordered.BoringStrongProduct (A).boringSystem U K hu hK)
    (hsub : ∀ i, (U i).carrier ⊆ ((p).projection i).carrier)
    (hgood : ∀ j (v : (A).ordered.BoringProductTuple (A).boringSystem (K j)),
      (∀ i, (v.1 i).1 ∈ (U i).carrier) →
      a.tupleOneStep s rfl (K j) v ∈ V) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (O.schemeApproximationSystem B).oneStepApproximations a c ⊆ V ∧
      ∃ hcCut : s = (c.block m).source, (c.rebaseTail m s hcCut).levels = K := by
  classical
  have hspos := O.width_positive hd s
  obtain ⟨g,hg,hgL,hgP⟩ := (p).relativeProjection_surjective U K hu hK hU hsub hspos
  have hprefix : (f.approx m).cut = s := (f.prefix_cut m).trans hf.symm
  let c := (f.approx m).graftCones s hprefix g
  have hc : c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f :=
    ⟨(f.approx m).graftCones_rangeSubscheme hprefix hf
        (FiniteScheme.rangeSubscheme_refl _) hg,
      (f.approx m).graftCones_prefix s hprefix g⟩
  have hcCut : s = (c.block m).source := by
    have hcp : c.approx m = f.approx m := hc.2
    rw [← c.prefix_cut,hcp,hprefix]
  have hcTail : c.rebaseTail m s hcCut = g :=
    (f.approx m).graftCones_rebaseTail s hprefix g hcCut
  refine ⟨c,hc,?_,hcCut,?_⟩
  · intro b hb
    obtain ⟨X,hX,hbX⟩ := hb
    have hXp : X.approx n = a := hX.2
    have hXs : s = (X.block n).source := by
      rw [← hXp,X.prefix_cut]
    let q := X.rebaseTail n s hXs
    have hq : q.RangeSubscheme g := by
      rw [← hcTail]
      exact c.rebaseTail_mono hX.1 n m s hXs hcCut
    have hbG : (a.graftCones s rfl q).approx (n+1) = b := by
      rw [a.graft_rebasedTail X hXp s rfl hXs]
      exact hbX
    have htuple : a.tupleOneStep s rfl (q.levels 0) q.rootMap.rootProduct = b :=
      (a.tupleOneStep_eq_graft s rfl q).trans hbG
    let v := q.rootMap.rootProduct
    obtain ⟨j,hj⟩ := hq.levels 0
    have hjK : q.levels 0 = K j := hj.trans (congrFun hgL j)
    let w : (A).ordered.BoringProductTuple (A).boringSystem (K j) := hjK ▸ v
    have hw (i : Fin (O.width s)) : (w.1 i).1 ∈ (U i).carrier := by
      rw [cast_product_value _ _ hjK v i,← hgP]
      have hroot : (v.1 i).1 ∈ (q.projection i).carrier := by
        change (q.rootMap.rootProduct.1 i).1 ∈ (q.projection i).carrier
        rw [← q.projection_root i]
        exact (q.projection i).root_mem
      exact FullScheme.projection_mono hq i hroot
    have hh := hgood j w hw
    change a.tupleOneStep s rfl (K j) (hjK ▸ v) ∈ V at hh
    have hcst : a.tupleOneStep s rfl (K j) (hjK ▸ v) =
        a.tupleOneStep s rfl (q.levels 0) v := by
      exact cast_boring_product_readout _ _ (fun h z => a.tupleOneStep s rfl h z) hjK v
    rwa [hcst,htuple] at hh
  · rw [hcTail,hgL]

set_option quotPrecheck false
local notation "R" => selectedStrongOrdered ((A).ordered) (A).boringSystem (p).projection (p).levels (p).projection_levels (p).levels_strict
local notation "E" => selectedStrongBoringSystem ((A).ordered) (A).boringSystem (p).projection (p).levels (p).projection_levels (p).levels_strict

/-- Infinite one-level density theorem for extension schemes. The event is
pulled back through the actual selected product, and the original prefix
is kept. The returned tail levels, measured in the projected scheme,
belong to the given infinite set. -/
theorem schemeDensity_infinite (hd : 0 < d) (hI : ∀ j, (B j).Independent)
    (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (b : Fin (O.width s) → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest ((R).singletonEdges (E))) b)
    (J : Set ℕ) (hJ : J.Infinite)
    (C : ∀ j, Finset ((goodForest ((R).singletonEdges (E))).ProductLevel j))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ j ∈ J, ε ≤ walkDensity (productParent (goodForest ((R).singletonEdges (E)))) (fun _ => 1) j (C j))
    (hC : ∀ j w, w ∈ C j →
      a.tupleOneStep s rfl ((p).levels j)
        ((A).ordered.selectedProductLift (A).boringSystem (p).projection (p).levels
          (p).projection_levels (p).levels_strict (p).projection_boring j
          ((R).goodProductEquiv (E) ((A).ordered.selectedStrongBoringSystem_independent (A).boringSystem
            (O.allLevelConeModel_independent B hI s) (p).projection (p).levels
            (p).projection_levels (p).levels_strict) j w)) ∈ V) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (O.schemeApproximationSystem B).oneStepApproximations a c ⊆ V ∧
      ∃ (hcCut : s = (c.block m).source) (K : ℕ → ℕ),
        StrictMono K ∧ (∀ j, K j ∈ J) ∧ (c.rebaseTail m s hcCut).levels = (p).levels ∘ K := by
  have hIA := O.allLevelConeModel_independent B hI s
  have hIR := (A).ordered.selectedStrongBoringSystem_independent (A).boringSystem hIA
    (p).projection (p).levels (p).projection_levels (p).levels_strict
  obtain ⟨Q,hQ,hgood⟩ := (R).infinite_ordered_independent_densityHL (E) hIR
    (O.width_positive hd s) b hb hbranch J hJ C hε hε' hden
  obtain ⟨U,hu,hU,hsub,hread⟩ := (A).ordered.relativeDensityLift (A).boringSystem
    (p).projection (p).levels (p).projection_levels (p).levels_strict
    (p).projection_boring hIA Q hQ (fun _ => True) C (fun q _ => (hgood q).2)
  obtain ⟨c,hc,hV,hcCut,hlevels⟩ := O.schemeDensityLift B a f hf hd V ((p).levels ∘ Q.levels)
    ((p).levels_strict.comp Q.levels_strictMono) U hu hU hsub (by
      intro q v hv
      obtain ⟨w,hw,he⟩ := hread q trivial v hv
      rw [← he]
      exact hC (Q.levels q) w hw)
  exact ⟨c,hc,hV,hcCut,Q.levels,Q.levels_strictMono,fun j => (hgood j).1,hlevels⟩

end OrderedForest
end BoringMilliken
