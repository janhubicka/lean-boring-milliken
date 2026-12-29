import BoringMilliken.SchemeOneStep
import BoringMilliken.RelativeBoringHL
import BoringMilliken.FiniteRelativeProjection
import BoringMilliken.SchemeAmalgamation
import RamseySpace.Axioms

/-! # A.4 for full boring extension schemes

At the exact depth of the fixed finite prefix, colour the boring root
products of the actual rebased tail forest by the corresponding one-step
extension. Relative boring Halpern--Läuchli and relative projection lifting
give a tail refinement, which is grafted to the preserved ambient prefix.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

/-- Interpret any boring root product as a one-step extension of the
fixed prefix, regardless of its containment in a particular scheme. -/
noncomputable def tupleOneStep (s : Nat) (hs : a.cut = s) (h : Nat)
    (v : (O.allLevelConeModel B s).ordered.BoringProductTuple (O.allLevelConeModel B s).boringSystem h) :
    O.FiniteScheme B (n+1) :=
  (a.graftCones s hs (singleRoot (FullExtensionMap.ofRootProduct v)).extend).approx (n+1)

/-- The root tuple of a cone scheme gives its actual first block and
hence its actual one-step extension of the prefix. -/
theorem tupleOneStep_eq_graft (s : Nat) (hs : a.cut = s)
    (g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem) :
    a.tupleOneStep s hs (g.levels 0) g.rootMap.rootProduct =
      (a.graftCones s hs g).approx (n+1) := by
  apply a.graft_oneStep_eq hs
  rw [g.firstBlock_eq_rootMap]
  have he := (singleRoot (FullExtensionMap.ofRootProduct g.rootMap.rootProduct)).extensionBlock_of_lt 0 (by omega)
  change ((singleRoot (FullExtensionMap.ofRootProduct g.rootMap.rootProduct)).extend).block 0 =
    ⟨0,g.levels 0,FullExtensionMap.ofRootProduct g.rootMap.rootProduct⟩ at he
  rw [he,FullExtensionMap.ofRootProduct_rootProduct]

end FiniteScheme

private theorem cast_product_value {h k : Nat} (e : h=k) (v : O.BoringProductTuple B h) (i : Fin d) :
    (((e ▸ v : O.BoringProductTuple B k).1 i).1) = (v.1 i).1 := by
  cases e
  rfl

private theorem cast_product_colour {κ : Type u}
    (χ : (h : Nat) → O.BoringProductTuple B h → κ)
    {h k : Nat} (e : h=k) (v : O.BoringProductTuple B h) :
    χ k (e ▸ v) = χ h v := by
  cases e
  rfl

/-- Positive dimension guarantees nonempty levels, including the cut
at which the cone forest is formed. -/
theorem width_positive (O : OrderedForest T) (hd : 0<d) (s : Nat) :
    0 < O.width s := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨x,hx⟩ := (T i).levelSet_nonempty s
  exact ((O.enum s).symm ⟨i,⟨x,hx⟩⟩).isLt.trans_le (le_rfl) |> Nat.zero_lt_of_lt

variable (O B)

/-- A.4 for the concrete space, with the exact upstream pigeonhole
statement and the actual one-step approximations. -/
theorem schemePigeonhole (hd : 0<d) {n m : Nat}
    (a : (O.schemeApproximationSystem B).Approx n)
    (f : (O.schemeApproximationSystem B).Point)
    (hdepth : (O.schemeFinitization B).HasDepth a f m)
    (V : Set ((O.schemeApproximationSystem B).Approx (n+1))) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      ((O.schemeApproximationSystem B).oneStepApproximations a c ⊆ V ∨
        Disjoint ((O.schemeApproximationSystem B).oneStepApproximations a c) V) := by
  classical
  obtain ⟨ha,hcut⟩ := FiniteScheme.hasDepth_iff_cut.mp hdepth
  let s := a.cut
  have hf : s = (f.block m).source := hcut
  let A := O.allLevelConeModel B s
  let p := f.rebaseTail m s hf
  let χ : (h : Nat) → A.ordered.BoringProductTuple A.boringSystem h → Bool :=
    fun h v => if a.tupleOneStep s rfl h v ∈ V then true else false
  have hspos := O.width_positive hd s
  obtain ⟨K,hK,U,hu,hU,hsub,c0,hmono⟩ := A.ordered.productStrong_relative A.boringSystem
    p.projection p.levels p.projection_levels p.levels_strict p.projection_boring hspos χ
  obtain ⟨g,hg,hgL,hgP⟩ := p.relativeProjection_surjective U K hu hK hU hsub hspos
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
  have hmono' (b : O.FiniteScheme B (n+1))
      (hb : b ∈ (O.schemeApproximationSystem B).oneStepApproximations a c) :
      (if b ∈ V then true else false) = c0 := by
    obtain ⟨X,hX,hbX⟩ := hb
    have hXp : X.approx n = a := hX.2
    have hXs : s = (X.block n).source := by
      change a.cut = (X.block n).source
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
    let w : A.ordered.BoringProductTuple A.boringSystem (K j) := hjK ▸ v
    have hw (i : Fin (O.width s)) : (w.1 i).1 ∈ (U i).carrier := by
      rw [cast_product_value hjK v i,← hgP]
      have hroot : (v.1 i).1 ∈ (q.projection i).carrier := by
        change (q.rootMap.rootProduct.1 i).1 ∈ (q.projection i).carrier
        rw [← q.projection_root i]
        exact (q.projection i).root_mem
      exact FullScheme.projection_mono hq i hroot
    have hχ := hmono j w hw
    have hχ' : χ (q.levels 0) v = c0 :=
      (cast_product_colour χ hjK v).symm.trans hχ
    change (if a.tupleOneStep s rfl (q.levels 0) q.rootMap.rootProduct ∈ V then true else false) = c0 at hχ'
    rwa [htuple] at hχ'
  refine ⟨c,hc,?_⟩
  cases c0 with
  | false =>
    right
    apply Set.disjoint_left.mpr
    intro b hb hV
    have h := hmono' b hb
    simp at h
    exact h hV
  | true =>
    left
    intro b hb
    by_contra hn
    have h := hmono' b hb
    simp at h
    exact hn h

/-- The actual scheme space satisfies A.1--A.4, using the checked
boring Halpern--Läuchli theorem in positive dimension. -/
noncomputable def schemeAbstractRamseySpace (hd : 0<d) :
    RamseySpace.AbstractRamseySpace (O.schemeApproximationSystem B) where
  fin := O.schemeFinitization B
  amalgamation_nonempty := fun {_n} a f {_m} h ⦃_A⦄ hA => O.schemeAmalgamation_nonempty B a f h hA
  amalgamation_refine := fun {_n} a f {_m} h => O.schemeAmalgamation_refine B a f h
  pigeonhole := fun {_n} a f {_m} h => O.schemePigeonhole B hd a f h

end OrderedForest
end BoringMilliken
