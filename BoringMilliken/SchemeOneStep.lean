import BoringMilliken.SchemeTailRebase
import BoringMilliken.FiniteSchemeProjection

/-! # One-step extensions are first blocks of reductions of the tail

The fixed prefix and the exact cut determine the reconstruction. No
projection or Ramsey axiom is needed for this correspondence. -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

/-- Rebasing and then grafting the tail of a scheme with the specified
prefix recovers the original scheme. -/
theorem graft_rebasedTail (X : O.FullScheme B) (hX : X.approx n = a)
    (s : Nat) (hs : a.cut = s) (hXs : s = (X.block n).source) :
    a.graftCones s hs (X.rebaseTail n s hXs) = X := by
  apply FullScheme.ext_block
  funext k
  by_cases hk : k<n
  · rw [a.graftCones_block_prefix s hs _ hk,← hX]
    rfl
  · conv_lhs => rw [show k=n+(k-n) by omega]
    rw [a.graftCones_block_tail,X.rebaseTail_recover]
    congr 1
    omega

/-- A one-step extension is precisely the prefix followed by the first
block of an arbitrary reduction of the rebased tail. -/
theorem oneStep_iff_tail {m s : Nat} (f : O.FullScheme B)
    (ha : a.RangeSubscheme (f.approx m)) (hs : a.cut = s)
    (hf : s = (f.block m).source) (b : O.FiniteScheme B (n+1)) :
    b ∈ (O.schemeApproximationSystem B).oneStepApproximations a f ↔
      ∃ g : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem,
        g.RangeSubscheme (f.rebaseTail m s hf) ∧ (a.graftCones s hs g).approx (n+1) = b := by
  constructor
  · rintro ⟨X,hX,hb⟩
    have hXp : X.approx n = a := hX.2
    have hXs : s = (X.block n).source := by rw [← hs,← hXp,X.prefix_cut]
    refine ⟨X.rebaseTail n s hXs,f.rebaseTail_mono hX.1 n m s hXs hf,?_⟩
    rw [a.graft_rebasedTail X hX.2 s hs hXs]
    exact hb
  · rintro ⟨g,hg,hb⟩
    exact ⟨a.graftCones s hs g,⟨a.graftCones_rangeSubscheme hs hf ha hg,a.graftCones_prefix s hs g⟩,hb⟩

/-- In particular, two grafts with the same first cone block give the
same one-step extension of the specified finite prefix. -/
theorem graft_oneStep_eq {s : Nat} (hs : a.cut = s)
    {g h : (O.allLevelConeModel B s).ordered.FullScheme (O.allLevelConeModel B s).boringSystem}
    (he : g.block 0 = h.block 0) :
    (a.graftCones s hs g).approx (n+1) = (a.graftCones s hs h).approx (n+1) := by
  apply FiniteScheme.ext_block
  funext k
  by_cases hk : k.val<n
  · exact (a.graftCones_block_prefix s hs g hk).trans (a.graftCones_block_prefix s hs h hk).symm
  · have hk' : k.val = n+0 := by have := k.isLt; omega
    change (a.graftCones s hs g).block k.val = (a.graftCones s hs h).block k.val
    rw [hk',a.graftCones_block_tail,a.graftCones_block_tail,he]

/-- A one-block finite scheme rooted on the whole level zero. -/
def singleRoot {h : Nat} (F : O.FullExtensionMap B 0 h) : O.FiniteScheme B 1 where
  block _ := ⟨0,h,F⟩
  source_zero _ := rfl
  consecutive k hk := False.elim (by omega)

end FiniteScheme

namespace FullScheme

/-- The first block is the full root map with its exact height. -/
theorem firstBlock_eq_rootMap (f : O.FullScheme B) :
    f.block 0 = (⟨0,f.levels 0,f.rootMap⟩ : O.ExtensionBlock B) := by
  have aux (b : O.ExtensionBlock B) (s h : Nat) (hs : b.source = s) (ht : b.finish = s+h) :
      b = (⟨s,h,b.asMap s h hs ht⟩ : O.ExtensionBlock B) := by
    cases b with
    | mk t k F =>
      change t = s at hs
      subst t
      have hh : k = h := by change s+k = s+h at ht; omega
      subst k
      rfl
  exact aux (f.block 0) 0 (f.levels 0) f.source_zero (Nat.zero_add _).symm

/-- Any boring root product contained in the projection at a selected
level is realized as exactly the first block of a relative full scheme.
This is the intrinsic height-one case, with no infinite realization
hypothesis on the tuple. -/
theorem exists_relative_rootBlock (f : O.FullScheme B) (h j : Nat)
    (hj : h = f.levels j) (v : O.BoringProductTuple B h)
    (hv : ∀ i, (v.1 i).1 ∈ (f.projection i).carrier) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧
      g.block 0 = (⟨0,h,FullExtensionMap.ofRootProduct v⟩ : O.ExtensionBlock B) := by
  let F := FullExtensionMap.ofRootProduct v
  let a := FiniteScheme.singleRoot F
  have hr : F.rootProduct = v := FullExtensionMap.rootProduct_ofRootProduct v
  have hc : ∀ x z, F.map.endpoint x = some z →
      (O.enum (0+h) z).2.1 ∈ (f.projection (O.enum (0+h) z).1).carrier := by
    intro x z hx
    have he : F.image x = z := Option.some.inj ((F.endpoint_eq x).symm.trans hx)
    let i := O.rootIndexEquiv x
    have hroot := F.rootProduct_image_enum i
    rw [O.rootIndexEquiv.symm_apply_apply x,he,hr] at hroot
    have hnode : O.enum (0+h) z = (⟨i,v.1 i⟩ : T.Level (0+h)) :=
      (congrArg (O.enum (0+h)) hroot).trans ((O.enum (0+h)).apply_symm_apply _)
    rw [hnode]
    exact hv i
  have ha : a.RangeSubscheme (f.approx (j+1)) := by
    constructor
    · intro i
      exact ⟨⟨j,by omega⟩,(Nat.zero_add h).trans hj⟩
    · intro i k hlo hhi x
      change f.levels k ≤ 0+h at hhi
      have hk : k.val ≤ j := f.levels_strict.le_iff_le.mp
        (hhi.trans ((Nat.zero_add h).trans hj).le)
      exact f.endpointMap_respectsBlock_of_projection F.map k j hk
        ((Nat.zero_add h).trans hj) hc x (F.image x) (F.endpoint_eq x)
  obtain ⟨g,hg,hga⟩ := FiniteScheme.exists_relativeExtension ha
  exact ⟨g,hg,congrArg (fun a : O.FiniteScheme B 1 => a.block ⟨0,by omega⟩) hga⟩

end FullScheme
end OrderedForest
end BoringMilliken
