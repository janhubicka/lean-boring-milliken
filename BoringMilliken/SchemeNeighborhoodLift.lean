import BoringMilliken.FiniteRelativeProjection
import Milliken.GeneralTree.Coherence

/-! # Exact image of a prescribed scheme neighbourhood

A projection determines the selected nodes, but need not determine the
full maps away from those nodes. Two schemes with the same projected
prefix and the same subsequent blocks have the same projection. Thus a
relative lift can be spliced onto any prescribed compatible full prefix.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

/-- Equality of finite projected carriers entails equality of each of
their selected source levels, using the intrinsic maximal-level
characterization from the Milliken library. -/
theorem projection_sourceLevel_eq_of_initialPart_eq
    {f g : O.FullScheme B} {n : Nat}
    (h : ∀ i, (f.projection i).initialPart n = (g.projection i).initialPart n)
    (i : Fin d) {j : Nat} (hj : j<n) :
    (f.projection i).sourceLevel j = (g.projection i).sourceLevel j := by
  have he : r n (f.projection i) = r n (g.projection i) :=
    FiniteApprox.ext_carrier (h i)
  have he' := r_coherent_le (f.projection i) (g.projection i) n he (j+1) (by omega)
  exact (maxLevel_r_succ (f.projection i) j).symm.trans
    ((congrArg maxLevel he').trans (maxLevel_r_succ (g.projection i) j))

/-- The selected levels of agreeing finite projected prefixes coincide. -/
theorem levels_eq_of_projection_initialPart_eq
    {f g : O.FullScheme B} {n : Nat} (hd : 0<d)
    (h : ∀ i, (f.projection i).initialPart n = (g.projection i).initialPart n)
    {j : Nat} (hj : j<n) : f.levels j = g.levels j := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨x,hx⟩ := (f.projection i).sourceLevel_nonempty j
  have hy : x ∈ (g.projection i).sourceLevel j :=
    projection_sourceLevel_eq_of_initialPart_eq h i hj ▸ hx
  exact hx.2.symm.trans hy.2

/-- Equality of the projected prefix and of the subsequent whole blocks
suffices for equality of the projected carriers. The proof uses the
earlier-range characterization, not equality of off-carrier prefix maps. -/
theorem projection_subset_of_matching_projected_prefix_tail
    {f g : O.FullScheme B} {n : Nat}
    (h : ∀ i, (f.projection i).initialPart n = (g.projection i).initialPart n)
    (ht : ∀ k, n≤k → f.block k = g.block k) (i : Fin d) :
    (f.projection i).carrier ⊆ (g.projection i).carrier := by
  intro x hx
  obtain ⟨k,hk⟩ := (f.projection i).carrier_levels x hx
  by_cases hn : k<n
  · have hm : x ∈ (g.projection i).initialPart n := (h i) ▸
      (show x ∈ (f.projection i).initialPart n from ⟨hx,k,hn,hk⟩)
    exact (g.projection i).initialPart_subset n hm
  · have he : f.levels k = g.levels k := congrArg ExtensionBlock.finish (ht k (by omega))
    let z : T.Level (g.levels k) := ⟨i,⟨x,hk.trans he⟩⟩
    have hz := g.projection_of_earlier_ranges k z (by
      intro j hj
      by_cases hjn : j<n
      · obtain ⟨y,hy,hyx⟩ := (f.projection i).exists_sourceLevel_ancestor hj
          (show x ∈ (f.projection i).sourceLevel k from ⟨hx,hk⟩)
        have hy' : y ∈ (g.projection i).sourceLevel j :=
          projection_sourceLevel_eq_of_initialPart_eq h i hjn ▸ hy
        obtain ⟨a,ha⟩ := g.projection_node_in_range j i y hy'
        refine ⟨a,?_⟩
        rw [ha,Equiv.apply_symm_apply]
        exact ⟨rfl,hyx⟩
      · obtain ⟨a,ha⟩ := f.projection_ancestor_in_range j k hj i x ⟨hx,hk⟩
        have hA : ∃ a : Fin (O.width (f.block j).source),
            T.Ancestor (O.enum (f.block j).finish ((f.block j).map.image a)) z :=
          ⟨a,ha.1,ha.2⟩
        rw [ht j (by omega)] at hA
        exact hA)
    exact hz.1

theorem projection_eq_of_matching_projected_prefix_tail
    {f g : O.FullScheme B} {n : Nat}
    (h : ∀ i, (f.projection i).initialPart n = (g.projection i).initialPart n)
    (ht : ∀ k, n≤k → f.block k = g.block k) :
    f.projection = g.projection := by
  funext i
  apply StrongSubtree.ext_carrier
  exact Set.Subset.antisymm
    (projection_subset_of_matching_projected_prefix_tail h ht i)
    (projection_subset_of_matching_projected_prefix_tail (fun i => (h i).symm)
      (fun k hk => (ht k hk).symm) i)

/-- Any contained boring strong product with the specified finite
projected prefix lifts with exactly the specified full finite scheme. -/
theorem relativeProjection_surjective_with_prefix
    (f : O.FullScheme B) {n m : Nat} (a : O.FiniteScheme B n)
    (ha : a.RangeSubscheme (f.approx m))
    (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl) (hd : 0<d)
    (hsub : ∀ i, (S i).carrier ⊆ (f.projection i).carrier)
    (hp : ∀ i, a.projectionCarrier i = (S i).initialPart n) :
    ∃ c : O.FullScheme B, c.RangeSubscheme f ∧ c.approx n = a ∧ c.projection = S := by
  obtain ⟨g,hg,hgL,hgS⟩ :=
    f.relativeProjection_surjective S L hs hl hS hsub hd
  have hprefix : ∀ i, (a.extend.projection i).initialPart n =
      (g.projection i).initialPart n := by
    intro i
    rw [hgS]
    exact hp i
  have hc : a.cut = (g.block n).source := by
    cases n with
    | zero => rw [a.cut_zero,g.source_zero]
    | succ n =>
      rw [a.cut_succ,g.consecutive]
      have he := levels_eq_of_projection_initialPart_eq hd hprefix (Nat.lt_succ_self n)
      have hlev := a.extend_levels ⟨n,Nat.lt_succ_self n⟩
      change a.extend.levels n = (a.block ⟨n,Nat.lt_succ_self n⟩).finish at hlev
      rw [← hlev,he]
      rfl
  let c := g.splice a n hc
  have hca : c.approx n = a := g.splice_prefix a n hc
  refine ⟨c,splice_rangeSubscheme hc ha hg,hca,?_⟩
  rw [← hgS]
  apply projection_eq_of_matching_projected_prefix_tail (n:=n)
  · intro i
    rw [← a.projectionCarrier_eq_of_extension c hca,hgS]
    exact hp i
  · intro k hk
    have h := g.splice_block_tail a n hc (k-n)
    simpa only [show n+(k-n)=k by omega] using h

/-- Exact projected basic neighbourhood, in carrier form. The nonempty
hypothesis is represented by comparison to a finite ambient prefix. -/
theorem projection_neighborhood_iff
    (f : O.FullScheme B) {n m : Nat} (a : O.FiniteScheme B n)
    (ha : a.RangeSubscheme (f.approx m))
    (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
    (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : O.BoringStrongProduct B S L hs hl) (hd : 0<d) :
    (∃ c : O.FullScheme B, c.RangeSubscheme f ∧ c.approx n = a ∧ c.projection = S) ↔
      (∀ i, (S i).carrier ⊆ (f.projection i).carrier) ∧
      (∀ i, a.projectionCarrier i = (S i).initialPart n) := by
  constructor
  · rintro ⟨c,hc,hca,rfl⟩
    exact ⟨projection_mono hc,fun i => a.projectionCarrier_eq_of_extension c hca i⟩
  · rintro ⟨hsub,hp⟩
    exact f.relativeProjection_surjective_with_prefix a ha S L hs hl hS hd hsub hp

end FullScheme
end OrderedForest
end BoringMilliken
