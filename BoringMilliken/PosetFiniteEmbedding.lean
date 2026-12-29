import BoringMilliken.PosetSchemeProjection
import BoringMilliken.IntrinsicFiniteStrong
import BoringMilliken.PosetRamseyTransfer
import BoringMilliken.SchemeMilliken

/-! # Finite poset approximations and their Ramsey colour vectors
The finite embedding depends only on the projected carriers, and its
range is described exactly by their valid ternary endpoint pairs.
-/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

abbrev FiniteWords (N : Nat) := {w : AllAmalgamation // w.word.length < N}

abbrev FiniteBinaryScheme (N : Nat) :=
  binaryOrdered.FiniteScheme concreteBinaryModel.boringSystem N

namespace FiniteBinaryScheme

variable {N : Nat} (a : FiniteBinaryScheme N)

noncomputable abbrev fullExtension : BinaryScheme := a.extend

/-- The finite poset embedding attached to the actual finite scheme. -/
noncomputable def embedding : FiniteWords N ↪o AllAmalgamation :=
  a.fullExtension.finiteOrderEmbedding N

theorem embedding_word (w : FiniteWords N) :
    (a.embedding w).word = a.fullExtension.image w.1.word := rfl

theorem embedding_eq_of_carrier_eq (b : FiniteBinaryScheme N)
    (h : ∀ i, a.projectionCarrier i = b.projectionCarrier i) :
    a.embedding = b.embedding := by
  apply DFunLike.coe_injective
  funext w
  exact congrArg AllAmalgamation.mk
    (a.fullExtension.image_eq_of_initialPart_eq b.fullExtension h w.1.word w.2)

/-- The image of a finite poset embedding is precisely the words with
both endpoints in its finite projected strong product. -/
theorem embedding_range_iff (z : AllAmalgamation) :
    z ∈ Set.range a.embedding ↔
      (⟨z.word.map lower⟩ : WordNode Bit) ∈ a.projectionCarrier 0 ∧
      (⟨z.word.map upper⟩ : WordNode Bit) ∈ a.projectionCarrier 1 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [embedding_word]
    have h := a.fullExtension.image_endpoints_mem w.1.word
    exact ⟨(a.fullExtension.projection 0).sourceLevel_subset_initialPart w.2 h.1,
      (a.fullExtension.projection 1).sourceLevel_subset_initialPart w.2 h.2⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨hlc,n,hn,hll⟩ := hl
    obtain ⟨huc,m,hm,hul⟩ := hu
    have hnm : n = m := by
      apply a.fullExtension.levels_strict.injective
      change a.fullExtension.levels n = a.fullExtension.levels m
      change (binaryForest 0).level (⟨z.word.map lower⟩ : WordNode Bit) =
        a.fullExtension.levels n at hll
      change (binaryForest 1).level (⟨z.word.map upper⟩ : WordNode Bit) =
        a.fullExtension.levels m at hul
      rw [WordNode.ambient_level] at hll hul
      simpa using hll.symm.trans (by simpa using hul :
        ((⟨z.word.map lower⟩ : WordNode Bit).word.length) = a.fullExtension.levels m)
    subst m
    obtain ⟨w,hw⟩ := (a.fullExtension.image_range_iff z.word).2 ⟨n,⟨hlc,hll⟩,⟨huc,hul⟩⟩
    have hlen : w.length = n := by
      apply a.fullExtension.levels_strict.injective
      rw [← a.fullExtension.image_length w,hw]
      change (binaryForest 0).level (⟨z.word.map lower⟩ : WordNode Bit) =
        a.fullExtension.levels n at hll
      rw [WordNode.ambient_level] at hll
      simpa using hll
    exact ⟨⟨⟨w⟩,hlen ▸ hn⟩,congrArg AllAmalgamation.mk hw⟩

/-- All the words in a finite scheme contained in a larger scheme lie
in the latter's poset image. -/
theorem embedding_range_subset (f : BinaryScheme)
    (h : ∃ m, a.RangeSubscheme (f.approx m)) :
    Set.range a.embedding ⊆ Set.range f.orderEmbedding := by
  intro z hz
  obtain ⟨hl,hu⟩ := (a.embedding_range_iff z).1 hz
  obtain ⟨m,hm⟩ := h
  have hl' := FiniteScheme.projectionCarrier_subset hm 0 hl
  have hu' := FiniteScheme.projectionCarrier_subset hm 1 hu
  obtain ⟨n,hn⟩ := (f.projection 0).carrier_levels _ hl'
  have huLevel : (binaryForest 1).level (⟨z.word.map upper⟩ : WordNode Bit) = f.levels n := by
    change (binaryForest 0).level (⟨z.word.map lower⟩ : WordNode Bit) = f.levels n at hn
    rw [WordNode.ambient_level] at hn ⊢
    simpa using hn
  obtain ⟨w,hw⟩ := (f.image_range_iff z.word).2 ⟨n,⟨hl',hn⟩,⟨hu',huLevel⟩⟩
  exact ⟨⟨w⟩,congrArg AllAmalgamation.mk hw⟩

end FiniteBinaryScheme

/-- Every intrinsically specified finite boring strong product induces
a poset order embedding, not merely those given with full schemes. -/
theorem intrinsicFinite_embedding {N : Nat} (A : IntrinsicFiniteStrongProduct binaryForest N)
    (h : binaryOrdered.FinitePrefixBoring concreteBinaryModel.boringSystem A.realize N) :
    ∃ e : FiniteWords N ↪o AllAmalgamation, ∀ z : AllAmalgamation,
      z ∈ Set.range e ↔
        (⟨z.word.map lower⟩ : WordNode Bit) ∈ ⋃ k : Fin N, A.frontier 0 k ∧
        (⟨z.word.map upper⟩ : WordNode Bit) ∈ ⋃ k : Fin N, A.frontier 1 k := by
  obtain ⟨a,ha⟩ := A.boring_realized h
  refine ⟨FiniteBinaryScheme.embedding a,?_⟩
  intro z
  rw [FiniteBinaryScheme.embedding_range_iff,ha 0,ha 1]

/-- The order embedding of an arbitrary infinite boring strong product,
with the exact selected level length and endpoint representation. -/
theorem strongProduct_embedding
    (S : ∀ i, StrongSubtree (binaryForest i))
    (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hl : StrictMono L)
    (hS : binaryOrdered.BoringStrongProduct concreteBinaryModel.boringSystem S L hs hl) :
    ∃ e : AllAmalgamation ↪o AllAmalgamation,
      (∀ w : AllAmalgamation, (e w).word.length = L w.word.length ∧
        (⟨(e w).word.map lower⟩ : WordNode Bit) ∈ (S 0).sourceLevel w.word.length ∧
        (⟨(e w).word.map upper⟩ : WordNode Bit) ∈ (S 1).sourceLevel w.word.length) ∧
      (∀ z : AllAmalgamation, z ∈ Set.range e ↔ ∃ n,
        (⟨z.word.map lower⟩ : WordNode Bit) ∈ (S 0).sourceLevel n ∧
        (⟨z.word.map upper⟩ : WordNode Bit) ∈ (S 1).sourceLevel n) := by
  obtain ⟨f,hfL,hfS⟩ := FullScheme.projection_surjective S L hs hl hS
  let g : BinaryScheme := f
  refine ⟨g.orderEmbedding,?_,?_⟩
  · intro w
    change (g.image w.word).length = L w.word.length ∧ _
    have h := g.image_endpoints_mem w.word
    change g.projection = S at hfS
    rw [hfS] at h
    exact ⟨(g.image_length w.word).trans (congrFun hfL w.word.length),h⟩
  · intro z
    have hh := g.image_range_iff z.word
    change g.projection = S at hfS
    rw [hfS] at hh
    constructor
    · rintro ⟨w,rfl⟩
      exact hh.1 ⟨w.word,rfl⟩
    · intro hz
      obtain ⟨v,hv⟩ := hh.2 hz
      exact ⟨⟨v⟩,congrArg AllAmalgamation.mk hv⟩

/-- The finite source word poset is finite by its exact list/tuple
representation. -/
noncomputable def finiteWordsFintype (N : Nat) : Fintype (FiniteWords N) := by
  classical
  let encode : FiniteWords N → Σ n : Fin N, Fin n.val → Letter :=
    fun w => ⟨⟨w.1.word.length,w.2⟩,w.1.word.get⟩
  apply Fintype.ofInjective encode
  intro u v h
  have hw := congrArg (fun p : Σ n : Fin N, Fin n.val → Letter => List.ofFn p.2) h
  change List.ofFn u.1.word.get = List.ofFn v.1.word.get at hw
  simp only [List.ofFn_get] at hw
  exact Subtype.ext (congrArg AllAmalgamation.mk hw)

/-- The scheme Milliken theorem discharges the Ramsey-colour-vector
hypothesis of the abstract big Ramsey transfer. The sole remaining
application-specific hypothesis is the bounded geometric envelope cover
by finite subschemes. -/
theorem bigRamsey_of_schemeCover {A P : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder P] (N : Nat) (φ : P ↪o AllAmalgamation)
    (ψ : AllAmalgamation ↪o P) (initial : BinaryScheme)
    (cover : ∀ (g : BinaryScheme) (e : A ↪o AllAmalgamation),
      Set.range e ⊆ Set.range g.orderEmbedding →
        ∃ a : FiniteBinaryScheme N, (∃ m, a.RangeSubscheme (g.approx m)) ∧
          Set.range e ⊆ Set.range a.embedding) :
    BigRamseyDegreeLE A P (@Fintype.card (FiniteWords N) (finiteWordsFintype N) ^
      Fintype.card A) := by
  classical
  letI : Fintype (FiniteWords N) := finiteWordsFintype N
  refine bigRamsey_of_envelopes φ ψ
    (fun a : FiniteBinaryScheme N => a.embedding)
    (fun g : BinaryScheme => g.orderEmbedding)
    (fun g a => ∃ m, a.RangeSubscheme (g.approx m)) ?_ ?_
  · intro r χ
    letI : Fintype (A ↪o FiniteWords N) := finiteEmbeddings
    obtain ⟨g,_,c,hc⟩ := binaryOrdered.schemeMilliken concreteBinaryModel.boringSystem
      (by decide : 0 < 2) N χ initial
    exact ⟨g,c,hc⟩
  · intro g e he
    obtain ⟨a,ha,hr⟩ := cover g e he
    refine ⟨a,factorEmbedding e a.embedding hr,ha,?_⟩
    apply DFunLike.coe_injective
    funext x
    exact (factorEmbedding_apply e a.embedding hr x).symm

/-- The outstanding geometric lemma, phrased purely in the intrinsic
finite strong-product API: cover the finitely many endpoint pairs by a
boring product of bounded height inside the given scheme. -/
def HasGeometricEnvelopeCover (k N : Nat) : Prop :=
  ∀ (g : BinaryScheme) (w : Fin k → Word),
    ∃ V : IntrinsicFiniteStrongProduct binaryForest N,
      binaryOrdered.FinitePrefixBoring concreteBinaryModel.boringSystem V.realize N ∧
      (∀ i, (⋃ j : Fin N, V.frontier i j) ⊆ (g.projection i).carrier) ∧
      ∀ r : Fin k,
        (⟨(g.image (w r)).map lower⟩ : WordNode Bit) ∈ ⋃ j : Fin N, V.frontier 0 j ∧
        (⟨(g.image (w r)).map upper⟩ : WordNode Bit) ∈ ⋃ j : Fin N, V.frontier 1 j

/-- All other steps in the big Ramsey degree application, including
relative finite lifting and the Ramsey colour-vector argument, follow
from the intrinsic geometric cover. -/
theorem bigRamsey_of_geometricCover {A P : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder P] (N : Nat) (φ : P ↪o AllAmalgamation)
    (ψ : AllAmalgamation ↪o P) (initial : BinaryScheme)
    (cover : HasGeometricEnvelopeCover (Fintype.card A) N) :
    BigRamseyDegreeLE A P (@Fintype.card (FiniteWords N) (finiteWordsFintype N) ^
      Fintype.card A) := by
  classical
  apply bigRamsey_of_schemeCover N φ ψ initial
  intro g e he
  let equiv := Fintype.equivFin A
  have hex (r : Fin (Fintype.card A)) :
      ∃ w : AllAmalgamation, g.orderEmbedding w = e (equiv.symm r) :=
    he (Set.mem_range_self (equiv.symm r))
  let w (r : Fin (Fintype.card A)) : Word := (Classical.choose (hex r)).word
  have hw (r : Fin (Fintype.card A)) : g.image (w r) = (e (equiv.symm r)).word :=
    congrArg AllAmalgamation.word (Classical.choose_spec (hex r))
  obtain ⟨V,hV,hsub,hend⟩ := cover g w
  obtain ⟨a,ha,hcarrier⟩ := V.boring_relative_realized hV g hsub
  refine ⟨a,ha,?_⟩
  rintro z ⟨x,rfl⟩
  have h := hend (equiv x)
  rw [hw,Equiv.symm_apply_apply] at h
  apply (FiniteBinaryScheme.embedding_range_iff a _).2
  rw [hcarrier 0,hcarrier 1]
  exact h

end BoringMilliken.PosetWords
