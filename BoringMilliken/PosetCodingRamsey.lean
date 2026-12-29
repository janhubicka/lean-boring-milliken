import BoringMilliken.PosetCodingFactor
import BoringMilliken.PosetUniversal

/-! # The finite poset coding-tree Ramsey theorem

Color actual induced word embeddings, rather than the many possible full
scheme presentations. The factorization theorem and prefix coherence
allow the ordinary full-scheme Milliken theorem on retained levels.
-/
namespace BoringMilliken.PosetWords
open OrderedForest Milliken.GeneralTree

namespace FiniteBinaryScheme
variable {n : Nat} (a : FiniteBinaryScheme n)

/-- Range containment of induced finite word maps gives precisely the
carrier containment needed for relative projection. -/
theorem carrier_subset_of_embedding_range (f : BinaryScheme)
    (h : Set.range a.embedding ⊆ Set.range f.orderEmbedding) :
    ∀ i, a.projectionCarrier i ⊆ (f.projection i).carrier := by
  intro i z hz
  obtain ⟨hc,k,hk,hzlevel⟩ := hz
  obtain ⟨u,hu⟩ := BinaryScheme.node_endpoints_cover a.extend i z hc
  have hlen : u.length = k := by
    apply a.extend.levels_strict.injective
    have hl := BinaryScheme.image_length a.extend u
    have hw : z.word.length = (BinaryScheme.image a.extend u).length := by
      by_cases hi : i = 0
      · simp only [hi,ite_true] at hu
        have hh := congrArg (fun x : WordNode Bit => x.word.length) hu
        simpa using hh.symm
      · simp only [hi,ite_false] at hu
        have hh := congrArg (fun x : WordNode Bit => x.word.length) hu
        simpa using hh.symm
    change (binaryForest i).level z = a.extend.levels k at hzlevel
    have hz' : (binaryForest i).level z = z.word.length := WordNode.ambient_level _
    rw [hz'] at hzlevel
    exact hl.symm.trans (hw.symm.trans hzlevel)
  let v : FiniteWords n := ⟨⟨u⟩,hlen ▸ hk⟩
  obtain ⟨x,hx⟩ := h (Set.mem_range_self v)
  have he : f.image x.word = BinaryScheme.image a.extend u := congrArg AllAmalgamation.word hx
  have hm := f.image_endpoints_mem x.word
  rw [he] at hm
  by_cases hi : i = 0
  · simp only [hi,ite_true] at hu
    rw [hi,← hu]
    exact hm.1.1
  · have hi' : i = 1 := by fin_cases i <;> simp_all
    simp only [hi,ite_false] at hu
    rw [hi',← hu]
    exact hm.2.1

theorem exists_relative_with_embedding (f : BinaryScheme)
    (h : Set.range a.embedding ⊆ Set.range f.orderEmbedding) :
    ∃ b : FiniteBinaryScheme n, (∃ m, b.RangeSubscheme (f.approx m)) ∧ b.embedding = a.embedding := by
  obtain ⟨b,hb,hc⟩ := f.finiteRelativeProjection_surjective a.extend.projection a.extend.levels
    a.extend.projection_levels a.extend.levels_strict a.extend.projection_boring n (by decide)
    (a.carrier_subset_of_embedding_range f h)
  exact ⟨b,hb,FiniteBinaryScheme.embedding_eq_of_carrier_eq b a hc⟩

end FiniteBinaryScheme

namespace BinaryScheme
/-- The embedding represented by a finite prefix is the restriction of the
actual infinite word embedding. -/
theorem embedding_approx_word (f : BinaryScheme) {n : Nat} (u : FiniteWords n) :
    (FiniteBinaryScheme.embedding (f.approx n) u).word = f.image u.1.word :=
  BinaryScheme.image_eq_of_initialPart_eq (f.approx n).extend f
    (FullScheme.projection_initialPart_eq_of_prefix_eq (FullScheme.prefix_extend (f.approx n))) u.1.word u.2

end BinaryScheme

namespace DenseCoding
variable (C : DenseCoding)

def asCodingTree : CodingTree := ⟨C.coding,C.length_eq⟩

/-- A finite word embedding is represented by a boring scheme and sends
each distinguished source word to the distinguished target word at its
actual image length. This is a property of the map alone. -/
def CodingEmbedding (D : CodingTree) (n : Nat) :=
  {e : FiniteWords n ↪o AllAmalgamation //
    (∃ a : FiniteBinaryScheme n, a.embedding = e) ∧
    ∀ k (hk : k < n),
      let u : FiniteWords n := ⟨⟨D.coding k⟩,by rw [D.length_eq]; exact hk⟩
      (e u).word = C.coding (e u).word.length}

variable (D : CodingTree)

/-- A finite decorated embedding, independent of arbitrary extensions of
the source coding nodes and the compressed finite scheme. -/
noncomputable def finiteCodingLift {n : Nat}
    (a : C.compressedOrdered.FiniteScheme C.compressedBoring n) : C.CodingEmbedding D n := by
  let f := C.codingLift a.extend D
  refine ⟨FiniteBinaryScheme.embedding (f.approx n),⟨⟨f.approx n,rfl⟩,?_⟩⟩
  intro k hk u
  have he := BinaryScheme.embedding_approx_word f u
  rw [he, BinaryScheme.image_length f]
  change f.image (D.coding k) = C.coding (f.levels ((D.coding k).length))
  rw [D.length_eq]
  exact C.codingLift_coding a.extend D k

/-- Uniqueness restricted to the finite initial source levels. -/
theorem selection_prefix_unique {g : C.CompressedScheme} (w : C.BlockWords g) {n : Nat}
    (hw : ∀ k < n, w.lift.image (D.coding k) = C.coding (w.split k)) :
    w.lift.approx n = (C.codingLift g D).approx n := by
  have he (k : Nat) (hk : k < n) : w.word k = (C.selectedWords g D).word k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      exact ((w.coding_iff_nextWord D k).1 (hw k hk)).trans
        ((w.nextWord_eq_of_prefix D (C.selectedWords g D) k
          (fun j hj => ih j hj (hj.trans hk))).trans (C.selectedWords_next g D k).symm)
  apply FiniteScheme.ext_block
  funext k
  exact w.lift_block_eq (C.selectedWords g D) k (fun j hj => he j (hj.trans_lt k.isLt))

/-- The finite coding-embedding factorization of the manuscript. Every
actual coding-preserving word embedding in the image of the infinite
lift occurs as a finite lifted embedding of a relative compressed scheme. -/
theorem finiteCodingLift_factor {n : Nat} (g : C.CompressedScheme)
    (e : C.CodingEmbedding D n)
    (he : Set.range e.val ⊆ Set.range (C.codingLift g C.asCodingTree).orderEmbedding) :
    ∃ a : C.compressedOrdered.FiniteScheme C.compressedBoring n,
      (∃ m, a.RangeSubscheme (g.approx m)) ∧ C.finiteCodingLift D a = e := by
  let F := C.codingLift g C.asCodingTree
  obtain ⟨a,ha⟩ := e.property.1
  have hr : Set.range a.embedding ⊆ Set.range F.orderEmbedding := ha.symm ▸ he
  obtain ⟨b,hb,hbe⟩ := a.exists_relative_with_embedding F hr
  obtain ⟨m,hm⟩ := hb
  obtain ⟨f,hf,hfb⟩ := FiniteScheme.exists_relativeExtension hm
  obtain ⟨h,v,hh,hfv⟩ := (C.selectedWords g C.asCodingTree).exists_relativeLift f hf
  have hmap : FiniteBinaryScheme.embedding (f.approx n) = e.val := by rw [hfb,hbe,ha]
  have hc k (hk : k < n) : v.lift.image (D.coding k) = C.coding (v.split k) := by
    let u : FiniteWords n := ⟨⟨D.coding k⟩,by rw [D.length_eq]; exact hk⟩
    have h' := e.property.2 k hk
    change (e.val u).word = C.coding (e.val u).word.length at h'
    rw [← hmap,BinaryScheme.embedding_approx_word f, BinaryScheme.image_length f, D.length_eq,hfv,v.lift_levels] at h'
    exact h'
  have hv := C.selection_prefix_unique D v hc
  let A := h.approx n
  have hcoh := C.codingLift_prefix A.extend h D D (FullScheme.prefix_extend A) (fun _ _ => rfl)
  have hAe : (C.finiteCodingLift D A).val = FiniteBinaryScheme.embedding (f.approx n) := by
    change FiniteBinaryScheme.embedding ((C.codingLift A.extend D).approx n) = FiniteBinaryScheme.embedding (f.approx n)
    rw [hcoh,← hv,hfv]
  exact ⟨A,(FullScheme.prefix_rangeSubscheme_iff.mp hh) n,Subtype.ext (hAe.trans hmap)⟩

/-- Poset coding-tree Ramsey theorem, for every finite source height and
every coloring of the actual finite coding-preserving word maps. -/
theorem codingTreeRamsey {κ : Type} [Fintype κ] (n : Nat)
    (χ : C.CodingEmbedding D n → κ) :
    ∃ F : BinaryScheme,
      (∀ k, F.image (C.coding k) = C.coding (F.levels k)) ∧
      ∃ c : κ, ∀ e : C.CodingEmbedding D n,
        Set.range e.val ⊆ Set.range F.orderEmbedding → χ e = c := by
  let initial : C.CompressedScheme :=
    (FiniteScheme.empty : C.compressedOrdered.FiniteScheme C.compressedBoring 0).extend
  obtain ⟨g,_,c,hc⟩ := C.compressedOrdered.schemeMilliken C.compressedBoring (by decide : 0 < 2)
    n (fun a => χ (C.finiteCodingLift D a)) initial
  refine ⟨C.codingLift g C.asCodingTree,C.codingLift_coding g C.asCodingTree,c,?_⟩
  intro e he
  obtain ⟨a,ha,heq⟩ := C.finiteCodingLift_factor D g e he
  exact (congrArg χ heq).symm.trans (hc a ha)


/-- A finite input has one coding word per level and no extra data. -/
structure FiniteCodingTree (n : Nat) where
  coding : Fin n → Word
  length_eq : ∀ i, (coding i).length = i.val

namespace FiniteCodingTree
variable {n : Nat} (A : FiniteCodingTree n)

def extend : CodingTree where
  coding k := if hk : k < n then A.coding ⟨k,hk⟩ else List.replicate k L
  length_eq k := by
    by_cases hk : k < n
    · rw [dite_eq_left hk]
      exact A.length_eq _
    · rw [dite_eq_right hk,List.length_replicate]

theorem extend_agrees (k : Fin n) : A.extend.coding k = A.coding k :=
  dite_eq_left k.isLt

end FiniteCodingTree

/-- The literal finite-source formulation; the auxiliary infinite coding
tree is arbitrary past the last source level. -/
theorem finiteCodingTreeRamsey {n : Nat} (A : FiniteCodingTree n)
    {κ : Type} [Fintype κ] (χ : C.CodingEmbedding A.extend n → κ) :
    ∃ F : BinaryScheme,
      (∀ k, F.image (C.coding k) = C.coding (F.levels k)) ∧
      ∃ c : κ, ∀ e : C.CodingEmbedding A.extend n,
        Set.range e.val ⊆ Set.range F.orderEmbedding → χ e = c :=
  C.codingTreeRamsey A.extend n χ

/-- The coding tree that contains the explicit enumeration embedding on
even positive levels. Density of this source tree is not needed. -/
noncomputable def universalSource {P : Type} [PartialOrder P] (p : Nat ≃ P) : CodingTree where
  coding k := if 0 < k ∧ k % 2 = 0 then encode p (k/2-1) else List.replicate k L
  length_eq k := by
    by_cases h : 0 < k ∧ k % 2 = 0
    · rw [ite_eq_left h,encode_length]
      omega
    · rw [ite_eq_right h,List.length_replicate]

theorem universalSource_agrees {P : Type} [PartialOrder P] (p : Nat ≃ P) (i : Nat) :
    (universalSource p).coding (2*i+2) = encode p i := by
  change (if 0 < 2*i+2 ∧ (2*i+2)%2 = 0 then encode p ((2*i+2)/2-1) else List.replicate (2*i+2) L) = encode p i
  rw [ite_eq_left (show 0 < 2*i+2 ∧ (2*i+2)%2 = 0 by omega)]
  have he : (2*i+2)/2-1 = i := by omega
  rw [he]

/-- Every dense coding tree contains a copy of every countably infinite
partial order, on its coding nodes alone. -/
theorem codingNodes_universal {P : Type} [PartialOrder P] (p : Nat ≃ P) :
    ∃ e : P ↪o AllAmalgamation, ∀ x, ∃ k, (e x).word = C.coding k := by
  let g : C.CompressedScheme :=
    (FiniteScheme.empty : C.compressedOrdered.FiniteScheme C.compressedBoring 0).extend
  let f := C.codingLift g (universalSource p)
  refine ⟨(universalEmbedding p).trans f.orderEmbedding,?_⟩
  intro x
  let i := p.symm x
  refine ⟨f.levels (2*i+2),?_⟩
  change f.image (encode p i) = C.coding (f.levels (2*i+2))
  rw [← universalSource_agrees p i]
  exact C.codingLift_coding g (universalSource p) (2*i+2)

end DenseCoding
end BoringMilliken.PosetWords
