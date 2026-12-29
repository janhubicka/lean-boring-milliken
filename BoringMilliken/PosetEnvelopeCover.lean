import BoringMilliken.PosetEnvelopeTrace
import BoringMilliken.PosetUniversal
import Mathlib.Logic.Equiv.List

/-! # Bounded geometric envelopes for the poset application

Compress the actual containing scheme by the marked-level schedule.
At an omitted split repeat the first equal column in the appropriate
ambient coordinate, so both prescribed binary endpoint routes survive.
-/
namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

namespace Envelope

variable {k : Nat} (w : Fin k → Word) (m : Nat)

/-- Each skipped column is traversed by all prescribed endpoint routes
that continue beyond it. The bit function may be either endpoint map. -/
theorem choices_route_step (f : BinaryScheme) (r : Fin k) (i : Fin 2)
    (label : Letter → Bit) (j : Nat) (hj : j < m) (hs : j ∉ marks w m)
    (hword : j < (w r).length) :
    (f.boundaryAbsolute j).image
      ((choices w m f j).image (f.routeIndex i (fun t => label (letter (w r) t)) j)) =
        f.routeIndex i (fun t => label (letter (w r) t)) (j+1) := by
  let u := fun t => label (letter (w r) t)
  let a := repeatIndex w m j hj hs
  have ha : a < j := (repeatIndex_spec w m j hj hs).2.1
  let coord : Fin (f.levels j) := ⟨f.levels a,f.levels_strict ha⟩
  have hb : (f.routeNode i u j).bits coord = u j := by
    have hc := f.routeNode_readBit i u ha
    have hd := congrArg label ((repeatIndex_spec w m j hj hs).2.2 r hword)
    rw [← readBit_eq (f.routeNode i u j) coord]
    exact hc.trans hd
  apply f.routeIndex_step i u j
  rw [choices_eq_repeat w m f j hj hs]
  have h := concreteBinaryModel.bitChoice_image (fun x => x.bits coord)
    (fun _ _ h => h.2 coord) (f.routeIndex i u j)
  change BinaryNode.enum _ ((f.repeatChoice j coord).image (f.routeIndex i u j)) =
    (BinaryNode.enum _ (f.routeIndex i u j)).append ((BinaryNode.enum _ (f.routeIndex i u j)).bits coord) at h
  have he : BinaryNode.enum _ (f.routeIndex i u j) = f.routeNode i u j :=
    (BinaryNode.enum _).apply_symm_apply _
  rw [he,hb] at h
  exact h

/-- The selected compressed scheme used for the finite envelope. -/
noncomputable def compressed (f : BinaryScheme) : BinaryScheme :=
  f.compress (choices w m f) (schedule w m) (schedule_strict w m) (schedule_zero w m)

theorem compressed_refines (f : BinaryScheme) : (compressed w m f).RangeSubscheme f :=
  f.compress_rangeSubscheme _ _ _ _

/-- All terminal endpoint nodes belong to the compressed initial part
of the common bounded height. No restriction is needed on k, including
the empty family. -/
theorem compressed_route_mem (f : BinaryScheme) (r : Fin k)
    (hm : (w r).length ≤ m) (i : Fin 2) (label : Letter → Bit) :
    (f.routeNode i (fun t => label (letter (w r) t)) (w r).length).asWord ∈
      ((compressed w m f).projection i).initialPart (1+k+4^k) := by
  let u := fun t => label (letter (w r) t)
  obtain ⟨n,hn,he⟩ := schedule_terminal w m r
  let μ := schedule w m
  have ht := f.compress_trace_mem (choices w m f) μ (schedule_strict w m) (schedule_zero w m)
    n (f.routeIndex i u)
    (fun j _ => f.routeIndex_in_range i u j)
    (fun j hj => f.routeIndex_ancestor i u hj)
    (by
      intro j hj hs
      have hs' : j ∉ marks w m := by
        intro h
        obtain ⟨l,_,hl⟩ := schedule_marked w m h
        exact hs ⟨l,hl⟩
      have hj' : j < (w r).length := by exact hj.trans_eq he
      exact choices_route_step w m f r i label j (hj'.trans_le hm) hs' hj')
  change let z := binaryOrdered.enum (f.levels (μ n)) (f.routeIndex i u (μ n))
    z.2.1 ∈ ((compressed w m f).projection z.1).sourceLevel n at ht
  dsimp only at ht
  rw [f.routeIndex_enum] at ht
  change (f.routeNode i u (μ n)).asWord ∈
    ((compressed w m f).projection (f.routeNode i u (μ n)).tree).sourceLevel n at ht
  rw [f.routeNode_tree] at ht
  have he' : μ n = (w r).length := he
  have hnode := congrArg (fun j => (f.routeNode i u j).asWord) he'
  exact ((compressed w m f).projection i).sourceLevel_subset_initialPart hn (hnode ▸ ht)

/-- Both genuine endpoint nodes of each prescribed word are retained. -/
theorem compressed_endpoints_mem (f : BinaryScheme) (r : Fin k) (hm : (w r).length ≤ m) :
    (⟨(f.image (w r)).map lower⟩ : WordNode Bit) ∈
        ((compressed w m f).projection 0).initialPart (1+k+4^k) ∧
    (⟨(f.image (w r)).map upper⟩ : WordNode Bit) ∈
        ((compressed w m f).projection 1).initialPart (1+k+4^k) := by
  obtain ⟨hl,hu⟩ := f.image_route_endpoints (w r)
  rw [hl,hu]
  exact ⟨compressed_route_mem w m f r hm 0 lower, compressed_route_mem w m f r hm 1 upper⟩

/-- The bounded envelope lemma in the actual finite scheme representation,
with exactly the manuscript's height bound, inside any original scheme. -/
theorem boundedEnvelope (f : BinaryScheme) :
    ∃ a : FiniteBinaryScheme (1+k+4^k), (∃ h, a.RangeSubscheme (f.approx h)) ∧
      ∀ r : Fin k, ⟨f.image (w r)⟩ ∈ Set.range a.embedding := by
  classical
  let m := (Finset.univ : Finset (Fin k)).sup (fun r => (w r).length)
  let N := 1+k+4^k
  let g := compressed w m f
  let a : FiniteBinaryScheme N := g.approx N
  refine ⟨a,(FullScheme.prefix_rangeSubscheme_iff.mp (compressed_refines w m f)) N,?_⟩
  intro r
  apply (FiniteBinaryScheme.embedding_range_iff a _).2
  rw [FiniteScheme.projectionCarrier_approx,FiniteScheme.projectionCarrier_approx]
  have hm : (w r).length ≤ m := Finset.le_sup (f := fun r => (w r).length) (Finset.mem_univ r)
  exact compressed_endpoints_mem w m f r hm

end Envelope

/-- The universal all-amalgamation poset, and any partial order mutually
embeddable with it, has finite big Ramsey degrees. The geometric envelope
hypothesis is discharged by the explicit bounded compression. -/
theorem bigRamsey_poset {A P : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder P] (φ : P ↪o AllAmalgamation) (ψ : AllAmalgamation ↪o P) :
    BigRamseyDegreeLE A P
      (@Fintype.card (FiniteWords (1+Fintype.card A+4^(Fintype.card A)))
        (finiteWordsFintype _) ^ Fintype.card A) := by
  classical
  let initial : BinaryScheme := (FiniteScheme.empty : FiniteBinaryScheme 0).extend
  apply bigRamsey_of_schemeCover _ φ ψ initial
  intro g e he
  let equiv := Fintype.equivFin A
  have hex (r : Fin (Fintype.card A)) :
      ∃ w : AllAmalgamation, g.orderEmbedding w = e (equiv.symm r) :=
    he (Set.mem_range_self (equiv.symm r))
  let w (r : Fin (Fintype.card A)) : Word := (Classical.choose (hex r)).word
  have hw (r : Fin (Fintype.card A)) : g.image (w r) = (e (equiv.symm r)).word :=
    congrArg AllAmalgamation.word (Classical.choose_spec (hex r))
  obtain ⟨a,ha,hcover⟩ := Envelope.boundedEnvelope w g
  refine ⟨a,ha,?_⟩
  rintro z ⟨x,rfl⟩
  have h := hcover (equiv x)
  rw [hw,Equiv.symm_apply_apply] at h
  exact h

/-- Unconditional finite big Ramsey degrees of the regular
all-amalgamation poset itself. -/
theorem bigRamsey_allAmalgamation {A : Type*} [PartialOrder A] [Fintype A] :
    BigRamseyDegreeLE A AllAmalgamation
      (@Fintype.card (FiniteWords (1+Fintype.card A+4^(Fintype.card A)))
        (finiteWordsFintype _) ^ Fintype.card A) :=
  by
    let e : AllAmalgamation ↪o AllAmalgamation :=
      { toFun := id, inj' := fun _ _ h => h, map_rel_iff' := Iff.rfl }
    exact bigRamsey_poset e e

/-- The universal homogeneous countable partial order is an immediate
instance: its universality supplies the embedding of the countable
word poset, and its own enumeration supplies the reverse embedding.
No additional homogeneity hypothesis is used. -/
theorem bigRamsey_countableUniversal {A P : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder P] (enumeration : Nat ≃ P) (universal : AllAmalgamation ↪o P) :
    BigRamseyDegreeLE A P
      (@Fintype.card (FiniteWords (1+Fintype.card A+4^(Fintype.card A)))
        (finiteWordsFintype _) ^ Fintype.card A) :=
  bigRamsey_poset (universalEmbedding enumeration) universal

/-- The word poset is countable, using Mathlib's countability of lists. -/
theorem allAmalgamation_countable : Countable AllAmalgamation :=
  Function.Injective.countable (f := AllAmalgamation.word) (by
    intro x y h
    cases x; cases y
    exact congrArg AllAmalgamation.mk h)

/-- Every countably infinite universal partial order has finite big
Ramsey degrees, in particular the universal homogeneous partial order.
The universality assumption is stated for arbitrary countable partial
orders, rather than supplying a special word-poset embedding. -/
theorem bigRamsey_universal {A P : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder P] (enumeration : Nat ≃ P)
    (universal : ∀ (Q : Type) [PartialOrder Q] [Countable Q], Nonempty (Q ↪o P)) :
    BigRamseyDegreeLE A P
      (@Fintype.card (FiniteWords (1+Fintype.card A+4^(Fintype.card A)))
        (finiteWordsFintype _) ^ Fintype.card A) := by
  let _ : Countable AllAmalgamation := allAmalgamation_countable
  obtain ⟨ψ⟩ := universal AllAmalgamation
  exact bigRamsey_countableUniversal enumeration ψ

end BoringMilliken.PosetWords
