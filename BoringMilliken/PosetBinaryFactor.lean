import BoringMilliken.PosetBinaryComposition
import BoringMilliken.StrongProductFactor
import BoringMilliken.PosetCodingRamsey

/-! # Exact factorization of ternary word maps
Carrier containment suffices; no additional thinning is necessary.
-/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

namespace BinaryScheme
variable (f h : BinaryScheme)

private theorem factorNode_exists
    (hs : ∀ i, (h.projection i).carrier ⊆ (f.projection i).carrier)
    (K : Nat → Nat) (he : h.levels = f.levels ∘ K)
    (n : Nat) (x : BinaryNode n) :
    ∃ y : BinaryNode (K n), y.tree = x.tree ∧
      (f.nodeImage (K n) y).asWord = (h.nodeImage n x).asWord := by
  apply f.nodeImage_surjective
  refine ⟨hs x.tree (h.nodeImage_mem n x).1,?_⟩
  rw [WordNode.ambient_level,asWord_length]
  exact congrFun he n

private noncomputable def factorNode
    (hs : ∀ i, (h.projection i).carrier ⊆ (f.projection i).carrier)
    (K : Nat → Nat) (he : h.levels = f.levels ∘ K)
    (n : Nat) (x : BinaryNode n) : BinaryNode (K n) :=
  Classical.choose (factorNode_exists f h hs K he n x)

private theorem factorNode_spec
    (hs : ∀ i, (h.projection i).carrier ⊆ (f.projection i).carrier)
    (K : Nat → Nat) (he : h.levels = f.levels ∘ K)
    (n : Nat) (x : BinaryNode n) :
    (factorNode f h hs K he n x).tree = x.tree ∧
      (f.nodeImage (K n) (factorNode f h hs K he n x)).asWord = (h.nodeImage n x).asWord :=
  Classical.choose_spec (factorNode_exists f h hs K he n x)

private noncomputable def factorIntrinsic
    (hs : ∀ i, (h.projection i).carrier ⊆ (f.projection i).carrier)
    (K : Nat → Nat) (hK : StrictMono K) (he : h.levels = f.levels ∘ K) :
    BinaryStrongEmbedding where
  levels := K
  strictLevels := hK
  node := factorNode f h hs K he
  node_tree n x := (factorNode_spec f h hs K he n x).1
  node_star n x y := by
    let N := factorNode f h hs K he
    have H (z : BinaryNode n) :
        f.nodeImage (K n) (N n z) = castNode (congrFun he n) (h.nodeImage n z) := by
      apply asWord_injective_with_tree
      · rw [f.nodeImage_tree,castNode_tree,h.nodeImage_tree]
        exact (factorNode_spec f h hs K he n z).1
      · rw [asWord_cast]
        exact (factorNode_spec f h hs K he n z).2
    change StarLE (N n x) (N n y) ↔ _
    rw [← f.nodeImage_star_iff (K n), H x,H y,castNode_star,h.nodeImage_star_iff]
  split_prefix n x b := by
    apply (BinaryStrongEmbedding.ofScheme f).split_prefix_reflect
    · exact (factorNode_spec f h hs K he n x).1.trans
        (factorNode_spec f h hs K he (n+1) (x.append b)).1.symm
    · change (f.nodeImage (K n) (factorNode f h hs K he n x)).asWord.append b ≤
        (f.nodeImage (K (n+1)) (factorNode f h hs K he (n+1) (x.append b))).asWord
      rw [(factorNode_spec f h hs K he n x).2,
          (factorNode_spec f h hs K he (n+1) (x.append b)).2]
      exact h.nodeImage_append_above x b

/-- A contained binary strong product is exactly a composition on its
selected node maps. -/
theorem exists_compose_node_word
    (hs : ∀ i, (h.projection i).carrier ⊆ (f.projection i).carrier) :
    ∃ g : BinaryScheme, h.levels = f.levels ∘ g.levels ∧
      ∀ n (x : BinaryNode n),
        (h.nodeImage n x).asWord = (f.nodeImage (g.levels n) (g.nodeImage n x)).asWord := by
  obtain ⟨K,hK,he⟩ := StrongComposition.exists_levelFactor (f.projection 0)
    (h.projection 0) (hs 0)
  rw [f.projection_levels,h.projection_levels] at he
  let J := factorIntrinsic f h hs K hK he
  let g := J.realize
  refine ⟨g,by rw [J.realize_levels]; exact he,?_⟩
  intro n x
  have H := J.realize_node_word n x
  have ht := (g.nodeImage_tree n x).trans (J.node_tree n x).symm
  have hh := heq_of_asWord_tree ht H
  have e : g.levels n = K n := congrFun J.realize_levels n
  have aux {a b : Nat} (ha : a = b) {u : BinaryNode a} {v : BinaryNode b}
      (hv : HEq u v) : (f.nodeImage a u).asWord = (f.nodeImage b v).asWord := by
    subst b
    cases hv
    rfl
  exact ((factorNode_spec f h hs K he n x).2.symm).trans (aux e hh).symm

/-- The factorization is on the word maps themselves and is equivalent to
containment of their ranges. -/
theorem image_range_subset_iff_exists_compose :
    Set.range h.image ⊆ Set.range f.image ↔
      ∃ g : BinaryScheme, h.image = f.image ∘ g.image := by
  constructor
  · intro hs
    obtain ⟨g,_,hg⟩ := exists_compose_node_word f h ((f.image_range_subset_iff h).1 hs)
    refine ⟨g,funext fun w => ?_⟩
    change h.image w = f.image (g.image w)
    rw [← f.compose_image g w]
    have h₁ := h.wordImage_endpoints w
    have h₂ := (f.compose g).wordImage_endpoints w
    exact word_eq_of_maps
      (congrArg WordNode.word (h₁.1.trans ((hg _ _).trans ((f.compose_node_word g _ _).symm.trans h₂.1.symm))))
      (congrArg WordNode.word (h₁.2.trans ((hg _ _).trans ((f.compose_node_word g _ _).symm.trans h₂.2.symm))))
  · rintro ⟨g,hg⟩ z ⟨w,rfl⟩
    exact ⟨g.image w,(congrFun hg w).symm⟩

/-- A finite word map is the restriction of the composed infinite map. -/
theorem compose_finiteEmbedding {N : Nat} (a : FiniteBinaryScheme N) (u : FiniteWords N) :
    FiniteBinaryScheme.embedding ((f.compose a.extend).approx N) u = f.orderEmbedding (a.embedding u) := by
  apply congrArg AllAmalgamation.mk
  exact (embedding_approx_word (f.compose a.extend) u).trans (compose_image f a.extend u.1.word)

/-- The factor on word maps is unique, even when full schemes realizing it
differ on unused nodes. -/
theorem factor_image_unique (g k : BinaryScheme)
    (he : f.image ∘ g.image = f.image ∘ k.image) : g.image = k.image := by
  funext w
  exact f.boringWordMap.image_injective (congrFun he w)

end BinaryScheme

namespace FiniteBinaryScheme
variable {N : Nat} (a : FiniteBinaryScheme N) (f : BinaryScheme)

/-- Every finite boring word map contained in an infinite one factors
through it by a finite boring word map of the same height. -/
theorem embedding_range_subset_iff_exists_compose :
    Set.range a.embedding ⊆ Set.range f.orderEmbedding ↔
      ∃ b : FiniteBinaryScheme N, ∀ u : FiniteWords N,
        a.embedding u = f.orderEmbedding (b.embedding u) := by
  constructor
  · intro hs
    obtain ⟨b,⟨m,hm⟩,hb⟩ := a.exists_relative_with_embedding f hs
    obtain ⟨h,hh,hha⟩ := FiniteScheme.exists_relativeExtension hm
    have hc : Set.range (BinaryScheme.image h) ⊆ Set.range f.image :=
      (f.image_range_subset_iff h).2 (fun i => FullScheme.projection_mono hh i)
    obtain ⟨g,hg⟩ := (f.image_range_subset_iff_exists_compose h).1 hc
    refine ⟨g.approx N,fun u => ?_⟩
    rw [← hb,← hha]
    apply congrArg AllAmalgamation.mk
    exact (BinaryScheme.embedding_approx_word h u).trans ((congrFun hg u.1.word).trans
      (congrArg f.image (g.embedding_approx_word u)).symm)
  · rintro ⟨b,hb⟩ z ⟨u,rfl⟩
    exact ⟨b.embedding u,(hb u).symm⟩

end FiniteBinaryScheme

end BoringMilliken.PosetWords
