import BoringMilliken.PosetBinaryRealization

/-! # Composition of binary schemes on their selected carriers -/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

namespace BinaryStrongEmbedding
variable (J : BinaryStrongEmbedding)

private theorem prefix_length {u v : WordNode Bit} (h : u ≤ v) :
    u.word.length ≤ v.word.length := ((WordNode.le_iff_prefix _ _).1 h).length_le

private theorem prefix_of_prefix {u v w : WordNode Bit} (hu : u ≤ w) (hv : v ≤ w)
    (hl : u.word.length ≤ v.word.length) : u ≤ v :=
  (WordNode.le_iff_prefix _ _).2 (List.prefix_of_prefix_length_le hu hv hl)

private theorem prefix_append (u : WordNode Bit) (b : Bit) : u ≤ u.append b :=
  (WordNode.le_iff_prefix _ _).2 (List.prefix_append _ _)

private theorem prefix_eq {u v : WordNode Bit} (h : u ≤ v)
    (hl : u.word.length = v.word.length) : u = v := by
  cases u; cases v
  exact congrArg WordNode.mk (((WordNode.le_iff_prefix _ _).1 h).eq_of_length hl)

theorem node_prefix_mono {n m : Nat} (x : BinaryNode n) (y : BinaryNode m)
    (ht : x.tree = y.tree) (h : x.asWord ≤ y.asWord) :
    (J.node n x).asWord ≤ (J.node m y).asWord := by
  have hn := prefix_length h
  rw [asWord_length,asWord_length] at hn
  induction m generalizing n with
  | zero =>
    have e : n = 0 := by omega
    subst n
    have e := asWord_injective_with_tree ht (prefix_eq h (by simp only [asWord_length]))
    subst y
    exact le_rfl
  | succ m ih =>
    by_cases hn' : n = m+1
    · subst n
      have e := asWord_injective_with_tree ht (prefix_eq h (by simp only [asWord_length]))
      subst y
      exact le_rfl
    · obtain ⟨⟨z,b⟩,rfl⟩ := (splitEquiv m).surjective y
      change x.asWord ≤ (z.append b).asWord at h
      rw [asWord_append] at h
      have hz := prefix_of_prefix h (prefix_append _ _) (by
        rw [asWord_length,asWord_length]; omega)
      exact (ih x z ht hz (by omega)).trans
        ((prefix_append _ _).trans (J.split_prefix m z b))

/-- The selected images reflect binary ancestry as well as preserving it. -/
theorem node_prefix_reflect {n m : Nat} (x : BinaryNode n) (y : BinaryNode m)
    (ht : x.tree = y.tree) (h : (J.node n x).asWord ≤ (J.node m y).asWord) :
    x.asWord ≤ y.asWord := by
  have hn := prefix_length h
  rw [asWord_length,asWord_length] at hn
  have hnm := J.strictLevels.le_iff_le.mp hn
  induction m generalizing n with
  | zero =>
    have e : n = 0 := by omega
    subst n
    have he := asWord_injective_with_tree ((J.node_tree _ _).trans (ht.trans (J.node_tree _ _).symm))
      (prefix_eq h (by simp only [asWord_length]))
    rw [J.node_injective _ he]
  | succ m ih =>
    by_cases hn' : n = m+1
    · subst n
      have he := asWord_injective_with_tree ((J.node_tree _ _).trans (ht.trans (J.node_tree _ _).symm))
        (prefix_eq h (by simp only [asWord_length]))
      rw [J.node_injective _ he]
    · obtain ⟨⟨z,b⟩,rfl⟩ := (splitEquiv m).surjective y
      have hp := (prefix_append _ _).trans (J.split_prefix m z b)
      have hz := prefix_of_prefix h hp (by
        rw [asWord_length,asWord_length]
        exact J.strictLevels.monotone (by omega))
      change x.asWord ≤ (z.append b).asWord
      rw [asWord_append]
      exact (ih x z ht hz (J.strictLevels.monotone (by omega)) (by omega)).trans
        (prefix_append _ _)

/-- Reflection also identifies the first bit following a selected node. -/
theorem split_prefix_reflect {n m : Nat} (x : BinaryNode n) (y : BinaryNode m)
    (b : Bit) (ht : x.tree = y.tree)
    (h : (J.node n x).asWord.append b ≤ (J.node m y).asWord) :
    x.asWord.append b ≤ y.asWord := by
  have hn := prefix_length h
  change ((J.node n x).asWord.word ++ [b]).length ≤ _ at hn
  rw [List.length_append,asWord_length,asWord_length] at hn
  have hnm : n < m := J.strictLevels.lt_iff_lt.mp (by simpa using hn)
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    obtain ⟨⟨z,c⟩,rfl⟩ := (splitEquiv m).surjective y
    by_cases he : n = m
    · subst n
      have hx := J.node_prefix_reflect x z ht (prefix_of_prefix
        ((prefix_append _ _).trans h)
        ((prefix_append _ _).trans (J.split_prefix m z c))
        (by simp only [asWord_length]; exact le_rfl))
      have hxz := asWord_injective_with_tree ht (prefix_eq hx (by simp only [asWord_length]))
      change x = z at hxz
      subst z
      have hbc : (J.node m x).asWord.append b = (J.node m x).asWord.append c := by
        apply prefix_eq (prefix_of_prefix h (J.split_prefix m x c) ?_) <;> simp [WordNode.append]
      have hbc' := congrArg WordNode.word hbc
      change (J.node m x).asWord.word ++ [b] = (J.node m x).asWord.word ++ [c] at hbc'
      have hbit : b = c := by simpa using hbc'
      subst c
      change x.asWord.append b ≤ (x.append b).asWord
      rw [asWord_append]
    · have hp := (prefix_append _ _).trans (J.split_prefix m z c)
      have hz := prefix_of_prefix h hp (by
        change ((J.node n x).asWord.word ++ [b]).length ≤ _
        rw [List.length_append,asWord_length,asWord_length]
        simpa using J.strictLevels (show n < m by omega))
      change x.asWord.append b ≤ (z.append c).asWord
      rw [asWord_append]
      exact (ih x z ht hz (by
        simpa using J.strictLevels (show n < m by omega)) (by omega)).trans (prefix_append _ _)

/-- Compose the intrinsic node embeddings, retaining exactly the free bits. -/
def comp (K : BinaryStrongEmbedding) : BinaryStrongEmbedding where
  levels := J.levels ∘ K.levels
  strictLevels := J.strictLevels.comp K.strictLevels
  node n x := J.node (K.levels n) (K.node n x)
  node_tree n x := (J.node_tree _ _).trans (K.node_tree _ _)
  node_star n x y := (J.node_star _ _ _).trans (K.node_star _ _ _)
  split_prefix n x b :=
    (J.split_prefix _ (K.node n x) b).trans
      (J.node_prefix_mono ((K.node n x).append b) (K.node (n+1) (x.append b))
        ((K.node_tree n x).trans (K.node_tree (n+1) (x.append b)).symm)
        (by rw [asWord_append]; exact K.split_prefix n x b))

end BinaryStrongEmbedding

namespace BinaryScheme

/-- Composition is canonical on the selected carrier, although safe
completions outside it need not be unique. -/
noncomputable def compose (f g : BinaryScheme) : BinaryScheme :=
  ((BinaryStrongEmbedding.ofScheme f).comp (BinaryStrongEmbedding.ofScheme g)).realize

theorem compose_levels (f g : BinaryScheme) : (f.compose g).levels = f.levels ∘ g.levels :=
  BinaryStrongEmbedding.realize_levels _

theorem compose_node_word (f g : BinaryScheme) (n : Nat) (x : BinaryNode n) :
    ((f.compose g).nodeImage n x).asWord = (f.nodeImage (g.levels n) (g.nodeImage n x)).asWord :=
  BinaryStrongEmbedding.realize_node_word _ _ _

/-- The ternary word map of the geometric composition is the composition
of the two ternary word maps. -/
theorem compose_image (f g : BinaryScheme) (w : Word) :
    (f.compose g).image w = f.image (g.image w) := by
  induction w using List.ofFnRec with
  | h n w =>
    rw [image_ofFn,image_ofFn,image_ofFn]
    apply word_eq_of_maps
    · simp only [List.map_ofFn]
      have h := congrArg asWord ((f.compose g).wordImage_lower w)
      have h' := congrArg asWord (f.wordImage_lower (g.wordImage w))
      have he := h.trans ((compose_node_word f g n (lowerNode w)).trans
        ((congrArg (fun z => (f.nodeImage (g.levels n) z).asWord) (g.wordImage_lower w)).symm.trans h'.symm))
      exact congrArg WordNode.word he
    · simp only [List.map_ofFn]
      have h := congrArg asWord ((f.compose g).wordImage_upper w)
      have h' := congrArg asWord (f.wordImage_upper (g.wordImage w))
      have he := h.trans ((compose_node_word f g n (upperNode w)).trans
        ((congrArg (fun z => (f.nodeImage (g.levels n) z).asWord) (g.wordImage_upper w)).symm.trans h'.symm))
      exact congrArg WordNode.word he

/-- Actual selected node sets, not just word ranges, compose exactly. -/
theorem compose_sourceLevel_iff (f g : BinaryScheme) (i : Fin 2) (n : Nat)
    (z : WordNode Bit) :
    z ∈ ((f.compose g).projection i).sourceLevel n ↔
      ∃ x : BinaryNode (g.levels n), x.tree = i ∧
        x.asWord ∈ (g.projection i).sourceLevel n ∧
        (f.nodeImage (g.levels n) x).asWord = z := by
  constructor
  · intro h
    obtain ⟨y,hy,hyz⟩ := (f.compose g).nodeImage_surjective n i z h
    refine ⟨g.nodeImage n y,(g.nodeImage_tree n y).trans hy,?_,?_⟩
    · rw [← hy]
      exact g.nodeImage_mem n y
    · exact (compose_node_word f g n y).symm.trans hyz
  · rintro ⟨x,hi,hx,hz⟩
    obtain ⟨y,hy,hyx⟩ := g.nodeImage_surjective n i x.asWord hx
    have he := asWord_injective_with_tree ((g.nodeImage_tree n y).trans (hy.trans hi.symm)) hyx
    rw [← hz,← he,← compose_node_word]
    rw [← hy]
    exact (f.compose g).nodeImage_mem n y

end BinaryScheme
end BoringMilliken.PosetWords
