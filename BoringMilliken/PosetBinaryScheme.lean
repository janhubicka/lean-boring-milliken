import BoringMilliken.PosetBinaryPaths
import BoringMilliken.FullScheme
import BoringMilliken.PosetWordEmbedding

/-! # Binary scheme embeddings

A full extension scheme has an explicit embedding of the two regular
binary trees: apply its root map, reproduce the next free bit, then apply
the next full boundary map. This is the concrete model underlying the
poset application.
-/

namespace BoringMilliken.PosetWords

open BinaryNode
open OrderedForest

namespace BinaryNode

def castNode {n m : Nat} (h : n = m) (x : BinaryNode n) : BinaryNode m := h ▸ x

theorem castNode_star {n m : Nat} (h : n = m) (x y : BinaryNode n) :
    StarLE (castNode h x) (castNode h y) ↔ StarLE x y := by
  cases h; rfl

theorem castNode_tree {n m : Nat} (h : n = m) (x : BinaryNode n) :
    (castNode h x).tree = x.tree := by cases h; rfl

theorem castNode_word {n m : Nat} (h : n = m) (x : BinaryNode n) :
    List.ofFn (castNode h x).bits = List.ofFn x.bits := by cases h; rfl

theorem lowerNode_snoc {n : Nat} (w : Fin n → Letter) (c : Letter) :
    lowerNode (Fin.snoc w c) = (lowerNode w).append (lower c) := by
  change BinaryNode.mk 0 (fun j => lower (Fin.snoc (α := fun _ => Letter) w c j)) =
    BinaryNode.mk 0 (Fin.snoc (α := fun _ => Bit) (fun j => lower (w j)) (lower c))
  apply congrArg (BinaryNode.mk 0)
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

theorem upperNode_snoc {n : Nat} (w : Fin n → Letter) (c : Letter) :
    upperNode (Fin.snoc w c) = (upperNode w).append (upper c) := by
  change BinaryNode.mk 1 (fun j => upper (Fin.snoc (α := fun _ => Letter) w c j)) =
    BinaryNode.mk 1 (Fin.snoc (α := fun _ => Bit) (fun j => upper (w j)) (upper c))
  apply congrArg (BinaryNode.mk 1)
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

end BinaryNode

abbrev BinaryScheme := binaryOrdered.FullScheme concreteBinaryModel.boringSystem

namespace BinaryScheme

variable (f : BinaryScheme)

/-- Image of a binary vector at a selected level of the actual scheme. -/
noncomputable def nodeImage : (n : Nat) → BinaryNode n → BinaryNode (f.levels n)
  | 0, x => castNode (Nat.zero_add _) (concreteBinaryModel.vectorMap f.rootMap x)
  | n+1, x =>
    let p := (splitEquiv n).symm x
    castNode (strongGap_eq f.levels f.levels_strict n)
      (concreteBinaryModel.vectorMap (f.boundaryMap n) ((nodeImage n p.1).append p.2))

theorem nodeImage_append {n : Nat} (x : BinaryNode n) (b : Bit) :
    f.nodeImage (n+1) (x.append b) =
      castNode (strongGap_eq f.levels f.levels_strict n)
        (concreteBinaryModel.vectorMap (f.boundaryMap n) ((f.nodeImage n x).append b)) := by
  rw [nodeImage, show (splitEquiv n).symm (x.append b) = (x,b) from
    (splitEquiv n).symm_apply_apply (x,b)]

/-- All componentwise comparisons are preserved and reflected on each
selected level. The free-bit and entire boring-gap operations are distinct. -/
theorem nodeImage_star_iff (n : Nat) (x y : BinaryNode n) :
    StarLE (f.nodeImage n x) (f.nodeImage n y) ↔ StarLE x y := by
  induction n with
  | zero =>
    rw [nodeImage, nodeImage, castNode_star, concreteBinaryModel.vectorMap_star_iff]
  | succ n ih =>
    obtain ⟨⟨u, a⟩, rfl⟩ := (splitEquiv n).surjective x
    obtain ⟨⟨v, b⟩, rfl⟩ := (splitEquiv n).surjective y
    change StarLE (f.nodeImage (n+1) (u.append a)) (f.nodeImage (n+1) (v.append b)) ↔
      StarLE (u.append a) (v.append b)
    rw [f.nodeImage_append, f.nodeImage_append, castNode_star,
      concreteBinaryModel.vectorMap_star_iff, append_star_iff, append_star_iff, ih]

theorem nodeImage_tree (n : Nat) (x : BinaryNode n) :
    (f.nodeImage n x).tree = x.tree := by
  induction n with
  | zero => rw [nodeImage, castNode_tree, concreteBinaryModel.vectorMap_tree]
  | succ n ih =>
    obtain ⟨⟨u, a⟩, rfl⟩ := (splitEquiv n).surjective x
    change (f.nodeImage (n+1) (u.append a)).tree = _
    rw [f.nodeImage_append, castNode_tree, concreteBinaryModel.vectorMap_tree]
    exact ih u

/-- After the free split the entire boundary map only appends more bits. -/
theorem nodeImage_append_prefix {n : Nat} (x : BinaryNode n) (b : Bit) :
    List.ofFn ((f.nodeImage n x).append b).bits <+:
      List.ofFn (f.nodeImage (n+1) (x.append b)).bits := by
  rw [f.nodeImage_append, castNode_word]
  exact concreteBinaryModel.vectorMap_prefix _ _

/-- The selected vectors for the two endpoints of a ternary word form
a valid interval vector, since the source endpoints are comparable. -/
theorem wordImage_exists {n : Nat} (w : Fin n → Letter) :
    ∃ v : Fin (f.levels n) → Letter,
      lowerNode v = f.nodeImage n (lowerNode w) ∧
      upperNode v = f.nodeImage n (upperNode w) := by
  apply (decode_word _ _ ?_ ?_).1
  · exact (f.nodeImage_star_iff n _ _).2 (word_valid w)
  · rw [f.nodeImage_tree]; rfl
  · rw [f.nodeImage_tree]; rfl

noncomputable def wordImage {n : Nat} (w : Fin n → Letter) :
    Fin (f.levels n) → Letter :=
  Classical.choose (f.wordImage_exists w)

theorem wordImage_lower {n : Nat} (w : Fin n → Letter) :
    lowerNode (f.wordImage w) = f.nodeImage n (lowerNode w) :=
  (Classical.choose_spec (f.wordImage_exists w)).1

theorem wordImage_upper {n : Nat} (w : Fin n → Letter) :
    upperNode (f.wordImage w) = f.nodeImage n (upperNode w) :=
  (Classical.choose_spec (f.wordImage_exists w)).2

/-- The upper relation is preserved and reflected on the actual decoded
selected ternary vectors. -/
theorem wordImage_upper_iff {n : Nat} (u v : Fin n → Letter) :
    (∀ j, f.wordImage u j ≤ f.wordImage v j) ↔ ∀ j, u j ≤ v j := by
  rw [word_upper_iff, word_upper_iff,
    f.wordImage_lower, f.wordImage_lower, f.wordImage_upper, f.wordImage_upper,
    f.nodeImage_star_iff, f.nodeImage_star_iff]

/-- The cross-endpoint inequality is likewise preserved and reflected. -/
theorem wordImage_cross_iff {n : Nat} (u v : Fin n → Letter) :
    (∀ j, ¬ (f.wordImage u j = L ∧ f.wordImage v j = R)) ↔
      ∀ j, ¬ (u j = L ∧ v j = R) := by
  rw [← word_cross_iff, ← word_cross_iff, f.wordImage_lower, f.wordImage_upper, f.nodeImage_star_iff]

/-- For the pair of endpoint vectors, the free split is reproduced before
the following boring block. -/
theorem wordImage_append_lower_prefix {n : Nat} (w : Fin n → Letter) (a : Letter) :
    List.ofFn (lowerNode (Fin.snoc (f.wordImage w) a)).bits <+:
      List.ofFn (lowerNode (f.wordImage (Fin.snoc w a))).bits := by
  rw [lowerNode_snoc, f.wordImage_lower, f.wordImage_lower, lowerNode_snoc]
  exact f.nodeImage_append_prefix _ _

theorem wordImage_append_upper_prefix {n : Nat} (w : Fin n → Letter) (a : Letter) :
    List.ofFn (upperNode (Fin.snoc (f.wordImage w) a)).bits <+:
      List.ofFn (upperNode (f.wordImage (Fin.snoc w a))).bits := by
  rw [upperNode_snoc, f.wordImage_upper, f.wordImage_upper, upperNode_snoc]
  exact f.nodeImage_append_prefix _ _

end BinaryScheme
end BoringMilliken.PosetWords
