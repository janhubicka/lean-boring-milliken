import BoringMilliken.PosetCodingBlocks
import BoringMilliken.PosetEnvelopeSchedule
import BoringMilliken.PosetSchemeProjection
import BoringMilliken.CompressedMapTransport

/-! # The boring maps inside a coding block

A common suffix is appended coordinatewise on the two binary trees; the
same construction handles the zero padding after the coding split.
-/
namespace BoringMilliken.PosetWords
open BinaryNode OrderedForest

namespace DenseCoding

variable (C : DenseCoding)

/-- Successive positive gaps for the actual compressed forest. -/
noncomputable def jump (i : Nat) : Nat := C.boundary (i+1) - C.boundary i

theorem jump_pos (i : Nat) : 0 < C.jump i := by
  unfold jump
  have := C.boundary_step i
  omega

theorem retained_eq : retainedLevel 0 C.jump = C.boundary :=
  retainedLevel_reconstruct C.boundary C.boundary_strictMono

/-- The suffix reaching the selected coding node. -/
noncomputable def suffix (w : Word) : Word :=
  (C.coding (C.target w)).drop w.length

theorem target_eq_append (w : Word) : C.coding (C.target w) = w ++ C.suffix w :=
  (List.prefix_iff_eq_append.mp (C.target_prefix w)).symm

theorem suffix_length (w : Word) : w.length + (C.suffix w).length = C.target w := by
  have h := congrArg List.length (C.target_eq_append w)
  rw [C.length_eq,List.length_append] at h
  exact h.symm

end DenseCoding

namespace BinaryForestModel
variable {T : Forest 2} {O : OrderedForest T} (M : BinaryForestModel O)

/-- Append the lower or upper bit of a common letter on each component. -/
noncomputable def letterChoice (n : Nat) (c : Letter) : O.BasicChoice M.boringSystem n :=
  M.bitChoice (appendLetterBit c) (fun _ _ h => appendLetter_monotone c h)

theorem letterChoice_image (n : Nat) (c : Letter) (x : Fin (O.width n)) :
    M.node (n+1) ((M.letterChoice n c).image x) =
      (M.node n x).append (appendLetterBit c (M.node n x)) :=
  M.bitChoice_image _ _ x

/-- Append a whole suffix uniformly, retaining the actual level indices. -/
noncomputable def suffixMap (n : Nat) : (v : Word) → O.AbsoluteFullMap M.boringSystem n (n+v.length)
  | [] => (AbsoluteFullMap.ofMap (FullExtensionMap.identity (O := O) (B := M.boringSystem) n))
  | c::v => ((AbsoluteFullMap.ofBasic (M.letterChoice n c)).compose (suffixMap (n+1) v)).reindexTarget
      (by simp only [List.length_cons]; omega)

private theorem node_cast {s t : Nat} (e : s = t) (x : Fin (O.width s)) :
    M.node t (O.castLevel e x) = castNode e (M.node s x) := by
  cases e
  rfl

theorem suffixMap_tree (n : Nat) (v : Word) (x : Fin (O.width n)) :
    (M.node (n+v.length) ((M.suffixMap n v).image x)).tree = (M.node n x).tree := by
  induction v generalizing n with
  | nil =>
    have he : (M.suffixMap n []).image x = O.castLevel (Nat.add_zero n).symm x := by
      change (FullExtensionMap.identity (O := O) (B := M.boringSystem) n).image x = _
      exact (FullExtensionMap.identity (O := O) (B := M.boringSystem) n).map.paths_agree _ x _ rfl
    rw [he]
    rw [M.node_cast]
    exact rfl
  | cons c v ih =>
    rw [suffixMap, AbsoluteFullMap.reindexTarget_image, M.node_cast,
      AbsoluteFullMap.compose_image, AbsoluteFullMap.ofBasic_image]
    -- The cast only changes the indexed length, not the component.
    have hc {s t : Nat} (e : s = t) (y : BinaryNode s) :
        (castNode e y).tree = y.tree := by cases e; rfl
    rw [hc, ih, M.letterChoice_image]
    rfl

/-- The suffix map really appends the chosen bits, with no extra letters. -/
theorem suffixMap_word (n : Nat) (v : Word) (x : Fin (O.width n)) :
    (M.node (n+v.length) ((M.suffixMap n v).image x)).asWord.word =
      (M.node n x).asWord.word ++ v.map (fun c =>
        if (M.node n x).tree = 0 then lower c else upper c) := by
  induction v generalizing n with
  | nil =>
    have he : (M.suffixMap n []).image x = O.castLevel (Nat.add_zero n).symm x := by
      change (FullExtensionMap.identity (O := O) (B := M.boringSystem) n).image x = _
      exact (FullExtensionMap.identity (O := O) (B := M.boringSystem) n).map.paths_agree _ x _ rfl
    rw [he, M.node_cast, asWord_cast]
    simp
  | cons c v ih =>
    rw [suffixMap, AbsoluteFullMap.reindexTarget_image, M.node_cast, asWord_cast,
      AbsoluteFullMap.compose_image, AbsoluteFullMap.ofBasic_image, ih, M.letterChoice_image,
      asWord_append]
    change ((M.node n x).asWord.word ++ [appendLetterBit c (M.node n x)]) ++
      v.map (fun a => if (M.node n x).tree = 0 then lower a else upper a) = _
    simp [appendLetterBit,List.append_assoc]

end BinaryForestModel

namespace DenseCoding

variable (C : DenseCoding)

/-- The map d_w from the first boundary to the coding node. -/
noncomputable def codingMap (w : Word) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem w.length (C.target w) :=
  (concreteBinaryModel.suffixMap w.length (C.suffix w)).reindexTarget (C.suffix_length w)

/-- Zero padding after the distinguished split, ending at the next block. -/
noncomputable def paddingMap (i : Nat) (w : Word) (hw : w.length = C.boundary i) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem (C.target w+1) (C.boundary (i+1)) :=
  (concreteBinaryModel.suffixMap (C.target w+1)
    (List.replicate (C.boundary (i+1)-(C.target w+1)) L)).reindexTarget (by
      rw [List.length_replicate]
      exact Nat.add_sub_of_le (C.block_cover i w hw).2.1)

/-- The exact endpoint words after the pre-split coding map. -/
theorem codingMap_word (w : Word) (x : Fin (binaryOrdered.width w.length)) :
    (concreteBinaryModel.node (C.target w) ((C.codingMap w).image x)).asWord.word =
      (concreteBinaryModel.node w.length x).asWord.word ++
        (C.suffix w).map (fun c =>
          if (concreteBinaryModel.node w.length x).tree = 0 then lower c else upper c) := by
  unfold codingMap
  rw [AbsoluteFullMap.reindexTarget_image, concreteBinaryModel.node_cast, asWord_cast]
  exact concreteBinaryModel.suffixMap_word _ _ _

/-- The coding map sends the lower and upper representatives of w to
the lower and upper representatives of the selected coding node. -/
theorem codingMap_pair (w : Word) :
    (concreteBinaryModel.node (C.target w)
      ((C.codingMap w).image ((BinaryNode.enum w.length).symm (lowerNode w.get)))).asWord.word =
        (C.coding (C.target w)).map lower ∧
    (concreteBinaryModel.node (C.target w)
      ((C.codingMap w).image ((BinaryNode.enum w.length).symm (upperNode w.get)))).asWord.word =
        (C.coding (C.target w)).map upper := by
  constructor
  · have h := C.codingMap_word w ((BinaryNode.enum w.length).symm (lowerNode w.get))
    have he : concreteBinaryModel.node w.length ((BinaryNode.enum w.length).symm (lowerNode w.get)) = lowerNode w.get :=
      (BinaryNode.enum w.length).apply_symm_apply _
    rw [he] at h
    rw [h, C.target_eq_append, List.map_append]
    change List.ofFn (fun j => lower (w.get j)) ++ (C.suffix w).map lower =
      w.map lower ++ (C.suffix w).map lower
    congr 1
    have hm := congrArg (List.map lower) (List.ofFn_get w)
    rw [List.map_ofFn] at hm
    exact hm
  · have h := C.codingMap_word w ((BinaryNode.enum w.length).symm (upperNode w.get))
    have he : concreteBinaryModel.node w.length ((BinaryNode.enum w.length).symm (upperNode w.get)) = upperNode w.get :=
      (BinaryNode.enum w.length).apply_symm_apply _
    rw [he] at h
    rw [h, C.target_eq_append, List.map_append]
    change List.ofFn (fun j => upper (w.get j)) ++ (C.suffix w).map upper =
      w.map upper ++ (C.suffix w).map upper
    congr 1
    have hm := congrArg (List.map upper) (List.ofFn_get w)
    rw [List.map_ofFn] at hm
    exact hm

/-- Actual zero padding, not merely an unspecified boring continuation. -/
theorem paddingMap_word (i : Nat) (w : Word) (hw : w.length = C.boundary i)
    (x : Fin (binaryOrdered.width (C.target w+1))) :
    (concreteBinaryModel.node (C.boundary (i+1)) ((C.paddingMap i w hw).image x)).asWord.word =
      (concreteBinaryModel.node (C.target w+1) x).asWord.word ++
        List.replicate (C.boundary (i+1)-(C.target w+1)) 0 := by
  unfold paddingMap
  rw [AbsoluteFullMap.reindexTarget_image, concreteBinaryModel.node_cast, asWord_cast,
    concreteBinaryModel.suffixMap_word, List.map_replicate]
  have he : (if (concreteBinaryModel.node (C.target w+1) x).tree = 0 then lower L else upper L) = 0 := by
    split <;> rfl
  rw [he]

/-- View the two block maps on the actual retained levels. -/
noncomputable def codingMapAt (i : Nat) (w : Word) (hw : w.length = C.boundary i) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem
      (retainedLevel 0 C.jump i) (C.target w) :=
  (C.codingMap w).reindexSource ((congrFun C.retained_eq i).trans hw.symm)

noncomputable def paddingMapAt (i : Nat) (w : Word) (hw : w.length = C.boundary i) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem
      (C.target w+1) (retainedLevel 0 C.jump (i+1)) :=
  (C.paddingMap i w hw).reindexTarget (congrFun C.retained_eq (i+1)).symm

/-- Compress d_w, a completed boring choice at the coding split, and e_w
into the single basic long map Q of the manuscript. -/
noncomputable def compressedChoice (i : Nat) (w : Word) (hw : w.length = C.boundary i)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (C.target w)) :
    (binaryOrdered.compressedOrdered concreteBinaryModel.boringSystem C.jump C.jump_pos).FullExtensionMap
      (binaryOrdered.compressedBoringSystem concreteBinaryModel.boringSystem C.jump C.jump_pos) i 1 :=
  binaryOrdered.sampleCompressedAbsolute concreteBinaryModel.boringSystem C.jump C.jump_pos i 1
    (((C.codingMapAt i w hw).compose (AbsoluteFullMap.ofBasic q)).compose (C.paddingMapAt i w hw))

/-- The block compression commutes on every input, so it may be used
inside the interval composition even for previously unselected nodes. -/
theorem compressedChoice_image (i : Nat) (w : Word) (hw : w.length = C.boundary i)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (C.target w))
    (x : Fin (binaryOrdered.width (retainedLevel 0 C.jump i))) :
    (C.compressedChoice i w hw q).image x =
      (C.paddingMapAt i w hw).image (q.image ((C.codingMapAt i w hw).image x)) := by
  let F := ((C.codingMapAt i w hw).compose (AbsoluteFullMap.ofBasic q)).compose (C.paddingMapAt i w hw)
  have he := binaryOrdered.sampleCompressedAbsolute_image concreteBinaryModel.boringSystem C.jump C.jump_pos i 1 F x
  change (C.compressedChoice i w hw q).image x = F.image x at he
  exact he.trans ((AbsoluteFullMap.compose_image _ _ _).trans
    (congrArg (C.paddingMapAt i w hw).image ((AbsoluteFullMap.compose_image _ _ _).trans
      (AbsoluteFullMap.ofBasic_image _ _))))

/-- The compressed map Q is a genuine full boring basic choice. -/
theorem exists_compressedBasicChoice (i : Nat) (w : Word) (hw : w.length = C.boundary i)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (C.target w)) :
    ∃ Q : (binaryOrdered.compressedOrdered concreteBinaryModel.boringSystem C.jump C.jump_pos).BasicChoice
      (binaryOrdered.compressedBoringSystem concreteBinaryModel.boringSystem C.jump C.jump_pos) i,
      ∀ x : Fin (binaryOrdered.width (retainedLevel 0 C.jump i)),
        Q.image x = (C.paddingMapAt i w hw).image (q.image ((C.codingMapAt i w hw).image x)) := by
  obtain ⟨Q,hQ⟩ := OrderedForest.FullExtensionMap.exists_basicChoice _ _ (C.compressedChoice i w hw q)
  exact ⟨Q,fun x => (hQ x).trans (C.compressedChoice_image i w hw q x)⟩

end DenseCoding

end BoringMilliken.PosetWords
