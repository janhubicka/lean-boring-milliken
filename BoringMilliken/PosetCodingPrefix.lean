import BoringMilliken.PosetCodingLift

/-! # Prefix control of scheme word maps

Read the recursive binary embedding directly at a full block's source
and endpoint. This isolates the dependence on earlier blocks.
-/
namespace BoringMilliken.PosetWords
open BinaryNode OrderedForest Milliken.GeneralTree

namespace BinaryScheme
variable (f : BinaryScheme)

noncomputable def inputAt : (n : Nat) → BinaryNode n → Fin (binaryOrdered.width (f.block n).source)
  | 0, x => binaryOrdered.castLevel f.source_zero.symm ((BinaryNode.enum 0).symm x)
  | n+1, x =>
    let p := (splitEquiv n).symm x
    binaryOrdered.castLevel (f.consecutive n).symm
      ((BinaryNode.enum (f.levels n+1)).symm ((f.nodeImage n p.1).append p.2))

/-- The selected word endpoint is computed by the original full block. -/
theorem nodeImage_at_block (n : Nat) (x : BinaryNode n) :
    (f.nodeImage n x) = BinaryNode.enum (f.levels n) ((f.block n).map.image (f.inputAt n x)) := by
  cases n with
  | zero =>
    let a : Fin (binaryOrdered.width 0) := (BinaryNode.enum 0).symm x
    have h := (f.block 0).asMap_image_toRange 0 (f.levels 0) f.source_zero
      (Nat.zero_add _).symm a
    change (f.block 0).map.image (f.inputAt 0 x) =
      binaryOrdered.castLevel (Nat.zero_add (f.levels 0)) (f.rootMap.image a) at h
    have hc {s t : Nat} (e : s = t) (v : Fin (binaryOrdered.width s)) :
        BinaryNode.enum t (binaryOrdered.castLevel e v) = castNode e (BinaryNode.enum s v) := by
      subst t
      rfl
    have hh := congrArg (BinaryNode.enum (f.levels 0)) h
    rw [hc] at hh
    exact hh.symm
  | succ n =>
    obtain ⟨⟨u,b⟩,rfl⟩ := (splitEquiv n).surjective x
    change f.nodeImage (n+1) (u.append b) = _
    have eqp := (splitEquiv n).symm_apply_apply (u,b)
    have h := f.boundaryAbsolute_vector n ((f.nodeImage n u).append b)
    have h' := f.boundaryAbsolute_image n ((BinaryNode.enum (f.levels n+1)).symm
      ((f.nodeImage n u).append b))
    have hh := congrArg (BinaryNode.enum (f.levels (n+1))) h'
    have hinput : f.inputAt (n+1) (u.append b) =
        binaryOrdered.castLevel (f.consecutive n).symm ((BinaryNode.enum (f.levels n+1)).symm
          ((f.nodeImage n u).append b)) := by
      let fn : BinaryNode n × Bit → Fin (binaryOrdered.width (f.block (n+1)).source) :=
        fun p => binaryOrdered.castLevel (f.consecutive n).symm
          ((BinaryNode.enum (f.levels n+1)).symm ((f.nodeImage n p.1).append p.2))
      exact congrArg fn eqp
    exact (f.nodeImage_append u b).trans (h.symm.trans (hh.trans
      (congrArg (fun z => BinaryNode.enum (f.levels (n+1)) ((f.block (n+1)).map.image z)) hinput.symm)))

theorem inputAt_heq_of_prefix (g : BinaryScheme) {n : Nat} (h : f.approx n = g.approx n)
    (x : BinaryNode n) : HEq (f.inputAt n x) (g.inputAt n x) := by
  have hc {s t a b : Nat} (e₁ : s = a) (e₂ : t = b)
      (hst : s = t) (hab : a = b) (u : Fin (binaryOrdered.width s)) (v : Fin (binaryOrdered.width t))
      (he : HEq u v) : HEq (binaryOrdered.castLevel e₁ u) (binaryOrdered.castLevel e₂ v) := by
    subst t; subst a; subst b
    cases he
    rfl
  cases n with
  | zero =>
    exact hc f.source_zero.symm g.source_zero.symm rfl
      (f.source_zero.trans g.source_zero.symm) _ _ HEq.rfl
  | succ n =>
    let p := (splitEquiv n).symm x
    have hL : f.levels n = g.levels n := congrArg ExtensionBlock.finish
      (f.block_eq_of_prefix_eq h (Nat.lt_succ_self n))
    have ha := f.nodeImage_word_eq_of_initialPart_eq g
      (FullScheme.projection_initialPart_eq_of_prefix_eq h) (Nat.lt_succ_self n) p.1
    have ht : (f.nodeImage n p.1).tree = (g.nodeImage n p.1).tree :=
      (f.nodeImage_tree n p.1).trans (g.nodeImage_tree n p.1).symm
    have he : castNode hL (f.nodeImage n p.1) = g.nodeImage n p.1 :=
      asWord_injective_with_tree ((castNode_tree _ _).trans ht) ((asWord_cast _ _).trans ha)
    have hidx : ∀ {s t : Nat} (e : s = t) (u : BinaryNode s) (v : BinaryNode t)
        (he : castNode e u = v) (b : Bit),
        HEq ((BinaryNode.enum (s+1)).symm (u.append b))
          ((BinaryNode.enum (t+1)).symm (v.append b)) := by
      intro s t e u v he b
      subst t
      subst v
      rfl
    exact hc (f.consecutive n).symm (g.consecutive n).symm (congrArg (·+1) hL)
      ((f.consecutive n).trans ((congrArg (·+1) hL).trans (g.consecutive n).symm)) _
      _ (hidx hL _ _ he p.2)

/-- Evaluating a block represented by an absolute map gives the same
binary vector after reindexing its target. -/
theorem nodeImage_at_absolute (n : Nat) (x : BinaryNode n) {s t : Nat}
    (F : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s t)
    (h : f.block n = F.toBlock) (a : Fin (binaryOrdered.width s))
    (ha : HEq (f.inputAt n x) a) :
    HEq (f.nodeImage n x) (BinaryNode.enum t (F.image a)) := by
  have aux (b : binaryOrdered.ExtensionBlock concreteBinaryModel.boringSystem)
      (e : b = F.toBlock) (z : Fin (binaryOrdered.width b.source)) (hz : HEq z a) :
      HEq (BinaryNode.enum b.finish (b.map.image z)) (BinaryNode.enum t (F.image a)) := by
    subst b
    cases hz
    cases F with
    | mk k hk F =>
      subst t
      rfl
  exact (heq_of_eq (f.nodeImage_at_block n x)).trans (aux _ h _ ha)

/-- Compare the source map of a scheme with the result of reading its
block as an absolute map. -/
theorem inputAt_absolute_heq (n : Nat) (x : BinaryNode n) {s t : Nat}
    (F : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s t)
    (h : f.block n = F.toBlock) :
    ∃ a : Fin (binaryOrdered.width s), HEq (f.inputAt n x) a := by
  have e := congrArg ExtensionBlock.source h
  change (f.block n).source = s at e
  refine ⟨binaryOrdered.castLevel e (f.inputAt n x),?_⟩
  have aux {a b : Nat} (e : a = b) (z : Fin (binaryOrdered.width a)) :
      HEq z (binaryOrdered.castLevel e z) := by
    subst b; rfl
  exact aux e _

end BinaryScheme

namespace DenseCoding.BlockWords
variable {C : DenseCoding} {g : C.CompressedScheme} (w : C.BlockWords g)

/-- The temporary prefix of height k+1, stopping just before the coding
suffix at its last level. -/
noncomputable def prePrefix (k : Nat) : FiniteBinaryScheme (k+1) where
  block j := if j.val < k then w.lift.block j.val else (w.preMap k).toBlock
  source_zero h := by
    by_cases hk : 0 < k
    · simp only [ite_eq_left hk]
      exact w.lift.source_zero
    · have he : k = 0 := by omega
      subst k
      rfl
  consecutive j hj := by
    by_cases h : j+1 < k
    · simp only [ite_eq_left h, ite_eq_left (show j < k by omega)]
      exact w.lift.consecutive j
    · have he : j+1 = k := by omega
      simp only [ite_eq_right h, ite_eq_left (show j < k by omega)]
      change w.source k = w.lift.levels j+1
      rw [← he, w.lift_levels]
      rfl

noncomputable def preScheme (k : Nat) : BinaryScheme := (w.prePrefix k).extend

theorem preScheme_block (k : Nat) (j : Nat) (hj : j < k) :
    (w.preScheme k).block j = w.lift.block j := by
  have he := (w.prePrefix k).extensionBlock_of_lt j (by omega : j < k+1)
  exact he.trans (ite_eq_left hj)

theorem preScheme_last (k : Nat) :
    (w.preScheme k).block k = (w.preMap k).toBlock := by
  have he := (w.prePrefix k).extensionBlock_of_lt k (Nat.lt_succ_self k)
  exact he.trans (ite_eq_right (Nat.lt_irrefl k))

theorem preScheme_levels (k : Nat) : (w.preScheme k).levels k = C.retained (g.levels k) :=
  (congrArg ExtensionBlock.finish (w.preScheme_last k)).trans (w.preMap k).finish_eq

theorem preScheme_prefix (k : Nat) : (w.preScheme k).approx k = w.lift.approx k := by
  apply FiniteScheme.ext_block
  funext j
  exact w.preScheme_block k j j.isLt

/-- Two lifts with the same initial choices have identical initial blocks. -/
theorem lift_block_eq (v : C.BlockWords g) (k : Nat)
    (h : ∀ j ≤ k, w.word j = v.word j) :
    w.lift.block k = v.lift.block k := by
  have hs := w.source_eq_of_prefix v k (fun j hj => h j hj.le)
  have he := h k le_rfl
  have hp := w.preMap_heq_of_prefix v k (fun j hj => h j hj.le)
  let f := w.preMap k
  let f' := v.preMap k
  have aux {s t : Nat} (e : s = t)
      (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s (C.retained (g.levels k)))
      (A' : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t (C.retained (g.levels k)))
      (hA : HEq A A') (u z : Word) (huz : u = z)
      (hu : u.length = C.boundary (g.levels k)) (hz : z.length = C.boundary (g.levels k)) :
      (A.compose (C.codingMapAt (g.levels k) u hu)).toBlock =
        (A'.compose (C.codingMapAt (g.levels k) z hz)).toBlock := by
    subst t; subst z
    cases hA
    rfl
  exact aux hs f f' hp _ _ he _ _

/-- The temporary pre-split prefix depends only on the earlier choices. -/
theorem preScheme_prefix_eq (v : C.BlockWords g) (k : Nat)
    (h : ∀ j < k, w.word j = v.word j) :
    (w.preScheme k).approx (k+1) = (v.preScheme k).approx (k+1) := by
  apply FiniteScheme.ext_block
  funext j
  by_cases hj : j.val < k
  · exact (w.preScheme_block k j hj).trans ((w.lift_block_eq v j
      (fun r hr => h r (hr.trans_lt hj))).trans (v.preScheme_block k j hj).symm)
  · have he : j.val = k := by omega
    change (w.preScheme k).block j.val = (v.preScheme k).block j.val
    rw [he,w.preScheme_last,v.preScheme_last]
    have hs := w.source_eq_of_prefix v k h
    have hp := w.preMap_heq_of_prefix v k h
    have aux {s t u : Nat} (e : s = t)
        (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s u)
        (D : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t u)
        (hd : HEq A D) : A.toBlock = D.toBlock := by
      subst t
      cases hd
      rfl
    exact aux hs _ _ hp

/-- The word seen before a coding split is independent of every current
or future coding choice. -/
theorem preScheme_image_eq (v : C.BlockWords g) (k : Nat) (u : Word)
    (hu : u.length = k) (h : ∀ j < k, w.word j = v.word j) :
    (w.preScheme k).image u = (v.preScheme k).image u :=
  (w.preScheme k).image_eq_of_initialPart_eq (v.preScheme k)
    (FullScheme.projection_initialPart_eq_of_prefix_eq (w.preScheme_prefix_eq v k h)) u (by omega)

/-- On each source word, the final coding map just appends the chosen
suffix to the word seen at the start of the selected block. -/
theorem lift_node_suffix (k : Nat) (x : BinaryNode k) :
    (w.lift.nodeImage k x).asWord.word =
      ((w.preScheme k).nodeImage k x).asWord.word ++
        (C.suffix (w.word k)).map (fun c => if x.tree = 0 then lower c else upper c) := by
  let f := w.preScheme k
  let P := w.preMap k
  let D := C.codingMapAt (g.levels k) (w.word k) (w.length_eq k)
  obtain ⟨a,ha⟩ := f.inputAt_absolute_heq k x P (w.preScheme_last k)
  have hpre := f.nodeImage_at_absolute k x P (w.preScheme_last k) a ha
  have hsrc := (f.inputAt_heq_of_prefix w.lift (w.preScheme_prefix k) x).symm.trans ha
  have hfin := w.lift.nodeImage_at_absolute k x (P.compose D) rfl a hsrc
  have aux {s t : Nat} (e : s = t) (u : BinaryNode s) (v : BinaryNode t) (h : HEq u v) :
      u.asWord.word = v.asWord.word ∧ u.tree = v.tree := by
    subst t
    cases h
    exact ⟨rfl,rfl⟩
  have hp := aux (w.preScheme_levels k) _ _ hpre
  have hf := (aux (w.lift_levels k) _ _ hfin).1
  have hcomp := AbsoluteFullMap.compose_image P D a
  change (w.lift.nodeImage k x).asWord.word = (BinaryNode.enum _ ((P.compose D).image a)).asWord.word at hf
  have htree : (BinaryNode.enum (C.retained (g.levels k)) (P.image a)).tree = x.tree :=
    hp.2.symm.trans (f.nodeImage_tree k x)
  have hD (z : Fin (binaryOrdered.width (C.retained (g.levels k)))) :
      (BinaryNode.enum (w.split k) (D.image z)).asWord.word =
        (BinaryNode.enum (C.retained (g.levels k)) z).asWord.word ++
          (C.suffix (w.word k)).map (fun c => if (BinaryNode.enum (C.retained (g.levels k)) z).tree = 0 then lower c else upper c) := by
    let e := (congrFun C.retained_eq (g.levels k)).trans (w.length_eq k).symm
    let b := binaryOrdered.castLevel e z
    have hu := C.codingMap_word (w.word k) b
    have hc : D.image z = (C.codingMap (w.word k)).image b :=
      AbsoluteFullMap.reindexSource_image _ e z
    have hz : BinaryNode.enum (w.word k).length b =
        castNode e (BinaryNode.enum (C.retained (g.levels k)) z) := by
      have aux' {s t : Nat} (e : s = t) (z : Fin (binaryOrdered.width s)) :
          BinaryNode.enum t (binaryOrdered.castLevel e z) = castNode e (BinaryNode.enum s z) := by
        subst t; rfl
      exact aux' e z
    change (BinaryNode.enum _ ((C.codingMap (w.word k)).image b)).asWord.word = _ at hu
    have he := (congrArg (fun y => (BinaryNode.enum (w.split k) y).asWord.word) hc).trans hu
    have hzword := (congrArg (fun y => y.asWord.word) hz).trans (congrArg WordNode.word (asWord_cast _ _))
    have hztree := (congrArg BinaryNode.tree hz).trans (castNode_tree _ _)
    change (BinaryNode.enum (w.split k) (D.image z)).asWord.word =
      (BinaryNode.enum (w.word k).length b).asWord.word ++
        (C.suffix (w.word k)).map (fun c => if (BinaryNode.enum (w.word k).length b).tree = 0 then lower c else upper c) at he
    rw [hzword,hztree] at he
    exact he
  have hh := hf.trans ((congrArg (fun y => (BinaryNode.enum (w.split k) y).asWord.word) hcomp).trans (hD (P.image a)))
  rw [← hp.1,htree] at hh
  exact hh

theorem lift_image_suffix (k : Nat) (u : Word) (hu : u.length = k) :
    w.lift.image u = (w.preScheme k).image u ++ C.suffix (w.word k) := by
  subst k
  apply BinaryScheme.word_eq_of_maps
  · have hf := w.lift.wordImage_endpoints u
    have hp := (w.preScheme u.length).wordImage_endpoints u
    have h := w.lift_node_suffix u.length (lowerNode u.get)
    -- use the endpoint identities component by component
    have hpre : ((w.preScheme u.length).image u).map lower =
        ((w.preScheme u.length).nodeImage u.length (lowerNode u.get)).asWord.word :=
      congrArg WordNode.word hp.1
    rw [List.map_append]
    exact (congrArg WordNode.word hf.1).trans (h.trans
      (congrArg (fun q => q ++ (C.suffix (w.word u.length)).map lower) hpre.symm))
  · have hf := w.lift.wordImage_endpoints u
    have hp := (w.preScheme u.length).wordImage_endpoints u
    have h := w.lift_node_suffix u.length (upperNode u.get)
    have hpre : ((w.preScheme u.length).image u).map upper =
        ((w.preScheme u.length).nodeImage u.length (upperNode u.get)).asWord.word :=
      congrArg WordNode.word hp.2
    rw [List.map_append]
    exact (congrArg WordNode.word hf.2).trans (h.trans
      (congrArg (fun q => q ++ (C.suffix (w.word u.length)).map upper) hpre.symm))

end DenseCoding.BlockWords
end BoringMilliken.PosetWords
