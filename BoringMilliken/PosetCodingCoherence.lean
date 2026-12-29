import BoringMilliken.PosetCodingSelection

/-! # Finite-prefix coherence of coding lifts

The lifted finite map depends exactly on the finite compressed scheme and
the finite sequence of source coding nodes, rather than a tail extension.
-/
namespace BoringMilliken.PosetWords
open OrderedForest
namespace DenseCoding.BlockWords
variable {C : DenseCoding} {g g' : C.CompressedScheme}
    (w : C.BlockWords g) (v : C.BlockWords g')

theorem before_heq_of_local (k : Nat)
    (hb : ∀ j ≤ k, g.block j = g'.block j)
    (hw : ∀ j < k, w.word j = v.word j) :
    HEq (w.before k) (v.before k) := by
  cases k with
  | zero =>
    have e : (g.block 0).source = (g'.block 0).source := congrArg ExtensionBlock.source (hb 0 le_rfl)
    have aux (s t : Nat) (h : s = t) (hs : 0 = C.retained s) (ht : 0 = C.retained t) :
        HEq ((AbsoluteFullMap.ofMap (FullExtensionMap.identity (O := binaryOrdered)
          (B := concreteBinaryModel.boringSystem) 0)).reindexTarget hs)
          ((AbsoluteFullMap.ofMap (FullExtensionMap.identity (O := binaryOrdered)
          (B := concreteBinaryModel.boringSystem) 0)).reindexTarget ht) := by
      subst t; rfl
    exact aux _ _ e _ _
  | succ k =>
    have ei : g.levels k = g'.levels k := congrArg ExtensionBlock.finish (hb k (by omega))
    have es : (g.block (k+1)).source = (g'.block (k+1)).source :=
      congrArg ExtensionBlock.source (hb (k+1) le_rfl)
    have aux (i j s t : Nat) (ei : i = j) (es : s = t) (hs : i+1 = s) (ht : j+1 = t)
        (u z : Word) (e : u = z)
        (hu : u.length = C.boundary i) (hz : z.length = C.boundary j) :
        HEq ((C.paddingMapAt i u hu).reindexTarget (congrArg C.retained hs))
          ((C.paddingMapAt j z hz).reindexTarget (congrArg C.retained ht)) := by
      subst j; subst t; subst z; rfl
    exact aux _ _ _ _ ei es (g.consecutive k).symm (g'.consecutive k).symm
      _ _ (hw k (Nat.lt_succ_self k)) _ _

theorem source_eq_of_local (k : Nat) (hw : ∀ j < k, w.word j = v.word j) :
    w.source k = v.source k := by
  cases k with
  | zero => rfl
  | succ k =>
    change C.target (w.word k)+1 = C.target (v.word k)+1
    rw [hw k (Nat.lt_succ_self k)]

theorem preMap_heq_of_local (k : Nat)
    (hb : ∀ j ≤ k, g.block j = g'.block j) (hw : ∀ j < k, w.word j = v.word j) :
    HEq (w.preMap k) (v.preMap k) := by
  have aux (b b' : C.compressedOrdered.ExtensionBlock C.compressedBoring) (e : b = b')
      (s t : Nat) (es : s = t)
      (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s (C.retained b.source))
      (D : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t (C.retained b'.source))
      (he : HEq A D) :
      HEq (A.compose (binaryOrdered.liftCompressedAbsolute concreteBinaryModel.boringSystem
          C.jump C.jump_pos b.source b.gap b.map))
        (D.compose (binaryOrdered.liftCompressedAbsolute concreteBinaryModel.boringSystem
          C.jump C.jump_pos b'.source b'.gap b'.map)) := by
    subst b'; subst t; cases he; rfl
  exact aux _ _ (hb k le_rfl) _ _ (w.source_eq_of_local v k hw) _ _
    (w.before_heq_of_local v k hb hw)

theorem lift_block_eq_of_local (k : Nat)
    (hb : ∀ j ≤ k, g.block j = g'.block j) (hw : ∀ j ≤ k, w.word j = v.word j) :
    w.lift.block k = v.lift.block k := by
  have aux (s t i j : Nat) (hs : s = t) (hi : i = j)
      (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s (C.retained i))
      (D : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t (C.retained j))
      (he : HEq A D) (u z : Word) (e : u = z)
      (hu : u.length = C.boundary i) (hz : z.length = C.boundary j) :
      (A.compose (C.codingMapAt i u hu)).toBlock =
        (D.compose (C.codingMapAt j z hz)).toBlock := by
    subst t; subst j; subst z; cases he; rfl
  exact aux _ _ _ _ (w.source_eq_of_local v k (fun j hj => hw j hj.le))
    (congrArg ExtensionBlock.finish (hb k le_rfl)) _ _
    (w.preMap_heq_of_local v k hb (fun j hj => hw j hj.le)) _ _ (hw k le_rfl) _ _

theorem preScheme_prefix_of_local (k : Nat)
    (hb : ∀ j ≤ k, g.block j = g'.block j) (hw : ∀ j < k, w.word j = v.word j) :
    (w.preScheme k).approx (k+1) = (v.preScheme k).approx (k+1) := by
  apply FiniteScheme.ext_block
  funext j
  by_cases hj : j.val < k
  · exact (w.preScheme_block k j hj).trans ((w.lift_block_eq_of_local v j
      (fun r hr => hb r (hr.trans hj.le)) (fun r hr => hw r (hr.trans_lt hj))).trans
      (v.preScheme_block k j hj).symm)
  · have he : j.val = k := by omega
    change (w.preScheme k).block j.val = (v.preScheme k).block j.val
    rw [he,w.preScheme_last,v.preScheme_last]
    have aux {s t i j : Nat} (hs : s = t) (hi : i = j)
        (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s i)
        (D : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t j)
        (hd : HEq A D) : A.toBlock = D.toBlock := by
      subst t; subst j; cases hd; rfl
    exact aux (w.source_eq_of_local v k hw)
      (congrArg C.retained (congrArg ExtensionBlock.finish (hb k le_rfl))) _ _
      (w.preMap_heq_of_local v k hb hw)

theorem nextWord_eq_of_local (D D' : CodingTree) (k : Nat)
    (hb : ∀ j ≤ k, g.block j = g'.block j) (hw : ∀ j < k, w.word j = v.word j)
    (hd : D.coding k = D'.coding k) :
    w.nextWord D k = v.nextWord D' k := by
  unfold nextWord
  exact (((w.preScheme k).image_eq_of_initialPart_eq (v.preScheme k)
    (FullScheme.projection_initialPart_eq_of_prefix_eq (w.preScheme_prefix_of_local v k hb hw))
    (D.coding k) (by rw [D.length_eq]; omega))).trans (congrArg (v.preScheme k).image hd)

end DenseCoding.BlockWords

namespace DenseCoding
variable (C : DenseCoding) (g g' : C.CompressedScheme) (D D' : CodingTree)
  {n : Nat} (hg : g.approx n = g'.approx n) (hD : ∀ k < n, D.coding k = D'.coding k)
include hg hD

theorem selectedWords_prefix (k : Nat) (hk : k < n) :
    (C.selectedWords g D).word k = (C.selectedWords g' D').word k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    exact (C.selectedWords_next g D k).trans
      (((C.selectedWords g D).nextWord_eq_of_local (C.selectedWords g' D') D D' k
        (fun j hj => g.block_eq_of_prefix_eq hg (hj.trans_lt hk))
        (fun j hj => ih j hj (hj.trans hk)) (hD k hk)).trans
        (C.selectedWords_next g' D' k).symm)

/-- Exactly the finite prefix, independent of all later maps and coding nodes. -/
theorem codingLift_prefix :
    (C.codingLift g D).approx n = (C.codingLift g' D').approx n := by
  apply FiniteScheme.ext_block
  funext k
  exact (C.selectedWords g D).lift_block_eq_of_local (C.selectedWords g' D') k
    (fun j hj => g.block_eq_of_prefix_eq hg (hj.trans_lt k.isLt))
    (fun j hj => C.selectedWords_prefix g g' D D' hg hD j (hj.trans_lt k.isLt))

end DenseCoding
end BoringMilliken.PosetWords
