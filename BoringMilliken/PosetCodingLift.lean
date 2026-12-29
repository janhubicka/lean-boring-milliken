import BoringMilliken.PosetCodingPadding
import BoringMilliken.PosetEnvelopeTrace
import BoringMilliken.PosetFiniteEmbedding

/-! # Lifting schemes through coding blocks

The compressed scheme specifies a strictly increasing sequence of blocks.
A word at the first level of each selected block specifies its actual split.
Every choice gives an actual full boring scheme, with exact endpoints.
-/
namespace BoringMilliken.PosetWords
open BinaryNode OrderedForest

namespace DenseCoding

variable (C : DenseCoding)

noncomputable abbrev compressedOrdered :=
  binaryOrdered.compressedOrdered concreteBinaryModel.boringSystem C.jump C.jump_pos

noncomputable abbrev compressedBoring :=
  binaryOrdered.compressedBoringSystem concreteBinaryModel.boringSystem C.jump C.jump_pos

noncomputable abbrev CompressedScheme := C.compressedOrdered.FullScheme C.compressedBoring

noncomputable abbrev retained := retainedLevel 0 C.jump

/-- A choice of the word at the start of every retained block. -/
structure BlockWords (g : C.CompressedScheme) where
  word : Nat → Word
  length_eq : ∀ k, (word k).length = C.boundary (g.levels k)

namespace BlockWords
variable {C} {g : C.CompressedScheme} (w : C.BlockWords g)

noncomputable def split (k : Nat) : Nat := C.target (w.word k)

theorem split_bounds (k : Nat) :
    C.boundary (g.levels k) ≤ w.split k ∧ w.split k < C.boundary (g.levels k+1) :=
  ⟨(C.block_cover _ _ (w.length_eq k)).1,(C.block_cover _ _ (w.length_eq k)).2.1⟩

theorem split_strict : StrictMono w.split := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := g.levels_strict (Nat.lt_succ_self k)
  exact (w.split_bounds k).2.trans_le
    ((C.boundary_strictMono.monotone h).trans (w.split_bounds (k+1)).1)

noncomputable def source : Nat → Nat
  | 0 => 0
  | k+1 => w.split k+1

noncomputable def before : (k : Nat) →
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem (w.source k)
      (C.retained (g.block k).source)
  | 0 => (AbsoluteFullMap.ofMap (FullExtensionMap.identity (O := binaryOrdered)
      (B := concreteBinaryModel.boringSystem) 0)).reindexTarget
      (by rw [g.source_zero]; rfl)
  | k+1 => (C.paddingMapAt (g.levels k) (w.word k) (w.length_eq k)).reindexTarget
      (congrArg C.retained (g.consecutive k).symm)

/-- The lifted compressed full map, before appending the coding suffix. -/
noncomputable def preMap (k : Nat) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem (w.source k)
      (C.retained (g.levels k)) :=
  (w.before k).compose (binaryOrdered.liftCompressedAbsolute concreteBinaryModel.boringSystem
    C.jump C.jump_pos (g.block k).source (g.block k).gap (g.block k).map)

/-- The actual k-th full block in the original forest. -/
noncomputable def blockMap (k : Nat) :
    binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem (w.source k) (w.split k) :=
  (w.preMap k).compose (C.codingMapAt (g.levels k) (w.word k) (w.length_eq k))

noncomputable def lift : BinaryScheme where
  block k := (w.blockMap k).toBlock
  source_zero := rfl
  consecutive k := by
    change w.split k+1 = (w.blockMap k).toBlock.finish+1
    rw [AbsoluteFullMap.toBlock_finish]

theorem lift_levels (k : Nat) : w.lift.levels k = w.split k :=
  (w.blockMap k).finish_eq

theorem lift_source (k : Nat) : (w.lift.block k).source = w.source k := rfl

theorem blockMap_image (k : Nat) (x : Fin (binaryOrdered.width (w.source k))) :
    (w.blockMap k).image x =
      (C.codingMapAt (g.levels k) (w.word k) (w.length_eq k)).image
        ((g.block k).map.image ((w.before k).image x)) := by
  let d := C.codingMapAt (g.levels k) (w.word k) (w.length_eq k)
  let f := binaryOrdered.liftCompressedAbsolute concreteBinaryModel.boringSystem
    C.jump C.jump_pos (g.block k).source (g.block k).gap (g.block k).map
  exact (AbsoluteFullMap.compose_image (w.preMap k) d x).trans
    (congrArg d.image ((AbsoluteFullMap.compose_image (w.before k) f x).trans
      (binaryOrdered.liftCompressedAbsolute_image concreteBinaryModel.boringSystem
         C.jump C.jump_pos (g.block k).source (g.block k).gap (g.block k).map ((w.before k).image x))))

/-- Earlier choices are the only inputs needed at a later pre-split map.
The current choice adds its own suffix, never changes an earlier block. -/
theorem source_eq_of_prefix (v : C.BlockWords g) (k : Nat)
    (h : ∀ j < k, w.word j = v.word j) : w.source k = v.source k := by
  cases k with
  | zero => rfl
  | succ k =>
    change C.target (w.word k)+1 = C.target (v.word k)+1
    rw [h k (Nat.lt_succ_self k)]

theorem before_heq_of_prefix (v : C.BlockWords g) (k : Nat)
    (h : ∀ j < k, w.word j = v.word j) : HEq (w.before k) (v.before k) := by
  cases k with
  | zero => rfl
  | succ k =>
    change HEq ((C.paddingMapAt (g.levels k) (w.word k) (w.length_eq k)).reindexTarget _)
      ((C.paddingMapAt (g.levels k) (v.word k) (v.length_eq k)).reindexTarget _)
    have aux (u z : Word) (e : u = z)
        (hu : u.length = C.boundary (g.levels k)) (hz : z.length = C.boundary (g.levels k)) :
        HEq ((C.paddingMapAt (g.levels k) u hu).reindexTarget
          (congrArg C.retained (g.consecutive k).symm))
          ((C.paddingMapAt (g.levels k) z hz).reindexTarget
          (congrArg C.retained (g.consecutive k).symm)) := by
      subst z
      rfl
    exact aux _ _ (h k (Nat.lt_succ_self k)) _ _

theorem preMap_heq_of_prefix (v : C.BlockWords g) (k : Nat)
    (h : ∀ j < k, w.word j = v.word j) : HEq (w.preMap k) (v.preMap k) := by
  have hs := w.source_eq_of_prefix v k h
  have hb := w.before_heq_of_prefix v k h
  let f := binaryOrdered.liftCompressedAbsolute concreteBinaryModel.boringSystem
    C.jump C.jump_pos (g.block k).source (g.block k).gap (g.block k).map
  have aux {s t : Nat} (e : s = t)
      (A : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem s (C.retained (g.block k).source))
      (D : binaryOrdered.AbsoluteFullMap concreteBinaryModel.boringSystem t (C.retained (g.block k).source))
      (hAD : HEq A D) : HEq (A.compose f) (D.compose f) := by
    subst t
    cases hAD
    rfl
  exact aux hs (w.before k) (v.before k) hb

end BlockWords
end DenseCoding
end BoringMilliken.PosetWords
