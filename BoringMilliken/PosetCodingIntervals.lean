import BoringMilliken.PosetCodingCoherence
import BoringMilliken.SchemeIntervalAssembly

/-! # Exact interval regrouping for coding lifts

Crossing a split of a decorated scheme is the same as crossing the
corresponding compressed basic choice, with the pre- and post-split
maps on the outside of the interval.
-/
namespace BoringMilliken.PosetWords
open OrderedForest
namespace DenseCoding.BlockWords
variable {C : DenseCoding} {g : C.CompressedScheme} (w : C.BlockWords g)

noncomputable def splitChoice (j : Nat)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j)) :
    binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.split j) :=
  w.lift_levels j ▸ q

theorem splitChoice_val (j : Nat) (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j))
    (x : Fin (binaryOrdered.width (w.lift.levels j))) (y : Fin (binaryOrdered.width (w.split j)))
    (h : x.val = y.val) : (q.image x).val = ((w.splitChoice j q).image y).val := by
  have aux {s t : Nat} (e : s = t)
      (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem s)
      (x : Fin (binaryOrdered.width s)) (y : Fin (binaryOrdered.width t))
      (h : x.val = y.val) : (q.image x).val =
        ((e ▸ q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem t).image y).val := by
    subst t
    have hx : x = y := Fin.ext h
    subst y
    rfl
  exact aux (w.lift_levels j) q x y h

/-- A compressed choice for every omitted split of the lifted scheme. -/
noncomputable def sampleChoice (j : Nat)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j)) :
    C.compressedOrdered.BasicChoice C.compressedBoring (g.levels j) :=
  Classical.choose (C.exists_compressedBasicChoice (g.levels j) (w.word j) (w.length_eq j) (w.splitChoice j q))

theorem sampleChoice_image (j : Nat)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j))
    (x : Fin (C.compressedOrdered.width (g.levels j))) :
    (w.sampleChoice j q).image x =
      (C.paddingMapAt (g.levels j) (w.word j) (w.length_eq j)).image
        ((w.splitChoice j q).image ((C.codingMapAt (g.levels j) (w.word j) (w.length_eq j)).image x)) :=
  Classical.choose_spec (C.exists_compressedBasicChoice (g.levels j) (w.word j) (w.length_eq j) (w.splitChoice j q)) x

theorem lift_block_val (j : Nat) (x : Fin (binaryOrdered.width (w.source j))) :
    ((w.lift.block j).map.image x).val =
      ((C.codingMapAt (g.levels j) (w.word j) (w.length_eq j)).image
        ((g.block j).map.image ((w.before j).image x))).val := by
  have h := congrArg Fin.val (w.blockMap_image j x)
  exact (castLevel_val (w.blockMap j).finish_eq ((w.blockMap j).map.image x)).symm.trans h

theorem before_succ_val (j : Nat) (x : Fin (binaryOrdered.width (w.split j+1))) :
    ((w.before (j+1)).image x).val =
      ((C.paddingMapAt (g.levels j) (w.word j) (w.length_eq j)).image x).val := by
  let e := C.paddingMapAt (g.levels j) (w.word j) (w.length_eq j)
  let h := congrArg C.retained (g.consecutive j).symm
  exact (congrArg Fin.val (AbsoluteFullMap.reindexTarget_image e h x)).trans (castLevel_val h _)

/-- The finite interval diagram. It holds for every source node, not just
the coding pair used to choose the decoration. -/
theorem runInterval_val (q : ∀ j, binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j))
    (a k : Nat) (x : Fin (binaryOrdered.width (w.source a))) :
    ((w.lift.runInterval q a k).image x).val =
      ((C.codingMapAt (g.levels (a+k)) (w.word (a+k)) (w.length_eq (a+k))).image
        ((g.runInterval (fun j => w.sampleChoice j (q j)) a k).image ((w.before a).image x))).val := by
  let Q := fun j => w.sampleChoice j (q j)
  let y := (w.before a).image x
  induction k with
  | zero =>
    exact (congrArg Fin.val (w.lift.runInterval_zero_image q a x)).trans
      ((w.lift_block_val a x).trans
        (congrArg (fun z => ((C.codingMapAt (g.levels a) (w.word a) (w.length_eq a)).image z).val)
          (g.runInterval_zero_image Q a y).symm))
  | succ k ih =>
    let j := a+k
    let l := (w.lift.runInterval q a k).image x
    let r := (g.runInterval Q a k).image y
    let dj := C.codingMapAt (g.levels j) (w.word j) (w.length_eq j)
    let ej := C.paddingMapAt (g.levels j) (w.word j) (w.length_eq j)
    let dn := C.codingMapAt (g.levels (j+1)) (w.word (j+1)) (w.length_eq (j+1))
    let l' : Fin (binaryOrdered.width (w.source (j+1))) :=
      binaryOrdered.castLevel (w.lift.consecutive j).symm ((q j).image l)
    let r' : Fin (C.compressedOrdered.width (g.block (j+1)).source) :=
      C.compressedOrdered.castLevel (g.consecutive j).symm ((Q j).image r)
    have hq := w.splitChoice_val j (q j) l (dj.image r) ih
    have hleft : l'.val = ((w.splitChoice j (q j)).image (dj.image r)).val :=
      (castLevel_val (w.lift.consecutive j).symm _).trans hq
    have heq : l' = (w.splitChoice j (q j)).image (dj.image r) := Fin.ext hleft
    have hp : ((w.before (j+1)).image l').val = r'.val := by
      have hh := w.before_succ_val j l'
      have hQ := w.sampleChoice_image j (q j) r
      exact hh.trans ((congrArg (fun z => (ej.image z).val) heq).trans
        ((congrArg Fin.val hQ).symm.trans (castLevel_val (O := C.compressedOrdered) (g.consecutive j).symm _).symm))
    have hpr : (w.before (j+1)).image l' = r' := Fin.ext hp
    have hl := w.lift.runInterval_succ_image q a k x
    have hlb := w.lift.boundaryAbsolute_image j ((q j).image l)
    have hr := g.runInterval_succ_image Q a k y
    have hrb := g.boundaryAbsolute_image j ((Q j).image r)
    have hmid := w.lift_block_val (j+1) l'
    exact (congrArg Fin.val hl).trans ((congrArg Fin.val hlb).trans
      (hmid.trans ((congrArg (fun z => (dn.image ((g.block (j+1)).map.image z)).val) hpr).trans
        ((congrArg (fun z => (dn.image z).val) hrb.symm).trans
          (congrArg (fun z => (dn.image z).val) hr.symm)))))

theorem intervalMap_val (q : ∀ j, binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j))
    (a b : Nat) (hab : a ≤ b) (x : Fin (binaryOrdered.width (w.source a))) :
    ((w.lift.intervalMap q a b hab).image x).val =
      ((C.codingMapAt (g.levels b) (w.word b) (w.length_eq b)).image
        ((g.intervalMap (fun j => w.sampleChoice j (q j)) a b hab).image ((w.before a).image x))).val := by
  let Q := fun j => w.sampleChoice j (q j)
  let y := (w.before a).image x
  have he : a+(b-a) = b := by omega
  have h := w.runInterval_val q a (b-a) x
  have hl := congrArg Fin.val
    (AbsoluteFullMap.reindexTarget_image (w.lift.runInterval q a (b-a)) (congrArg w.lift.levels he) x)
  have hc := castLevel_val (congrArg w.lift.levels he) ((w.lift.runInterval q a (b-a)).image x)
  have aux (i b : Nat) (e : i = b) (z : Fin (C.compressedOrdered.width (g.levels i))) :
      ((C.codingMapAt (g.levels i) (w.word i) (w.length_eq i)).image z).val =
        ((C.codingMapAt (g.levels b) (w.word b) (w.length_eq b)).image
          (C.compressedOrdered.castLevel (congrArg g.levels e) z)).val := by
    subst b
    rfl
  exact hl.trans (hc.trans (h.trans
    ((aux (a+(b-a)) b he ((g.runInterval Q a (b-a)).image y)).trans
      (congrArg (fun z => ((C.codingMapAt (g.levels b) (w.word b) (w.length_eq b)).image z).val)
        (AbsoluteFullMap.reindexTarget_image (g.runInterval Q a (b-a)) (congrArg g.levels he) y).symm))))

end DenseCoding.BlockWords
end BoringMilliken.PosetWords
