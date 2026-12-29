import BoringMilliken.PosetCodingIntervals

/-! # Factoring relative coding schemes through the compressed scheme -/
namespace BoringMilliken.OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace ExtensionBlock

/-- An extensionality criterion on the ordered endpoint indices, avoiding
transports in the displayed equality of full maps. -/
theorem ext_image_val (A D : O.ExtensionBlock B)
    (hs : A.source = D.source) (ht : A.finish = D.finish)
    (h : ∀ x, (A.map.image x).val = (D.map.image (O.castLevel hs x)).val) : A = D := by
  cases A with
  | mk s k F =>
    cases D with
    | mk t l G =>
      change s = t at hs
      subst t
      have hh : k = l := by change s+k = s+l at ht; omega
      subst l
      have he : F = G := FullExtensionMap.ext_image (funext (fun x => Fin.ext (h x)))
      subst G
      rfl

end ExtensionBlock
end BoringMilliken.OrderedForest

namespace BoringMilliken.PosetWords
open OrderedForest
namespace DenseCoding.BlockWords
variable {C : DenseCoding} {g : C.CompressedScheme} (w : C.BlockWords g)

variable (μ : Nat → Nat) (hμ : StrictMono μ)
    (q : ∀ (_k : Nat) (j : Nat), binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j))

noncomputable def intervalCompressed : C.CompressedScheme :=
  g.intervalScheme μ hμ (fun k j => w.sampleChoice j (q k j))

/-- The selected words of the retained blocks in the original lift. -/
noncomputable def intervalWords : C.BlockWords (w.intervalCompressed μ hμ q) where
  word k := w.word (μ k)
  length_eq k := (w.length_eq (μ k)).trans
    (congrArg C.boundary (g.intervalScheme_levels μ hμ _ k)).symm

theorem intervalWords_source (k : Nat) :
    (w.intervalWords μ hμ q).source k = w.source (FullScheme.firstIndex μ k) := by
  cases k <;> rfl

theorem intervalWords_before_val (k : Nat)
    (x : Fin (binaryOrdered.width ((w.intervalWords μ hμ q).source k)))
    (y : Fin (binaryOrdered.width (w.source (FullScheme.firstIndex μ k))))
    (he : x.val = y.val) :
    (((w.intervalWords μ hμ q).before k).image x).val =
      ((w.before (FullScheme.firstIndex μ k)).image y).val := by
  let v := w.intervalWords μ hμ q
  let h := w.intervalCompressed μ hμ q
  cases k with
  | zero =>
    have aux (t : Nat) (e : 0 = t) (x : Fin (binaryOrdered.width 0)) :
        (((AbsoluteFullMap.ofMap (FullExtensionMap.identity (O := binaryOrdered)
          (B := concreteBinaryModel.boringSystem) 0)).reindexTarget e).image x).val = x.val := by
      subst t
      have h := (FullExtensionMap.identity (O := binaryOrdered)
        (B := concreteBinaryModel.boringSystem) 0).map.paths_agree concreteBinaryModel.boringSystem x _ rfl
      exact congrArg Fin.val h
    exact (aux _ _ x).trans (he.trans (aux _ _ y).symm)
  | succ k =>
    have hx : x = y := Fin.ext he
    have hv := v.before_succ_val k x
    have hw := w.before_succ_val (μ k) y
    have hi : h.levels k = g.levels (μ k) := g.intervalScheme_levels μ hμ _ k
    have aux (i j : Nat) (e : i = j) (u : Word) (hu : u.length = C.boundary i)
        (hv : u.length = C.boundary j) (z : Fin (binaryOrdered.width (C.target u+1))) :
        ((C.paddingMapAt i u hu).image z).val = ((C.paddingMapAt j u hv).image z).val := by
      subst j
      rfl
    exact hv.trans ((aux _ _ hi (w.word (μ k)) _ _ x).trans
      ((congrArg (fun z => ((C.paddingMapAt (g.levels (μ k)) (w.word (μ k)) (w.length_eq (μ k))).image z).val) hx).trans hw.symm))

/-- All full block endpoints of the decorated compressed interval scheme
coincide with the actual run through the original lift. -/
theorem intervalWords_block_val (k : Nat)
    (x : Fin (binaryOrdered.width ((w.intervalWords μ hμ q).source k)))
    (y : Fin (binaryOrdered.width (w.source (FullScheme.firstIndex μ k))))
    (he : x.val = y.val) :
    (((w.intervalWords μ hμ q).lift.block k).map.image x).val =
      ((w.lift.intervalMap (q k) (FullScheme.firstIndex μ k) (μ k) (by
        cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact hμ (Nat.lt_succ_self k))).image y).val := by
  let v := w.intervalWords μ hμ q
  let h := w.intervalCompressed μ hμ q
  let a := FullScheme.firstIndex μ k
  let b := μ k
  have hab : a ≤ b := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact hμ (Nat.lt_succ_self k)
  let H := g.intervalMap (fun j => w.sampleChoice j (q k j)) a b hab
  have hbefore := w.intervalWords_before_val μ hμ q k x y he
  have heq : (v.before k).image x = (w.before a).image y := Fin.ext hbefore
  have hlevel : h.levels k = g.levels b := g.intervalScheme_levels μ hμ _ k
  have hend : H.toBlock.finish = g.levels b := H.finish_eq
  have hmap : ((h.block k).map.image ((v.before k).image x)).val =
      (H.image ((w.before a).image y)).val := by
    change (H.map.image ((v.before k).image x)).val = _
    exact (congrArg (fun z => (H.map.image z).val) heq).trans
      (castLevel_val (O := C.compressedOrdered) H.finish_eq _).symm
  have aux (i j : Nat) (e : i = j) (u : Word) (hu : u.length = C.boundary i)
      (hv : u.length = C.boundary j) (z : Fin (C.compressedOrdered.width i))
      (z' : Fin (C.compressedOrdered.width j)) (he : z.val = z'.val) :
      ((C.codingMapAt i u hu).image z).val = ((C.codingMapAt j u hv).image z').val := by
    subst j
    have hz : z = z' := Fin.ext he
    subst z'
    rfl
  have hval := aux _ _ hlevel (w.word b) (v.length_eq k) (w.length_eq b) _ _ hmap
  exact (v.lift_block_val k x).trans (hval.trans (w.intervalMap_val (q k) a b hab y).symm)

/-- Every relative full scheme of a lift has an exact lift presentation
over a relative compressed scheme. No coding-preservation assumption
is needed for this structural factorization. -/
theorem exists_relativeLift (f : BinaryScheme) (hf : f.RangeSubscheme w.lift) :
    ∃ (h : C.CompressedScheme) (v : C.BlockWords h), h.RangeSubscheme g ∧ f = v.lift := by
  obtain ⟨μ,hμ,hc⟩ := FullScheme.rangeSubscheme_iff_composition.mp hf
  let c k := Classical.choice (hc k)
  let q (k j : Nat) : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (w.lift.levels j) :=
    if e : FullScheme.firstIndex μ k ≤ j ∧ j < μ k then (c k).basic j e.1 e.2
    else concreteBinaryModel.bitChoice (fun _ => 0) (fun _ _ _ => le_rfl)
  let h := w.intervalCompressed μ hμ q
  let v := w.intervalWords μ hμ q
  refine ⟨h,v,g.intervalScheme_refines μ hμ _,?_⟩
  apply FullScheme.ext_block
  funext k
  have hs : (f.block k).source = (v.lift.block k).source :=
    (c k).source_eq.trans ((w.intervalWords_source μ hμ q k).symm)
  have ht : (f.block k).finish = (v.lift.block k).finish :=
    (c k).finish_eq.trans ((w.lift_levels (μ k)).trans (v.lift_levels k).symm)
  apply ExtensionBlock.ext_image_val _ _ hs ht
  intro x
  have hq : ∀ j (ha : FullScheme.firstIndex μ k ≤ j) (hb : j < μ k), q k j = (c k).basic j ha hb := by
    intro j ha hb
    exact dite_eq_left ⟨ha,hb⟩
  have e := FullScheme.IntervalComposition.intervalMap_val w.lift (c k) (q k) hq x
  let y := binaryOrdered.castLevel (c k).source_eq x
  let z := binaryOrdered.castLevel hs x
  have hh : z.val = y.val := (castLevel_val hs x).trans (castLevel_val (c k).source_eq x).symm
  exact e.symm.trans (w.intervalWords_block_val μ hμ q k z y hh).symm

end DenseCoding.BlockWords
end BoringMilliken.PosetWords
