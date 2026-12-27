import BoringMilliken.CompressedTailLift
import BoringMilliken.HomogeneousRestriction
import BoringMilliken.ProductFailureSchedule

/-! # Lifting homogeneous witnesses to the original forest -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem ancestor_cast (m : Nat) {s t : Nat} (h : s = t)
    (x : (O.toLevelEvolution B).RootTuple m)
    (y : (O.toLevelEvolution B).RootTuple s) :
    (∀ a, T.Ancestor (O.enum m (x a)) (O.enum s (y a))) ↔
    (∀ a, T.Ancestor (O.enum m (x a)) (O.enum t ((RootTuple.castLevel h y) a))) := by
  cases h
  rfl

/-- A homogeneous witness in the actual compressed forest lifts to an
original-forest witness at the corresponding source level and same colour. -/
theorem compressedOriginal_hasHomogeneous {κ : Type u}
    (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) (m : Nat)
    (base : (O.toLevelEvolution B).BoringRootTuple (retainedLevel 0 jump m))
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (t : Nat) (c : κ)
    (hc : RootTuple.HasHomogeneous
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj))
      ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj)) m
      (O.originalCompressedRootTupleEquiv B jump hj m base)
      (O.compressedOriginalRootColour B jump hj colour) t c) :
    RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B)
      (retainedLevel 0 jump m) base colour
      (retainedLevel 0 jump (m + t) - retainedLevel 0 jump m) c := by
  let E := O.toLevelEvolution B
  let C := (O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)
  let L := retainedLevel 0 jump
  let p := L m
  let b := m + t
  let s := L b
  let delta := s - p
  have hp : p ≤ s := (retainedLevel_strict 0 jump hj).monotone (Nat.le_add_right m t)
  have hlev : p + delta = s := Nat.add_sub_of_le hp
  obtain ⟨h, Q, hQ, hh⟩ := hc
  let q := retainedLevel 0 (fun k => jump (b + k)) h
  obtain ⟨P, hP, hpends⟩ := O.compressedTail_lift B jump hj b Q (fun _ => True) h hQ
  let he : E.tail (p + delta) = E.tail s := congrArg E.tail hlev
  let R : (E.tail (p + delta)).PathFamily := he.symm ▸ P
  have hR : R.Boring (fun _ => True) q := transport_path_boring_full he P q hP
  have hends (a : Fin (E.width (p + delta))) :
      HEq (R.node a q) (Q.node (castIndex E hlev a) h) := by
    have ha := (castIndex_heq E hlev a).symm
    exact (transport_path_node he P a (castIndex E hlev a) ha q).trans
      (hpends (castIndex E hlev a) trivial)
  have hfinal : (p + delta) + q = L (b + h) := by
    have hs : L (b + h) = s + q :=
      (retainedLevel_shift 0 jump b h).trans (retainedLevel_add s (fun k => jump (b + k)) h)
    exact (congrArg (fun z => z + q) hlev).trans hs.symm
  refine ⟨q, R, hR, ?_⟩
  intro y hy
  let ys := RootTuple.castBoringLevel hlev y
  let yc := O.originalCompressedRootTupleEquiv B jump hj b ys
  have hyc : RootTuple.Extends C
      ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj))
      (O.originalCompressedRootTupleEquiv B jump hj m base).1 yc.1 := by
    apply (O.compressedRootTuple_extends_iff_original_ancestor B jump hj base.1 ys.1).2
    apply (O.ancestor_cast B p hlev base.1 y.1).1
    intro a
    have ha := O.shifted_root_ancestor B p delta (y.1 a)
    change T.Ancestor (O.enum p (((O.parentEdges B).tail p).root delta (y.1 a)))
      (O.enum (p + delta) (y.1 a)) at ha
    rw [hy a] at ha
    exact ha
  have hc' := hh yc hyc
  have himage : RootTuple.castBoringLevel hfinal (RootTuple.image E y R hR) =
      (O.originalCompressedRootTupleEquiv B jump hj (b + h)).symm
        (RootTuple.image C yc Q hQ) := by
    apply Subtype.ext
    funext a
    apply eq_of_heq
    have hcast := RootTuple.castLevel_apply_heq hfinal (RootTuple.image E y R hR).1 a
    have hind : castIndex E hlev (y.1 a) = yc.1 a := by
      apply eq_of_heq
      exact (castIndex_heq E hlev (y.1 a)).trans
        (RootTuple.castLevel_apply_heq hlev y.1 a).symm
    exact hcast.trans ((hends (y.1 a)).trans (heq_of_eq (congrArg (fun z => Q.node z h) hind)))
  change colour (L (b + h))
    ((O.originalCompressedRootTupleEquiv B jump hj (b + h)).symm (RootTuple.image C yc Q hQ)) = c at hc'
  change colour ((p + delta) + q) (RootTuple.image E y R hR) = c
  rw [← RootTuple.colour_cast E colour hfinal (RootTuple.image E y R hR), himage]
  exact hc'

/-- The same lifting statement in terms of actual boring products and full
endpoint maps, with the original product colouring. -/
theorem compressedOriginal_productHasHomogeneous {κ : Type u}
    (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) (m : Nat)
    (base : O.BoringProductTuple B (retainedLevel 0 jump m))
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) (t : Nat) (c : κ)
    (hc : (O.compressedOrdered B jump hj).ProductEndpointHasHomogeneous
      (O.compressedBoringSystem B jump hj) m
      (O.originalCompressedBoringProductEquiv B jump hj m base)
      (O.compressedOriginalProductColour B jump hj colour) t c) :
    O.ProductEndpointHasHomogeneous B (retainedLevel 0 jump m) base colour
      (retainedLevel 0 jump (m + t) - retainedLevel 0 jump m) c := by
  let O' := O.compressedOrdered B jump hj
  let B' := O.compressedBoringSystem B jump hj
  let v := O.originalCompressedBoringProductEquiv B jump hj m base
  let cc := O.compressedOriginalProductColour B jump hj colour
  have hr := ((O'.endpointHasHomogeneous_iff B' m (O'.boringProductRootEquiv B' m v)
    (O'.productColourToRoots B' cc) t c).1
    ((O'.productEndpointHasHomogeneous_iff_root B' m v cc t c).1 hc))
  have hbase : O'.boringProductRootEquiv B' m v =
      O.originalCompressedRootTupleEquiv B jump hj m
        (O.boringProductRootEquiv B (retainedLevel 0 jump m) base) := by
    simp [v, O', B', originalCompressedBoringProductEquiv]
  have hcolour : O'.productColourToRoots B' cc =
      O.compressedOriginalRootColour B jump hj (O.productColourToRoots B colour) := by
    funext n x
    simp [cc, O', B', productColourToRoots, compressedOriginalProductColour,
      compressedOriginalRootColour, originalCompressedBoringProductEquiv]
  rw [hbase, hcolour] at hr
  have hout := O.compressedOriginal_hasHomogeneous B jump hj m
    (O.boringProductRootEquiv B (retainedLevel 0 jump m) base)
    (O.productColourToRoots B colour) t c hr
  exact (O.productEndpointHasHomogeneous_iff_root B _ base colour _ c).2
    ((O.endpointHasHomogeneous_iff B _ _ _ _ c).2 hout)

private theorem productHomogeneous_level_cast {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    {f g : Nat → Nat} (h : f = g) (m k : Nat)
    (v : O.BoringProductTuple B (f m)) (c : κ)
    (hv : O.ProductEndpointHasHomogeneous B (f m) v colour (f k - f m) c) :
    O.ProductEndpointHasHomogeneous B (g m) (congrFun h m ▸ v) colour (g k - g m) c := by
  cases h
  exact hv

/-- If every retained-level compression has a homogeneous product map from
some strictly later source level, the original colouring has the dense
conclusion. This is the failure-schedule contradiction; supplying the
compressed-forest hypothesis from the manuscript's SD statement is separate. -/
theorem productDense_of_compressed_witnesses {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hthin : ∀ (jump : Nat → Nat) (hj : ∀ n, 0 < jump n),
      ∃ (m : Nat) (base : (O.compressedOrdered B jump hj).BoringProductTuple
        (O.compressedBoringSystem B jump hj) m) (t : Nat) (c : κ),
        0 < t ∧ (O.compressedOrdered B jump hj).ProductEndpointHasHomogeneous
          (O.compressedBoringSystem B jump hj) m base
          (O.compressedOriginalProductColour B jump hj colour) t c) :
    O.ProductDenseConclusion B colour := by
  classical
  by_contra hn
  obtain ⟨levels, hzero, hstrict, hfail⟩ := O.productFailureSchedule_of_notDense B colour hn
  let jump := fun n => levels (n + 1) - levels n
  have hj : ∀ n, 0 < jump n := by
    intro n
    have h := hstrict (show n < n + 1 by omega)
    change 0 < levels (n + 1) - levels n
    omega
  have hlevels : retainedLevel 0 jump = levels := by
    simpa only [hzero] using retainedLevel_reconstruct levels hstrict
  obtain ⟨m, base, t, c, ht, hc⟩ := hthin jump hj
  let v := (O.originalCompressedBoringProductEquiv B jump hj m).symm base
  have hc' : (O.compressedOrdered B jump hj).ProductEndpointHasHomogeneous
      (O.compressedBoringSystem B jump hj) m
      (O.originalCompressedBoringProductEquiv B jump hj m v)
      (O.compressedOriginalProductColour B jump hj colour) t c := by
    simpa only [v, Equiv.apply_symm_apply] using hc
  have hout := O.compressedOriginal_productHasHomogeneous B jump hj m v colour t c hc'
  have hx : O.ProductEndpointHasHomogeneous B (levels m)
      (congrFun hlevels m ▸ v) colour (levels (m + t) - levels m) c :=
    O.productHomogeneous_level_cast B colour hlevels m (m + t) v c hout
  exact hfail m (m + t) (by omega) (congrFun hlevels m ▸ v) c hx

end OrderedForest

/-- The somewhere-dense statement for a fixed dimension and colour type,
quantified over actual ambient forests, their ordered boring systems and all
colourings of their boring products. -/
def ProductSomewhereDenseStatement (d : Nat) (κ : Type u) : Prop :=
  ∀ (T : Forest d) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ),
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (t : Nat) (c : κ),
      0 < t ∧ O.ProductEndpointHasHomogeneous B m base colour t c

/-- The corresponding dense statement in the same forest interface. -/
def ProductDenseStatement (d : Nat) (κ : Type u) : Prop :=
  ∀ (T : Forest d) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ),
    O.ProductDenseConclusion B colour

/-- In the actual ordered-forest interface, the somewhere-dense statement
implies the dense statement for each fixed dimension and finite colour type. -/
theorem productSomewhereDense_implies_dense {d : Nat} {κ : Type u} [Fintype κ]
    (hsd : ProductSomewhereDenseStatement d κ) : ProductDenseStatement d κ := by
  intro T O B colour
  apply O.productDense_of_compressed_witnesses B colour
  intro jump hj
  exact hsd _ (O.compressedOrdered B jump hj) (O.compressedBoringSystem B jump hj)
    (O.compressedOriginalProductColour B jump hj colour)

end BoringMilliken
