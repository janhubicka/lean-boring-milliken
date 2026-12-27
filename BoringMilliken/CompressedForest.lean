import BoringMilliken.ForestThinning
import BoringMilliken.ForestTuples
import Milliken.GeneralTree.CompressedSourceRank
import Milliken.GeneralTree.Identity
import BoringMilliken.SafetyTransport
import BoringMilliken.RelabelEvolution

/-! # Actual forests on retained levels

Instantiate Milliken's full selected-source compression in each coordinate
of a forest. These equivalences concern the actual ambient nodes and ancestry;
transporting the ordered boring system and homogeneous witnesses is separate.
-/

namespace BoringMilliken
open Milliken
open Milliken.GeneralTree

namespace CompressedSourceBridge
open Milliken.GeneralTree.CompressedSourceSelection
variable {U : AmbientTree} (S : StrongSubtree U)
  (f : Milliken.GeneralTree.CompressedSourceSelection)

/-- Compressed ambient level n is exactly the full source frontier f(n). -/
noncomputable def levelEquiv (n : Nat) :
    {z : compressedAmbientTree S f // (compressedAmbientTree S f).level z = n} ≃
      NodeAt S f n where
  toFun z := by
    have hn : z.1.1 = n := (compressedAmbient_level_eq_index S f z.1).symm.trans z.2
    exact ⟨z.1.2.1, by simpa only [hn] using z.1.2.2⟩
  invFun x := ⟨⟨n, x⟩, compressedAmbient_level_eq_index S f ⟨n, x⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply nodeValue_injective S f
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- On the identity strong tree a selected source frontier is an actual ambient level. -/
def identityLevelEquiv (n : Nat) :
    NodeAt (identityStrongSubtree U) f n ≃ {x : U // U.level x = f.indices n} where
  toFun x := ⟨x.1, x.2.2⟩
  invFun x := ⟨x.1, ⟨Set.mem_univ _, x.2⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- The compressed identity level is the corresponding retained ambient level. -/
noncomputable def ambientLevelEquiv (n : Nat) :
    {z : compressedAmbientTree (identityStrongSubtree U) f //
      (compressedAmbientTree (identityStrongSubtree U) f).level z = n} ≃
      {x : U // U.level x = f.indices n} :=
  (levelEquiv (identityStrongSubtree U) f n).trans (identityLevelEquiv f n)

theorem ambientLevelEquiv_le_iff {n m : Nat}
    (x : {z : compressedAmbientTree (identityStrongSubtree U) f //
      (compressedAmbientTree (identityStrongSubtree U) f).level z = n})
    (y : {z : compressedAmbientTree (identityStrongSubtree U) f //
      (compressedAmbientTree (identityStrongSubtree U) f).level z = m}) :
    x.1 ≤ y.1 ↔ (ambientLevelEquiv f n x).1 ≤ (ambientLevelEquiv f m y).1 := by
  exact node_le_iff (identityStrongSubtree U) f x.1 y.1

theorem ambientLevelEquiv_covBy_iff {n : Nat}
    (x : {z : compressedAmbientTree (identityStrongSubtree U) f //
      (compressedAmbientTree (identityStrongSubtree U) f).level z = n})
    (y : {z : compressedAmbientTree (identityStrongSubtree U) f //
      (compressedAmbientTree (identityStrongSubtree U) f).level z = n + 1}) :
    x.1 ⋖ y.1 ↔ (ambientLevelEquiv f n x).1 ≤ (ambientLevelEquiv f (n + 1) y).1 := by
  have hx : x.1.1 = n := (compressedAmbient_level_eq_index _ f x.1).symm.trans x.2
  have hy : y.1.1 = n + 1 := (compressedAmbient_level_eq_index _ f y.1).symm.trans y.2
  have hc := node_covBy_iff (identityStrongSubtree U) f x.1 y.1
  constructor
  · intro h
    exact (ambientLevelEquiv_le_iff f x y).1 (hc.1 h).1
  · intro h
    apply hc.2
    refine ⟨(ambientLevelEquiv_le_iff f x y).2 h, ?_⟩
    omega

end CompressedSourceBridge

namespace Forest
variable {d : Nat} (T : Forest d)

/-- Use any increasing sequence beginning at level zero. -/
def retention (levels : Nat → Nat) (zero : levels 0 = 0) (strict : StrictMono levels) :
    Milliken.GeneralTree.CompressedSourceSelection := ⟨levels, zero, strict⟩

/-- The actual compressed forest retains every original node at each level. -/
noncomputable def compressed (levels : Nat → Nat) (zero : levels 0 = 0) (strict : StrictMono levels) : Forest d :=
  fun i => Milliken.GeneralTree.CompressedSourceSelection.compressedAmbientTree (identityStrongSubtree (T i)) (retention levels zero strict)

/-- Equivalence of entire disjoint-union levels, preserving component labels. -/
noncomputable def compressedLevelEquiv (levels : Nat → Nat) (zero : levels 0 = 0)
    (strict : StrictMono levels) (n : Nat) :
    (T.compressed levels zero strict).Level n ≃ T.Level (levels n) where
  toFun x := ⟨x.1, CompressedSourceBridge.ambientLevelEquiv (retention levels zero strict) n x.2⟩
  invFun x := ⟨x.1, (CompressedSourceBridge.ambientLevelEquiv (retention levels zero strict) n).symm x.2⟩
  left_inv x := by
    rcases x with ⟨i, x⟩
    let e := CompressedSourceBridge.ambientLevelEquiv (U := T i) (retention levels zero strict) n
    change (⟨i, e.symm (e x)⟩ : (T.compressed levels zero strict).Level n) = ⟨i, x⟩
    exact congrArg (fun z => (⟨i, z⟩ : (T.compressed levels zero strict).Level n)) (e.symm_apply_apply x)
  right_inv x := by
    rcases x with ⟨i, x⟩
    let e := CompressedSourceBridge.ambientLevelEquiv (U := T i) (retention levels zero strict) n
    change (⟨i, e (e.symm x)⟩ : T.Level (levels n)) = ⟨i, x⟩
    exact congrArg (fun z => (⟨i, z⟩ : T.Level (levels n))) (e.apply_symm_apply x)

/-- Equivalence of synchronized products at corresponding levels. -/
noncomputable def compressedProductEquiv (levels : Nat → Nat) (zero : levels 0 = 0)
    (strict : StrictMono levels) (n : Nat) :
    (T.compressed levels zero strict).ProductLevel n ≃ T.ProductLevel (levels n) where
  toFun x i := CompressedSourceBridge.ambientLevelEquiv (retention levels zero strict) n (x i)
  invFun x i := (CompressedSourceBridge.ambientLevelEquiv (retention levels zero strict) n).symm (x i)
  left_inv x := by funext i; exact Equiv.symm_apply_apply _ _
  right_inv x := by funext i; exact Equiv.apply_symm_apply _ _

/-- Compressed forest ancestry is precisely ambient forest ancestry. -/
theorem compressedLevelEquiv_ancestor_iff (levels : Nat → Nat) (zero : levels 0 = 0)
    (strict : StrictMono levels) {n m : Nat}
    (x : (T.compressed levels zero strict).Level n)
    (y : (T.compressed levels zero strict).Level m) :
    (T.compressed levels zero strict).Ancestor x y ↔
      T.Ancestor (T.compressedLevelEquiv levels zero strict n x)
        (T.compressedLevelEquiv levels zero strict m y) := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · rintro ⟨hij, hxy⟩
    cases hij
    refine ⟨rfl, ?_⟩
    exact (CompressedSourceBridge.ambientLevelEquiv_le_iff (retention levels zero strict) x y).1 hxy
  · rintro ⟨hij, hxy⟩
    cases hij
    refine ⟨rfl, ?_⟩
    exact (CompressedSourceBridge.ambientLevelEquiv_le_iff (retention levels zero strict) x y).2 hxy

end Forest
end BoringMilliken


namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Put the original level order on the actual compressed forest. -/
noncomputable def compressedOrdered (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    OrderedForest (T.compressed (retainedLevel 0 jump) rfl (retainedLevel_strict 0 jump hj)) where
  width n := O.width (retainedLevel 0 jump n)
  enum n := (O.enum (retainedLevel 0 jump n)).trans
    (T.compressedLevelEquiv (retainedLevel 0 jump) rfl (retainedLevel_strict 0 jump hj) n).symm
  coherent := by
    intro n x y hxy a b
    let L := retainedLevel 0 jump
    let hs : StrictMono L := retainedLevel_strict 0 jump hj
    let C : Forest d := T.compressed L rfl hs
    let E (k : Nat) := T.compressedLevelEquiv L rfl hs k
    let px : C.Level n := (E n).symm (O.enum (L n) x)
    let py : C.Level n := (E n).symm (O.enum (L n) y)
    let ax : C.Level (n + 1) := C.nextNode px a
    let byy : C.Level (n + 1) := C.nextNode py b
    let ai : Fin (O.width (L (n + 1))) := (O.enum (L (n + 1))).symm ((E (n + 1)) ax)
    let bi : Fin (O.width (L (n + 1))) := (O.enum (L (n + 1))).symm ((E (n + 1)) byy)
    have ha0 : T.Ancestor ((E n) px) ((E (n + 1)) ax) :=
      (T.compressedLevelEquiv_ancestor_iff L rfl hs px ax).1 (C.ancestor_next px a)
    have hb0 : T.Ancestor ((E n) py) ((E (n + 1)) byy) :=
      (T.compressedLevelEquiv_ancestor_iff L rfl hs py byy).1 (C.ancestor_next py b)
    have ha : T.Ancestor (O.enum (L n) x) (O.enum (L (n + 1)) ai) := by
      have hpx : (E n) px = O.enum (L n) x := (E n).apply_symm_apply _
      have hax : O.enum (L (n + 1)) ai = (E (n + 1)) ax := (O.enum (L (n + 1))).apply_symm_apply _
      rw [← hpx, hax]
      exact ha0
    have hb : T.Ancestor (O.enum (L n) y) (O.enum (L (n + 1)) bi) := by
      have hpy : (E n) py = O.enum (L n) y := (E n).apply_symm_apply _
      have hby : O.enum (L (n + 1)) bi = (E (n + 1)) byy := (O.enum (L (n + 1))).apply_symm_apply _
      rw [← hpy, hby]
      exact hb0
    let av := O.thin_child_of_ancestor B 0 jump n x ai ha
    let bv := O.thin_child_of_ancestor B 0 jump n y bi hb
    have hord := (O.thinEvolution B 0 jump).target_order n x y hxy av bv
    change ai < bi at hord
    exact hord

end OrderedForest
end BoringMilliken


namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest d)

/-- On consecutive levels a descendant is the endpoint of a unique child. -/
theorem exists_child_of_ancestor {k : Nat} (x : T.Level k) (z : T.Level (k + 1))
    (h : T.Ancestor x z) : ∃ a : T.ChildAt x, T.nextNode x a = z := by
  let p := T.parentChild z
  have hpz : T.nextNode p.1 p.2 = z := (T.childEquiv k).apply_symm_apply z
  have hpa : T.Ancestor p.1 z := by
    have hh := T.ancestor_next p.1 p.2
    rw [hpz] at hh
    exact hh
  have hp : p.1 = x := T.ancestor_unique p.1 x z hpa h
  cases hp
  exact ⟨p.2, hpz⟩

/-- At a fixed parent, a child is determined by its actual endpoint. -/
theorem nextNode_injective {k : Nat} (x : T.Level k) : Function.Injective (T.nextNode x) := by
  intro a b hab
  have h : (⟨x, a⟩ : Σ y : T.Level k, T.ChildAt y) = ⟨x, b⟩ :=
    (T.childEquiv k).injective hab
  exact eq_of_heq (Sigma.mk.inj h).2

end Forest

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Regard an actual compressed child as its original long-gap endpoint. -/
noncomputable def compressedChildToThin (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k))
    (a : (O.compressedOrdered B jump hj).Child k x) :
    (O.thinEvolution B 0 jump).child k x := by
  let L := retainedLevel 0 jump
  let hs : StrictMono L := retainedLevel_strict 0 jump hj
  let C : Forest d := T.compressed L rfl hs
  let E (n : Nat) := T.compressedLevelEquiv L rfl hs n
  let O' := O.compressedOrdered B jump hj
  let p := O'.enum k x
  let z := C.nextNode p a
  let j := (O.enum (L (k + 1))).symm ((E (k + 1)) z)
  have h0 : T.Ancestor ((E k) p) ((E (k + 1)) z) :=
    (T.compressedLevelEquiv_ancestor_iff L rfl hs p z).1 (C.ancestor_next p a)
  have hp : (E k) p = O.enum (L k) x := (E k).apply_symm_apply _
  have hz : O.enum (L (k + 1)) j = (E (k + 1)) z := (O.enum (L (k + 1))).apply_symm_apply _
  have h : T.Ancestor (O.enum (L k) x) (O.enum (L (k + 1)) j) := by
    rw [← hp, hz]
    exact h0
  exact O.thin_child_of_ancestor B 0 jump k x j h

/-- The correspondence has the same next-level index on both sides. -/
theorem compressedChildToThin_target (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k))
    (a : (O.compressedOrdered B jump hj).Child k x) :
    (O.thinEvolution B 0 jump).target k x (O.compressedChildToThin B jump hj k x a) =
      ((O.compressedOrdered B jump hj).enum (k + 1)).symm
        ((T.compressed (retainedLevel 0 jump) rfl (retainedLevel_strict 0 jump hj)).nextNode
          ((O.compressedOrdered B jump hj).enum k x) a) := rfl

/-- No two compressed children represent the same original descendant. -/
theorem compressedChildToThin_injective (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k)) :
    Function.Injective (O.compressedChildToThin B jump hj k x) := by
  intro a b hab
  let C := T.compressed (retainedLevel 0 jump) rfl (retainedLevel_strict 0 jump hj)
  let O' := O.compressedOrdered B jump hj
  apply C.nextNode_injective (O'.enum k x)
  apply (O'.enum (k + 1)).symm.injective
  have h := congrArg (fun t => (O.thinEvolution B 0 jump).target k x t) hab
  rw [O.compressedChildToThin_target B jump hj k x a,
      O.compressedChildToThin_target B jump hj k x b] at h
  exact h

/-- Every original descendant on the next retained level is a compressed child. -/
theorem compressedChildToThin_surjective (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k)) :
    Function.Surjective (O.compressedChildToThin B jump hj k x) := by
  intro v
  let L := retainedLevel 0 jump
  let hs : StrictMono L := retainedLevel_strict 0 jump hj
  let C : Forest d := T.compressed L rfl hs
  let E (n : Nat) := T.compressedLevelEquiv L rfl hs n
  let O' := O.compressedOrdered B jump hj
  let p := O'.enum k x
  let z := O'.enum (k + 1) v.1
  have hp : (E k) p = O.enum (L k) x := (E k).apply_symm_apply _
  have hz : (E (k + 1)) z = O.enum (L (k + 1)) v.1 := (E (k + 1)).apply_symm_apply _
  have hOld := O.thin_child_descends B 0 jump k x v
  have hNew : C.Ancestor p z := by
    apply (T.compressedLevelEquiv_ancestor_iff L rfl hs p z).2
    rw [hp, hz]
    exact hOld
  obtain ⟨a, ha⟩ := C.exists_child_of_ancestor p z hNew
  refine ⟨a, ?_⟩
  apply Subtype.ext
  change ((O'.enum (k + 1)).symm (C.nextNode p a)) = v.1
  rw [ha]
  exact (O'.enum (k + 1)).symm_apply_apply _

/-- Actual compressed children and original gap paths are equivalent. -/
noncomputable def compressedChildEquiv (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k)) :
    (O.compressedOrdered B jump hj).Child k x ≃ (O.thinEvolution B 0 jump).child k x :=
  Equiv.ofBijective (O.compressedChildToThin B jump hj k x)
    ⟨O.compressedChildToThin_injective B jump hj k x,
      O.compressedChildToThin_surjective B jump hj k x⟩

/-- The original long-gap ordered safety transported to the compressed forest. -/
noncomputable def compressedBoringSystem (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    (O.compressedOrdered B jump hj).BoringSystem := fun k =>
  ((O.thinEvolution B 0 jump).safety k).transport
    (fun x => (O.compressedChildEquiv B jump hj k x).symm)

/-- A compressed basic map is boring exactly when its original long map is. -/
theorem compressedBoring_iff_endpoint (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (f : (O.compressedOrdered B jump hj).BasicMap k) :
    ((O.compressedBoringSystem B jump hj) k).boring f ↔
      (O.thinEndpointMap B 0 jump k
        (Prescription.mapChildren (fun x => O.compressedChildEquiv B jump hj k x) f)).Boring B := by
  exact O.thin_boring_iff B 0 jump k _

end OrderedForest
end BoringMilliken


namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The actual compressed target is the target of the corresponding original long-gap child. -/
theorem compressedTarget_eq (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (k : Nat) (x : Fin ((O.compressedOrdered B jump hj).width k))
    (a : (O.compressedOrdered B jump hj).Child k x) :
    ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)).target k x a =
      (O.thinEvolution B 0 jump).target k x (O.compressedChildEquiv B jump hj k x a) := by
  exact (O.compressedChildToThin_target B jump hj k x a).symm

/-- The actual compressed evolution is the long-gap evolution with relabelled children. -/
theorem compressedEvolution_eq_relabel (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    (O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj) =
      (O.thinEvolution B 0 jump).relabel
        (fun k x => (O.compressedOrdered B jump hj).Child k x)
        (fun k x => (O.compressedChildEquiv B jump hj k x).symm) := by
  rfl

end OrderedForest
end BoringMilliken
