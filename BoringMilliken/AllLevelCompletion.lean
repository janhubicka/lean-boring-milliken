import BoringMilliken.AllLevelFreeCone
import BoringMilliken.FreeConeInclusion

/-! # Completing a chosen cone product above any ambient level

The selected free forest is transported to the actual forest of all cones
above the chosen level. The existing completion then gives a boring strong
product on those cones and keeps the selected free product exactly.
Grafting this cone product onto the finite prefix is a further step.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

private theorem strongCast_heq {q : Nat} {U V : Forest q} (h : U = V)
    (S : ∀ i, StrongSubtree (U i)) : HEq (h ▸ S) S := by
  cases h
  rfl

private theorem strongCast_levels {q : Nat} {U V : Forest q} (h : U = V)
    (S : ∀ i, StrongSubtree (U i)) (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) :
    ∀ i, ((h ▸ S) i).levels = levels := by
  cases h
  exact hs

private theorem strongCast_carrier_iff {q : Nat} {U V : Forest q} (h : U = V)
    (S : ∀ i, StrongSubtree (U i)) {k : Nat} (x : U.Level k) (y : V.Level k)
    (hxy : HEq x y) :
    x.2.1 ∈ (S x.1).carrier ↔ y.2.1 ∈ (((h ▸ S) y.1).carrier) := by
  cases h
  cases hxy
  rfl

private theorem boringStrongProduct_transport {q : Nat} {U V : Forest q} (hUV : U = V)
    (A : OrderedForest U) (C : OrderedForest V) (hAC : HEq A C)
    (p : A.BoringSystem) (r : C.BoringSystem) (hpr : HEq p r)
    (S : ∀ i, StrongSubtree (U i)) (R : ∀ i, StrongSubtree (V i)) (hSR : HEq S R)
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hr : ∀ i, (R i).levels = levels)
    (hl : StrictMono levels) :
    A.BoringStrongProduct p S levels hs hl ↔ C.BoringStrongProduct r R levels hr hl := by
  cases hUV
  cases hAC
  cases hpr
  cases hSR
  rfl

variable {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (F : ((O.toLevelEvolution B).tail n).FreeConeSelection) (M : F.ForestModel q)

/-- Regard the chosen strong product in the transported, unchanged free forest. -/
noncomputable def allLevelFreeStrong (S : ∀ i, StrongSubtree (M.forest i)) :
    ∀ i, StrongSubtree ((O.allLevelFreeModel B n F M).forest i) :=
  (O.allLevelFreeModel_forest B n F M).symm ▸ S

theorem allLevelFreeStrong_levels (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) :
    ∀ i, (O.allLevelFreeStrong B n F M S i).levels = levels :=
  strongCast_levels (O.allLevelFreeModel_forest B n F M).symm S levels hs

/-- The original chosen product remains boring with exactly the same safe
choices after transport to the all-cone forest. -/
theorem allLevelFreeStrong_boring (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) :
    (O.allLevelFreeModel B n F M).ordered.BoringStrongProduct
      (O.allLevelFreeModel B n F M).boringSystem (O.allLevelFreeStrong B n F M S) levels
      (O.allLevelFreeStrong_levels B n F M S levels hs) hl := by
  apply (boringStrongProduct_transport (O.allLevelFreeModel_forest B n F M).symm
    M.ordered (O.allLevelFreeModel B n F M).ordered
    (O.allLevelFreeModel_ordered_heq B n F M).symm
    M.boringSystem (O.allLevelFreeModel B n F M).boringSystem
    (O.allLevelFreeModel_boringSystem_heq B n F M).symm
    S (O.allLevelFreeStrong B n F M S)
    (strongCast_heq (O.allLevelFreeModel_forest B n F M).symm S).symm
    levels hs (O.allLevelFreeStrong_levels B n F M S levels hs) hl).1
  exact hS

/-- The completed synchronized strong product on all cones above level `n`. -/
noncomputable def allLevelCompletedProduct (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) :
    ∀ i, StrongSubtree (O.allLevelCones n i) := by
  let A := O.allLevelConeModel B n
  let G := O.allLevelFreeSelection B n F
  let N := O.allLevelFreeModel B n F M
  let R := O.allLevelFreeStrong B n F M S
  let hr := O.allLevelFreeStrong_levels B n F M S levels hs
  let hR := O.allLevelFreeStrong_boring B n F M S levels hs hl hS
  exact A.ordered.freeConeCompletedProduct A.boringSystem G N R levels hr hl hR

theorem allLevelCompletedProduct_levels (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) :
    ∀ i, (O.allLevelCompletedProduct B n F M S levels hs hl hS i).levels = levels := by
  exact (O.allLevelConeModel B n).ordered.freeConeCompletedProduct_levels
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS)

/-- The completed product is boring for the original tail safety system. -/
theorem allLevelCompletedProduct_boring (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) :
    (O.allLevelConeModel B n).ordered.BoringStrongProduct (O.allLevelConeModel B n).boringSystem
      (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
      (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl := by
  exact (O.allLevelConeModel B n).ordered.freeConeCompletedProduct_boring
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS)

/-- Restricting the completed product to the moved free cones recovers the
chosen strong product at every later height. -/
theorem allLevelCompletedProduct_carrier_iff (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)
    (k : Nat) (z : Fin ((O.allLevelFreeSelection B n F).width k)) :
    ((O.allLevelFreeModel B n F M).enum k z).2.1 ∈
      (O.allLevelFreeStrong B n F M S ((O.allLevelFreeModel B n F M).enum k z).1).carrier ↔
    ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z)).2.1 ∈
      (O.allLevelCompletedProduct B n F M S levels hs hl hS
        ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z)).1).carrier := by
  exact (O.allLevelConeModel B n).ordered.freeConeCompletedProduct_carrier_iff
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS) k z

/-- In the original free forest's indices, the completed product restricted
to the selected cones is exactly the original chosen product. -/
theorem allLevelCompletedProduct_original_carrier_iff (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)
    (k : Nat) (z : Fin (F.width k)) :
    let z' := Fin.cast (O.allLevelFreeSelection_width B n F k).symm z
    (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier ↔
    ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z')).2.1 ∈
      (O.allLevelCompletedProduct B n F M S levels hs hl hS
        ((O.allLevelConeModel B n).enum k (((O.allLevelFreeSelection B n F).index k).index z')).1).carrier := by
  let z' := Fin.cast (O.allLevelFreeSelection_width B n F k).symm z
  have hfree := strongCast_carrier_iff (O.allLevelFreeModel_forest B n F M).symm S
    (M.enum k z) ((O.allLevelFreeModel B n F M).enum k z')
    (O.allLevelFreeModel_enum_apply_heq B n F M k z).symm
  exact hfree.trans (O.allLevelCompletedProduct_carrier_iff B n F M S levels hs hl hS k z')

/-- Every fixed initial cone level is preserved by the completed product. -/
theorem allLevelCompletedProduct_protects_initial (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)
    (N : Nat) (hprotect : ∀ k < N, levels k = k) :
    ∀ i, r N (O.allLevelCompletedProduct B n F M S levels hs hl hS i) =
      r N (identityStrongSubtree (O.allLevelCones n i)) := by
  exact (O.allLevelConeModel B n).ordered.freeConeCompletedProduct_protects_initial
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS) N hprotect

/-- A root cone to the left of the selected free roots follows the original
ambient default path to the completed product's first level. -/
theorem allLevelCompletedProduct_root_default (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)
    (t : Fin (O.width n))
    (ht : ∀ a, t < ((O.allLevelFreeSelection B n F).index 0).index a) :
    ((O.allLevelConeModel B n).ordered.boringProductTailEquiv (O.allLevelConeModel B n).boringSystem
      (levels 0) ((O.allLevelConeModel B n).ordered.freeConeCompletedRoot
        (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
        (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
        (O.allLevelFreeStrong_levels B n F M S levels hs) hl
        (O.allLevelFreeStrong_boring B n F M S levels hs hl hS))).1 t =
      (((O.toLevelEvolution B).tail n).tail 0).defaultPath t (levels 0) := by
  have hdefault := (O.allLevelConeModel B n).ordered.freeConeCompletedRoot_left
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS) t ht
  exact hdefault.trans (O.allLevelConeModel_defaultPath B n 0 (levels 0) t)

/-- A completed boundary to the left of the chosen free boundary follows
the original ambient default path above level `n`. -/
theorem allLevelCompletedProduct_boundary_default (S : ∀ i, StrongSubtree (M.forest i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl) (m : Nat)
    (t : Fin (O.width (n + (levels m + 1))))
    (ht : ∀ a, (O.allLevelFreeModel B n F M).freeBoundaryActive
      (O.allLevelFreeStrong B n F M S) levels (O.allLevelFreeStrong_levels B n F M S levels hs) hl m a →
        t < ((O.allLevelFreeSelection B n F).index (levels m + 1)).index a)
    (z : Fin ((O.allLevelConeModel B n).ordered.width ((levels m + 1) + strongGap levels m)))
    (hz : ((O.allLevelConeModel B n).ordered.strongBoundaryMap (O.allLevelConeModel B n).boringSystem
      (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
      (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) m (strongGap levels m)
      (strongGap_eq levels hl m)).endpoint t = some z) :
    (((O.toLevelEvolution B).tail n).tail (levels m + 1)).defaultPath t (strongGap levels m) = z := by
  have hdefault := (O.allLevelConeModel B n).ordered.freeConeCompletedProduct_boundary_default
    (O.allLevelConeModel B n).boringSystem (O.allLevelFreeSelection B n F)
    (O.allLevelFreeModel B n F M) (O.allLevelFreeStrong B n F M S) levels
    (O.allLevelFreeStrong_levels B n F M S levels hs) hl
    (O.allLevelFreeStrong_boring B n F M S levels hs hl hS) m t ht z hz
  exact (O.allLevelConeModel_defaultPath B n (levels m + 1) (strongGap levels m) t).symm.trans hdefault

end OrderedForest
end BoringMilliken
