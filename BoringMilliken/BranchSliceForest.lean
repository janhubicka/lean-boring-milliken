import BoringMilliken.BranchSliceClaim
import BoringMilliken.StrongPathGeometry

/-! # The branch claim in the actual forest -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))

/-- Strict extension of boring branch points is exactly strict increase in
level together with actual forest ancestry. -/
theorem branchPoint_strict_iff_ancestor
    (x y : (O.toLevelEvolution B).BranchPoint a) :
    x.StrictExtends y ↔ x.height < y.height ∧
      T.Ancestor (O.enum x.height x.node) (O.enum y.height y.node) := by
  constructor
  · rintro ⟨hlt, P, hx, hy⟩
    refine ⟨hlt, ?_⟩
    have hp := O.ambient_path_ancestor B P a x.height y.height (le_of_lt hlt)
    rw [hx, hy] at hp
    exact hp
  · rintro ⟨hlt, hanc⟩
    let P := y.witness
    have hp := O.ambient_path_ancestor B P a x.height y.height (le_of_lt hlt)
    rw [y.witness_end] at hp
    have he : O.enum x.height (P.node a x.height) = O.enum x.height x.node :=
      T.ancestor_unique _ _ _ hp hanc
    exact ⟨hlt, P, (O.enum x.height).injective he, y.witness_end⟩

/-- Root-indexed extension is the actual coordinatewise product extension. -/
theorem gradedProduct_precedes_iff (m t : Nat)
    (x : O.BoringProductTuple B m) (y : O.BoringProductTuple B (m + t)) :
    GradedBoringTuple.Precedes ⟨m, O.boringProductRootEquiv B m x⟩
        ⟨m + t, O.boringProductRootEquiv B (m + t) y⟩ ↔
      ∀ i : Fin d, (x.1 i).1 ≤ (y.1 i).1 := by
  exact (GradedBoringTuple.precedes_iff_extends (O.parentEdges B) m t _ _).trans
    (O.boringProduct_extends_iff_root B m t x y).symm

/-- The same equivalence for any two ordered source levels. -/
theorem gradedProduct_precedes_iff_le (m n : Nat) (hmn : m ≤ n)
    (x : O.BoringProductTuple B m) (y : O.BoringProductTuple B n) :
    GradedBoringTuple.Precedes ⟨m, O.boringProductRootEquiv B m x⟩
        ⟨n, O.boringProductRootEquiv B n y⟩ ↔
      ∀ i : Fin d, (x.1 i).1 ≤ (y.1 i).1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact O.gradedProduct_precedes_iff B m t x y

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- Actual-forest endpoint-map form of the branch claim. The distinguished
component is the first in level order, independently of coordinate labels. -/
theorem branchSliceClaim_endpoint_of_productDense {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    let E := O.toLevelEvolution B
    ∃ (base : E.GradedBoringTuple) (c : κ),
      ∀ point : E.BranchPoint a,
        base.1 < point.height →
        T.Ancestor (O.enum base.1 (base.2.1 a)) (O.enum point.height point.node) →
        ∃ (h : Nat) (F : O.EndpointMap point.height h) (hF : F.Boring B) (hf : ∀ b, F.active b),
          (∀ b : Fin (O.width point.height), b < point.node →
            F.endpoint b = some ((E.tail point.height).defaultPath b h)) ∧
          (∀ y : E.BoringRootTuple point.height,
            GradedBoringTuple.Precedes base ⟨point.height, y⟩ → y.1 a = point.node →
            O.productColourToRoots B colour (point.height + h)
              (RootTuple.image E y (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF)) = c) := by
  let E := O.toLevelEvolution B
  obtain ⟨base, c, hc⟩ := O.branchSliceClaim_of_productDense B a hfirst hd colour
  refine ⟨base, c, ?_⟩
  intro point hlt hanc
  let p := base.branchPoint a
  have hstrict : p.StrictExtends point :=
    (O.branchPoint_strict_iff_ancestor B a p point).2 ⟨hlt, hanc⟩
  obtain ⟨n, h, Q, hQ, hn, hleft, hhom⟩ := hc point hstrict
  subst n
  let F := O.fullEndpointOfPaths B point.height h Q
  have hF : F.Boring B := (O.fullEndpointOfPaths_boring_iff B point.height h Q).2 hQ
  have hf : ∀ b, F.active b := fun b => O.fullEndpointOfPaths_active B point.height h Q b
  refine ⟨h, F, hF, hf, ?_, ?_⟩
  · intro b hb
    change some (Q.node b h) = _
    exact congrArg some (hleft b hb)
  · intro y hy hb
    have hc' := hhom y hy (heq_of_eq hb)
    have he : RootTuple.image E y (F.paths B) (EndpointMap.fullPaths_boring O B F hf hF) =
        RootTuple.image E y Q hQ := by
      apply Subtype.ext
      funext r
      exact F.paths_agree B (y.1 r) (Q.node (y.1 r) h) rfl
    rw [he]
    exact hc'

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- The branch claim for actual boring product tuples and full ambient
endpoint maps, assuming the dense product theorem in the other coordinates. -/
theorem branchProductClaim_of_productDense {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    let E := O.toLevelEvolution B
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      ∀ point : E.BranchPoint a,
        m < point.height →
        T.Ancestor (O.enum m ((O.boringProductRootEquiv B m base).1 a))
          (O.enum point.height point.node) →
        ∃ (h : Nat) (F : O.EndpointMap point.height h) (hF : F.Boring B) (hf : ∀ b, F.active b),
          (∀ b : Fin (O.width point.height), b < point.node →
            F.endpoint b = some ((E.tail point.height).defaultPath b h)) ∧
          (∀ y : O.BoringProductTuple B point.height,
            (∀ i : Fin (d + 1), (base.1 i).1 ≤ (y.1 i).1) →
            (O.boringProductRootEquiv B point.height y).1 a = point.node →
            colour (point.height + h)
              (O.boringProductImage B point.height h y (F.paths B)
                (EndpointMap.fullPaths_boring O B F hf hF)) = c) := by
  let E := O.toLevelEvolution B
  obtain ⟨rootBase, c, hc⟩ := O.branchSliceClaim_endpoint_of_productDense B a hfirst hd colour
  let m := rootBase.1
  let base := (O.boringProductRootEquiv B m).symm rootBase.2
  have hbase : O.boringProductRootEquiv B m base = rootBase.2 :=
    (O.boringProductRootEquiv B m).apply_symm_apply rootBase.2
  refine ⟨m, base, c, ?_⟩
  intro point hlt hanc
  have hanc' : T.Ancestor (O.enum rootBase.1 (rootBase.2.1 a))
      (O.enum point.height point.node) := by
    change T.Ancestor (O.enum m (rootBase.2.1 a)) (O.enum point.height point.node)
    rw [← hbase]
    exact hanc
  obtain ⟨h, F, hF, hf, hleft, hhom⟩ := hc point hlt hanc'
  refine ⟨h, F, hF, hf, hleft, ?_⟩
  intro y hxy hbranch
  let z := O.boringProductRootEquiv B point.height y
  have hpre : GradedBoringTuple.Precedes rootBase ⟨point.height, z⟩ := by
    have hp := (O.gradedProduct_precedes_iff_le B m point.height (le_of_lt hlt) base y).2 hxy
    change GradedBoringTuple.Precedes ⟨m, rootBase.2⟩ ⟨point.height, z⟩
    simpa only [hbase] using hp
  have hc' := hhom z hpre hbranch
  exact hc'

end OrderedForest
end BoringMilliken
