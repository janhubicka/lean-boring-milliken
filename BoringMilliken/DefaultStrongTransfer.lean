import BoringMilliken.DefaultStrongFullLift
import BoringMilliken.CompressedOriginalHomogeneous

/-! # Transferring one-dimensional homogeneity to the ambient tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem enum_node_heq' {s t : Nat} (he : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    (O.enum s a).2.1 = (O.enum t b).2.1 := by
  cases he
  cases hab
  rfl

theorem defaultStrongEvolution_transfer_homogeneous {κ : Type u}
    (levels : Nat → Nat) (hlevels : StrictMono levels) (colour : O.BoringNode B → κ)
    (m : Nat)
    (base : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).BoringRootTuple m)
    (c : κ)
    (hh : RootTuple.HasHomogeneous
      (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
        (O.defaultStrongVector_levels B levels hlevels) hlevels)
      (O.strongEvolutionParentEdges B (O.defaultStrongVector B levels hlevels) levels
        (O.defaultStrongVector_levels B levels hlevels) hlevels)
      m base (O.defaultStrongBoringColour B levels hlevels colour) 1 c) :
    ∃ b : (O.toLevelEvolution B).BoringRootTuple (levels m),
      RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B)
        (levels m) b (O.originalBoringRootColour B colour) 1 c := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let G := O.toLevelEvolution B
  let r := O.defaultStrongEvolutionRoot B levels hlevels
  let r₀ := O.originalSingleRoot B
  let i := base.1 r
  let p := (O.selectedSublevel S levels m).index i
  have hp : O.NodeBoring B (O.enum (levels m) p).2.1 :=
    O.defaultStrongEvolution_boringTuple_node B levels hlevels m base
  let b := O.boringNodeRootTuple B (levels m) p hp
  refine ⟨b, ?_⟩
  obtain ⟨h, Q, hQ, hhom⟩ := hh
  obtain ⟨P, hP, hend⟩ := O.defaultStrongEvolution_fullLift_from_boundary B levels hlevels m Q h hQ
  let gap := strongGap levels m
  let off := strongOffset levels (m + 1) h
  refine ⟨gap + off, P, hP, ?_⟩
  intro y hy
  let a := y.1 r₀
  have hparent : (O.parentEdges B).parent (levels m) a = p := by
    have h := hy r₀
    exact h
  let w : O.Child (levels m) p := hparent ▸ (O.parentEdges B).child (levels m) a
  let v : E.child m i := w
  have htarget : (G.tail (levels m)).target 0 p v = a := by
    have hpair : (⟨p, v⟩ : Σ x : Fin (O.width (levels m)), O.Child (levels m) x) =
        ⟨(O.parentEdges B).parent (levels m) a, (O.parentEdges B).child (levels m) a⟩ := by
      apply Sigma.ext hparent.symm
      exact eqRec_heq hparent _
    change O.stageEquiv (levels m) ⟨p, v⟩ = a
    rw [hpair]
    exact (O.parentEdges B).target_eq (levels m) a
  let j := E.target m i v
  have hay : O.NodeBoring B (O.enum (levels m + 1) a).2.1 :=
    O.boringRootTuple_node B (levels m + 1) y
  have hj : O.NodeBoring B (O.defaultStrongEvolutionNode B levels hlevels (m + 1) j) := by
    have hz := O.defaultNode_boring_at B (levels m + 1) (O.enum (levels m + 1) a).2.1
      (O.enum (levels m + 1) a).2.2 gap hay
    have he := O.defaultStrongEvolution_target_node B levels hlevels m i v
    change O.defaultStrongEvolutionNode B levels hlevels (m + 1) j =
      O.defaultNode B (levels m + 1) (O.enum (levels m + 1) ((G.tail (levels m)).target 0 p v)).2.1
        (O.enum (levels m + 1) ((G.tail (levels m)).target 0 p v)).2.2 gap at he
    rw [htarget] at he
    exact he.symm ▸ hz
  let z : E.BoringRootTuple (m + 1) :=
    ⟨fun _ => j, (O.defaultStrongEvolution_nodeBoring_iff B levels hlevels (m + 1) j).1 hj⟩
  have hz : RootTuple.Extends E D base.1 z.1 := by
    intro x
    have hr : x = r := by
      apply Fin.ext
      have hone : E.width 0 = 1 := O.strongEvolution_width_zero S levels hs B hlevels
      have hx : x.val < 1 := hone ▸ x.isLt
      have hr₁ : r.val < E.width 0 := r.isLt
      have hr : r.val < 1 := lt_of_lt_of_le hr₁ (le_of_eq hone)
      omega
    rw [hr]
    change D.parent m (E.target m i v) = i
    exact D.parent_target m i v
  have hc := hhom z hz
  have helev : (levels m + 1) + (gap + off) = levels (m + 1 + h) := by
    have hgap := strongGap_eq levels hlevels m
    have hoff := strongOffset_level levels hlevels (m + 1) h
    omega
  have hends := hend i v
  rw [htarget] at hends
  have hnodes : (O.enum ((levels m + 1) + (gap + off)) (P.node a (gap + off))).2.1 =
      O.defaultStrongEvolutionNode B levels hlevels (m + 1 + h) (Q.node j h) :=
    O.enum_node_heq' helev _ _ hends
  change colour ⟨(O.enum ((levels m + 1) + (gap + off)) (P.node a (gap + off))).2.1, _⟩ = c
  change colour ⟨O.defaultStrongEvolutionNode B levels hlevels (m + 1 + h) (Q.node j h), _⟩ = c at hc
  exact (congrArg colour (Subtype.ext hnodes)).trans hc

/-- Every finite colouring of the boring nodes of a single ambient tree has
a homogeneous full boring map at the next level above a boring base. -/
theorem oneTree_somewhereDense {κ : Type u} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ (m : Nat) (base : (O.toLevelEvolution B).BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B)
        m base (O.originalBoringRootColour B colour) 1 c := by
  obtain ⟨levels, hlevels, m, base, c, hwitness⟩ :=
    O.exists_defaultStrongEvolution_boring_homogeneous B colour
  obtain ⟨b, hb⟩ := O.defaultStrongEvolution_transfer_homogeneous B levels hlevels colour m base c hwitness
  exact ⟨levels m, b, c, hb⟩

/-- Read a colouring of root tuples as a colouring of actual boring nodes. -/
noncomputable def rootColourToNodeColour {κ : Type u}
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (x : O.BoringNode B) : κ :=
  colour (U.level x.1) (O.boringProductRootEquiv B (U.level x.1)
    ⟨singletonProduct U x.1, x.2⟩)

/-- In one coordinate, reading a root colour at its actual node and back
recovers the original colouring, including its level. -/
theorem originalBoringRootColour_rootColourToNodeColour {κ : Type u}
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ) :
    O.originalBoringRootColour B (O.rootColourToNodeColour B colour) = colour := by
  funext n z
  let r := O.originalSingleRoot B
  let a := z.1 r
  let x := (O.enum n a).2.1
  have hx : O.NodeBoring B x := O.boringRootTuple_node B n z
  let v : O.BoringProductTuple B (U.level x) := ⟨singletonProduct U x, hx⟩
  let q := O.boringProductRootEquiv B (U.level x) v
  have hn : U.level x = n := (O.enum n a).2.2
  have hr (b : Fin ((O.toLevelEvolution B).width 0)) : b = r := by
    apply Fin.ext
    have hone : (O.toLevelEvolution B).width 0 = 1 := O.singleton_width_zero
    have hb := b.isLt
    have hr := r.isLt
    have hw : (O.toLevelEvolution B).width 0 ≤ 1 := le_of_eq hone
    omega
  have hidx := O.boringProductRootEquiv_component B (U.level x) v 0
  rw [hr (O.rootIndexEquiv.symm 0)] at hidx
  have hnode : HEq (q.1 r) a := by
    change HEq (q.1 r) (O.nodeIndex B x) at hidx
    exact hidx.trans (O.nodeIndex_enum B n a)
  have hcast : RootTuple.castBoringLevel hn q = z := by
    apply Subtype.ext
    funext b
    rw [hr b]
    exact eq_of_heq ((RootTuple.castLevel_apply_heq hn q.1 r).trans hnode)
  change colour (U.level x) q = colour n z
  exact (RootTuple.colour_cast (O.toLevelEvolution B) colour hn q).symm.trans
    (congrArg (colour n) hcast)

/-- The one-tree conclusion for arbitrary level-indexed root-tuple colours. -/
theorem oneTree_somewhereDense_roots {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ) :
    ∃ (m : Nat) (base : (O.toLevelEvolution B).BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B) m base colour 1 c := by
  obtain ⟨m, base, c, hc⟩ := O.oneTree_somewhereDense B (O.rootColourToNodeColour B colour)
  rw [O.originalBoringRootColour_rootColourToNodeColour B colour] at hc
  exact ⟨m, base, c, hc⟩

/-- The one-tree conclusion for actual endpoint maps and arbitrary colours
of actual boring products. -/
theorem oneTree_product_somewhereDense {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  obtain ⟨m, base, c, hc⟩ := O.oneTree_somewhereDense_roots B (O.productColourToRoots B colour)
  let v := (O.boringProductRootEquiv B m).symm base
  have hv : O.boringProductRootEquiv B m v = base := (O.boringProductRootEquiv B m).apply_symm_apply base
  refine ⟨m, v, c, (O.productEndpointHasHomogeneous_iff_root B m v colour 1 c).2 ?_⟩
  apply (O.endpointHasHomogeneous_iff B m _ _ 1 c).2
  rw [hv]
  exact hc

end OrderedForest

/-- The one-dimensional somewhere-dense statement for any one-coordinate
forest, with actual product tuples and full endpoint maps. -/
theorem oneDimensional_product_somewhereDense {T : Forest 1}
    (O : OrderedForest T) (B : O.BoringSystem) {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  let U := T 0
  have he : singletonForest U = T := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    simp only [singletonForest, hi, U]
  have h : ∀ (O' : OrderedForest (singletonForest U)) (B' : O'.BoringSystem)
      (colour' : (n : Nat) → O'.BoringProductTuple B' n → κ),
      ∃ (m : Nat) (base : O'.BoringProductTuple B' m) (c : κ),
        O'.ProductEndpointHasHomogeneous B' m base colour' 1 c := by
    intro O' B' colour'
    exact O'.oneTree_product_somewhereDense B' colour'
  have h' : ∀ (O' : OrderedForest T) (B' : O'.BoringSystem)
      (colour' : (n : Nat) → O'.BoringProductTuple B' n → κ),
      ∃ (m : Nat) (base : O'.BoringProductTuple B' m) (c : κ),
        O'.ProductEndpointHasHomogeneous B' m base colour' 1 c := he ▸ h
  exact h' O B colour

/-- The universal one-dimensional somewhere-dense statement. -/
theorem productSomewhereDense_one {κ : Type u} [Fintype κ] :
    ProductSomewhereDenseStatement 1 κ := by
  intro T O B colour
  obtain ⟨m, base, c, hc⟩ := oneDimensional_product_somewhereDense O B colour
  exact ⟨m, base, 1, c, by omega, hc⟩

/-- The already-proved somewhere-dense-to-dense reduction applies in one
dimension without any additional hypotheses. -/
theorem productDense_one {κ : Type u} [Fintype κ] : ProductDenseStatement 1 κ :=
  productSomewhereDense_implies_dense productSomewhereDense_one

end BoringMilliken
