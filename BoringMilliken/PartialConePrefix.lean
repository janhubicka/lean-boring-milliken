import BoringMilliken.PartialConeVector
import BoringMilliken.PrefixConeVector

/-! # The original colour vector on the actual cone forest

Each default branch has its own original boring prefix. The vector pulled
back from the original colouring is homogeneous on an actual cone product,
and its coordinates retain their original endpoints. The subsequent
protected refinement and fusion are separate obligations.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)

private theorem sigma_level_heq {e : Nat} {U : Forest e} {k l : Nat} (hkl : k = l)
    (j : Fin e) (x : {z : U j // (U j).level z = k})
    (y : {z : U j // (U j).level z = l}) (hxy : HEq x y) :
    HEq (⟨j, x⟩ : U.Level k) (⟨j, y⟩ : U.Level l) := by
  cases hkl
  cases hxy
  rfl

private theorem enum_level_heq {e : Nat} {U : Forest e} (R : OrderedForest U)
    {k l : Nat} (hkl : k = l) (x : U.Level k) (y : U.Level l) (hxy : HEq x y) :
    HEq ((R.enum k).symm x) ((R.enum l).symm y) := by
  cases hkl
  cases hxy
  rfl

/-- A boring product tuple's root-indexed coordinate remains in its actual
original tree. -/
theorem boringProductRootEquiv_component_label (orig : O.BoringProductTuple B n)
    (i : Fin (d + 1)) :
    (O.enum n ((O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm i))).1 = i := by
  let x := O.boringProductRootEquiv B n orig
  let a := O.rootIndexEquiv.symm i
  obtain ⟨P, hp, _⟩ := x.2
  have hr : (O.parentEdges B).root n (x.1 a) = a := by
    rw [← hp a]
    exact (O.parentEdges B).root_node P a n
  have hc := O.root_component B n (x.1 a)
  rw [hr] at hc
  have hi : (O.enum 0 a).1 = i := by
    change O.rootIndexEquiv a = i
    exact O.rootIndexEquiv.apply_symm_apply i
  exact hc.symm.trans hi

/-- If the distinguished component is first at the roots, every node in
that component lies before the chosen free cone roots at every level. -/
theorem partialCone_lex_first_left (orig : O.BoringProductTuple B n)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t) :
    ∀ r ∈ O.partialConeRootIndices c n base,
      (O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c) < r := by
  intro r hr
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
  subst r
  let a := O.rootIndexEquiv.symm c
  let b := O.rootIndexEquiv.symm (c.succAbove j)
  let z := (O.boringProductRootEquiv B n orig).1 a
  let w := (O.enum n).symm (T.withoutEmbed c ⟨j, base j⟩)
  have ha : (O.enum 0 a).1 = c := by
    change O.rootIndexEquiv a = c
    exact O.rootIndexEquiv.apply_symm_apply c
  have hb : (O.enum 0 b).1 = c.succAbove j := by
    change O.rootIndexEquiv b = c.succAbove j
    exact O.rootIndexEquiv.apply_symm_apply _
  have hz : (O.enum n z).1 = c := O.boringProductRootEquiv_component_label B n orig c
  have hw : (O.enum n w).1 = c.succAbove j := by
    change (O.enum n ((O.enum n).symm (T.withoutEmbed c ⟨j, base j⟩))).1 = _
    rw [(O.enum n).apply_symm_apply]
    rfl
  have hrootz : (O.parentEdges B).root n z = a := O.root_eq_of_component B n a z (ha.trans hz.symm)
  have hrootw : (O.parentEdges B).root n w = b := O.root_eq_of_component B n b w (hb.trans hw.symm)
  have hne : b ≠ a := by
    intro h
    have he : c.succAbove j = c := by
      calc
        _ = O.rootIndexEquiv b := (O.rootIndexEquiv.apply_symm_apply _).symm
        _ = O.rootIndexEquiv a := congrArg O.rootIndexEquiv h
        _ = c := O.rootIndexEquiv.apply_symm_apply _
    exact Fin.succAbove_ne c j he
  have hlt : (O.parentEdges B).root n z < (O.parentEdges B).root n w := by
    rw [hrootz, hrootw]
    exact hfirst b hne
  change z < w
  by_contra hn
  have hle : w ≤ z := by omega
  have hm := (O.parentEdges B).root_mono n hle
  omega

/-- An actual product prefix with the chosen free node has exactly that
node's ambient index in the root-tuple representation. -/
theorem partialCone_product_base_index (orig : O.BoringProductTuple B n) (j : Fin d)
    (hbase : (orig.1 (c.succAbove j)).1 = (base j).1) :
    (O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm (c.succAbove j)) =
      (O.enum n).symm (T.withoutEmbed c ⟨j, base j⟩) := by
  let coord := c.succAbove j
  let x := orig.1 coord
  let y := base j
  have hs : HEq x y := by
    apply (Subtype.heq_iff_coe_eq (fun z => by
      change (T coord).level z = 0 + n ↔ (T coord).level z = n
      rw [Nat.zero_add])).2
    exact hbase
  have hn : HEq (⟨coord, x⟩ : T.Level (0 + n)) (T.withoutEmbed c ⟨j, y⟩) :=
    sigma_level_heq (Nat.zero_add n) coord x y hs
  have hi := enum_level_heq O (Nat.zero_add n) (⟨coord, x⟩ : T.Level (0 + n))
    (T.withoutEmbed c ⟨j, y⟩) hn
  exact eq_of_heq ((O.boringProductRootEquiv_component B n orig coord).trans hi)

/-- The root of each actual free cone is exactly the selected ambient base
node in that coordinate. -/
theorem partialCone_root_index (j : Fin d) :
    ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) 0).index
      ((O.partialConeModel B c n base).ordered.rootIndexEquiv.symm j) =
    (O.enum n).symm (T.withoutEmbed c ⟨j, base j⟩) := by
  let M := O.partialConeModel B c n base
  let q := M.ordered.rootIndexEquiv.symm j
  have hn : M.enum 0 q = M.forest.rootEquiv j := by
    change M.enum 0 ((M.enum 0).symm (M.forest.rootEquiv j)) = M.forest.rootEquiv j
    exact (M.enum 0).apply_symm_apply _
  have he := O.partialConeEnum_ambient B c n base 0 q
  change T.withoutEmbed c (((T.without c).coneLevelEquiv n base 0) (M.enum 0 q)).1 = _ at he
  rw [hn] at he
  have he' : T.withoutEmbed c ⟨j, base j⟩ =
    O.enum n (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) 0).index q) := he
  apply (O.enum n).injective
  rw [(O.enum n).apply_symm_apply]
  exact he'.symm

/-- A prefix whose free coordinate is the chosen cone root is extended to
the actual ambient endpoint of that coordinate of the selected cone product. -/
theorem partialCone_prefix_free_endpoint
    (originalBase : (O.toLevelEvolution B).BoringRootTuple n)
    (branch : Fin (((O.toLevelEvolution B).tail n).width 0))
    (hleft : ∀ r ∈ O.partialConeRootIndices c n base, branch < r)
    (b : Fin ((O.toLevelEvolution B).width 0)) (j : Fin d)
    (hbase : originalBase.1 b = (O.enum n).symm (T.withoutEmbed c ⟨j, base j⟩))
    (k : Nat) (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
      (O.partialConeModel B c n base).boringSystem k) :
    let M := O.partialConeModel B c n base
    let x := M.boringProductEquiv k v
    let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
      originalBase (O.partialConeRootIndices c n base) branch hleft k x
    let node : M.forest.Level (0 + k) := ⟨j, v.1 j⟩
    let nodek : ((T.without c).coneForest n base).Level k := (Nat.zero_add k) ▸ node
    O.enum (n + k) (z.1 b) = T.withoutEmbed c (((T.without c).coneLevelEquiv n base k) nodek).1 := by
  let M := O.partialConeModel B c n base
  let x := M.boringProductEquiv k v
  let q := M.ordered.rootIndexEquiv.symm j
  have hq : originalBase.1 b =
      ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) 0).index q :=
    hbase.trans (O.partialCone_root_index B c n base j).symm
  have hf := RootTuple.rootSetPrefixTuple_free (O.toLevelEvolution B) (O.shiftedEdges B n)
    originalBase (O.partialConeRootIndices c n base) branch hleft b q hq k x
  change O.enum (n + k)
    ((RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
      originalBase (O.partialConeRootIndices c n base) branch hleft k x).1 b) = _
  rw [hf]
  exact O.partialConeModel_product_endpoint B c n base k v j

/-- In the actual-product presentation, matching a free base node gives the
corresponding selected ambient cone endpoint. -/
theorem partialCone_product_prefix_free_endpoint
    (orig : O.BoringProductTuple B n)
    (branch : Fin (((O.toLevelEvolution B).tail n).width 0))
    (hleft : ∀ r ∈ O.partialConeRootIndices c n base, branch < r)
    (j : Fin d) (hbase : (orig.1 (c.succAbove j)).1 = (base j).1)
    (k : Nat) (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
      (O.partialConeModel B c n base).boringSystem k) :
    let M := O.partialConeModel B c n base
    let x := M.boringProductEquiv k v
    let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
      (O.boringProductRootEquiv B n orig) (O.partialConeRootIndices c n base) branch hleft k x
    let node : M.forest.Level (0 + k) := ⟨j, v.1 j⟩
    let nodek : ((T.without c).coneForest n base).Level k := (Nat.zero_add k) ▸ node
    O.enum (n + k) (z.1 (O.rootIndexEquiv.symm (c.succAbove j))) =
      T.withoutEmbed c (((T.without c).coneLevelEquiv n base k) nodek).1 :=
  O.partialCone_prefix_free_endpoint B c n base (O.boringProductRootEquiv B n orig)
    branch hleft (O.rootIndexEquiv.symm (c.succAbove j)) j
    (O.partialCone_product_base_index B c n base orig j hbase) k v

/-- The lower-dimensional strong theorem homogenizes the original colouring
above finitely many original boring prefixes. Each distinguished root follows
its own default branch, every free root keeps its selected cone endpoint,
and every resulting original tuple extends its corresponding prefix. -/
theorem partialCone_prefix_vector_homogeneous {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (bases : ι → (O.toLevelEvolution B).BoringRootTuple n)
    (a : Fin ((O.toLevelEvolution B).width 0))
    (branches : ι → Fin (((O.toLevelEvolution B).tail n).width 0))
    (hbranch : ∀ i, (bases i).1 a = branches i)
    (_hcomponent : ∀ i, (O.enum n (branches i)).1 = c)
    (hleft : ∀ i r, r ∈ O.partialConeRootIndices c n base → branches i < r)
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : ι → κ),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        let x := (O.partialConeModel B c n base).boringProductEquiv (levels k) v
        ∀ i,
          let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
            (bases i) (O.partialConeRootIndices c n base) (branches i) (hleft i) (levels k) x
          colour (n + levels k) z = value i ∧
          RootTuple.Extends (O.toLevelEvolution B) (O.parentEdges B) (bases i).1 z.1 ∧
          z.1 a = ((O.toLevelEvolution B).tail n).defaultPath (branches i) (levels k) ∧
          ∀ b q, (bases i).1 b =
              ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) 0).index q →
            z.1 b = ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base)
              (levels k)).index (x.1 q) := by
  let E := O.toLevelEvolution B
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let M := O.partialConeModel B c n base
  let vector : (k : Nat) → M.ordered.BoringProductTuple M.boringSystem k → ι → κ :=
    fun k v => E.rootSetPrefixColourVector D bases roots branches hleft colour k
      (M.boringProductEquiv k v)
  obtain ⟨levels, hlevels, S, hs, hS, value, hc⟩ := hstrong M.forest M.ordered M.boringSystem vector
  refine ⟨levels, hlevels, S, hs, hS, value, ?_⟩
  intro k v hv
  dsimp only
  intro i
  let x := M.boringProductEquiv (levels k) v
  refine ⟨congrFun (hc k v hv) i, ?_, ?_, ?_⟩
  · exact RootTuple.rootSetPrefixTuple_extends E D (O.parentEdges B)
      (bases i) roots (branches i) (hleft i) (levels k) x
  · exact RootTuple.rootSetPrefixTuple_branch E D (bases i) roots (branches i) (hleft i)
      a (hbranch i) (levels k) x
  · intro b q hq
    exact RootTuple.rootSetPrefixTuple_free E D (bases i) roots (branches i) (hleft i)
      b q hq (levels k) x

/-- The same vector theorem for a colouring and prefixes presented as the
original forest's actual boring product tuples. -/
theorem partialCone_product_vector_homogeneous {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (bases : ι → O.BoringProductTuple B n)
    (a : Fin ((O.toLevelEvolution B).width 0))
    (branches : ι → Fin (((O.toLevelEvolution B).tail n).width 0))
    (hbranch : ∀ i, (O.boringProductRootEquiv B n (bases i)).1 a = branches i)
    (hcomponent : ∀ i, (O.enum n (branches i)).1 = c)
    (hleft : ∀ i r, r ∈ O.partialConeRootIndices c n base → branches i < r)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : ι → κ),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        let x := (O.partialConeModel B c n base).boringProductEquiv (levels k) v
        ∀ i,
          let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
            (O.boringProductRootEquiv B n (bases i)) (O.partialConeRootIndices c n base)
            (branches i) (hleft i) (levels k) x
          colour (n + levels k) ((O.boringProductRootEquiv B (n + levels k)).symm z) = value i ∧
          RootTuple.Extends (O.toLevelEvolution B) (O.parentEdges B)
            (O.boringProductRootEquiv B n (bases i)).1 z.1 ∧
          z.1 a = ((O.toLevelEvolution B).tail n).defaultPath (branches i) (levels k) ∧
          ∀ b q, (O.boringProductRootEquiv B n (bases i)).1 b =
              ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) 0).index q →
            z.1 b = ((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base)
              (levels k)).index (x.1 q) :=
  O.partialCone_prefix_vector_homogeneous B c n base
    (fun i => O.boringProductRootEquiv B n (bases i)) a branches hbranch hcomponent hleft
    (O.productColourToRoots B colour) hstrong

/-- The manuscript's vector step for actual product prefixes that share all
free base nodes: a single strong product homogenizes their original colours,
each omitted-tree endpoint follows its own default path, and every free
endpoint is the selected ambient cone-product node. -/
theorem partialCone_aligned_product_vector_homogeneous {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (bases : ι → O.BoringProductTuple B n)
    (hbase : ∀ i j, ((bases i).1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : ι → κ),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        let M := O.partialConeModel B c n base
        let x := M.boringProductEquiv (levels k) v
        let hleft := fun i => O.partialCone_lex_first_left B c n base (bases i) hfirst
        ∀ i,
          let branch := (O.boringProductRootEquiv B n (bases i)).1 (O.rootIndexEquiv.symm c)
          let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
            (O.boringProductRootEquiv B n (bases i)) (O.partialConeRootIndices c n base)
            branch (hleft i) (levels k) x
          colour (n + levels k) ((O.boringProductRootEquiv B (n + levels k)).symm z) = value i ∧
          z.1 (O.rootIndexEquiv.symm c) =
            ((O.toLevelEvolution B).tail n).defaultPath branch (levels k) ∧
          ∀ j,
            let node : M.forest.Level (0 + levels k) := ⟨j, v.1 j⟩
            let nodek : ((T.without c).coneForest n base).Level (levels k) :=
              (Nat.zero_add (levels k)) ▸ node
            O.enum (n + levels k) (z.1 (O.rootIndexEquiv.symm (c.succAbove j))) =
              T.withoutEmbed c (((T.without c).coneLevelEquiv n base (levels k)) nodek).1 := by
  let a := O.rootIndexEquiv.symm c
  let branches := fun i => (O.boringProductRootEquiv B n (bases i)).1 a
  let hleft := fun i => O.partialCone_lex_first_left B c n base (bases i) hfirst
  have hbranch : ∀ i, (O.boringProductRootEquiv B n (bases i)).1 a = branches i := fun _ => rfl
  have hcomponent : ∀ i, (O.enum n (branches i)).1 = c := by
    intro i
    exact O.boringProductRootEquiv_component_label B n (bases i) c
  obtain ⟨levels, hlevels, S, hs, hS, value, hc⟩ :=
    O.partialCone_product_vector_homogeneous B c n base bases a branches hbranch hcomponent
      hleft colour hstrong
  refine ⟨levels, hlevels, S, hs, hS, value, ?_⟩
  intro k v hv
  dsimp only
  intro i
  have h := hc k v hv i
  refine ⟨h.1, h.2.2.1, ?_⟩
  intro j
  exact O.partialCone_product_prefix_free_endpoint B c n base (bases i) (branches i)
    (hleft i) j (hbase i j) (levels k) v

end OrderedForest
end BoringMilliken
