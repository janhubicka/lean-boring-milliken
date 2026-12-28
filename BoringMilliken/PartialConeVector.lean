import BoringMilliken.PartialConeGeometry
import BoringMilliken.FreeConeForest

/-! # The common vector on cones outside one component

Realize the selected roots and their descendants as an actual `d`-forest
inside a `(d+1)`-forest. This is the dimension needed for the colour-vector
application, without assuming independent safety or a tuple equivalence.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)

private theorem enum_symm_cast_heq {e : Nat} {U : Forest e} (R : OrderedForest U)
    {k l : Nat} (h : k = l) (x : U.Level k) :
    HEq ((R.enum k).symm x) ((R.enum l).symm (h ▸ x)) := by
  cases h
  rfl

/-- Enumerate the actual omitted-component cone forest by free-cone indices. -/
noncomputable def partialConeEnum (k : Nat) :
    Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card) ≃
      ((T.without c).coneForest n base).Level k :=
  (O.partialConeLevelEquiv B c n base k).trans ((T.without c).coneLevelEquiv n base k).symm

@[simp] theorem partialConeEnum_ambient (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card)) :
    T.withoutEmbed c (((T.without c).coneLevelEquiv n base k (O.partialConeEnum B c n base k i)).1) =
      O.enum (n + k) (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index i) := by
  change T.withoutEmbed c (((T.without c).coneLevelEquiv n base k)
    (((T.without c).coneLevelEquiv n base k).symm ((O.partialConeLevelEquiv B c n base k) i))).1 = _
  rw [Equiv.apply_symm_apply]
  exact O.partialConeLevelEquiv_ambient B c n base k i

/-- Cone ancestry is precisely ancestry of the corresponding ambient nodes. -/
theorem partialConeEnum_ancestor_iff {k l : Nat}
    (i : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card))
    (j : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) l).card)) :
    ((T.without c).coneForest n base).Ancestor (O.partialConeEnum B c n base k i)
        (O.partialConeEnum B c n base l j) ↔
      T.Ancestor (O.enum (n + k) (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index i))
        (O.enum (n + l) (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) l).index j)) := by
  rw [(T.without c).coneLevelEquiv_ancestor_iff n base]
  rw [← T.withoutEmbed_ancestor_iff c]
  rw [O.partialConeEnum_ambient B c n base k i, O.partialConeEnum_ambient B c n base l j]

/-- Each selected free edge is ancestry in the actual partial cone forest. -/
theorem partialConeEnum_target_ancestor (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)).width k))
    (v : ((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)).unconditionedEvolution.child k i) :
    ((T.without c).coneForest n base).Ancestor (O.partialConeEnum B c n base k i)
      (O.partialConeEnum B c n base (k + 1)
        (((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)).unconditionedEvolution.target k i v)) := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let F := D.rootSetFreeCones roots
  let G := F.unconditionedEvolution
  apply (O.partialConeEnum_ancestor_iff B c n base _ _).2
  have ht := F.target_index k i v
  change (D.rootSetIndex roots (k + 1)).index (G.target k i v) =
    ((O.toLevelEvolution B).tail n).target k ((D.rootSetIndex roots k).index i) v at ht
  rw [ht]
  have he : O.enum (n + (k + 1))
      (((O.toLevelEvolution B).tail n).target k ((D.rootSetIndex roots k).index i) v) =
      T.nextNode (O.enum (n + k) ((D.rootSetIndex roots k).index i)) v := by
    have he0 := O.target_node B (n + k) ((D.rootSetIndex roots k).index i) v
    change O.enum ((n + k) + 1)
      (((O.toLevelEvolution B).tail n).target k ((D.rootSetIndex roots k).index i) v) = _ at he0
    simpa only [Nat.add_succ] using he0
  have ha := T.ancestor_next (O.enum (n + k) ((D.rootSetIndex roots k).index i)) v
  exact he.symm ▸ ha

/-- The `d` non-omitted cones realize the common free evolution of the
original `(d+1)`-forest. -/
noncomputable def partialConeModel :
    ((O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)).ForestModel d where
  forest := (T.without c).coneForest n base
  enum := O.partialConeEnum B c n base
  target_ancestor := O.partialConeEnum_target_ancestor B c n base
  target_injective := by
    intro k i a b hab
    let D := O.shiftedEdges B n
    let roots := O.partialConeRootIndices c n base
    let F := D.rootSetFreeCones roots
    apply O.target_child_injective B (n + k) ((D.rootSetIndex roots k).index i)
    have he := congrArg (F.index (k + 1)).index hab
    have ha := F.target_index k i a
    have hb := F.target_index k i b
    exact ha.symm.trans (he.trans hb)

/-- The free endpoint selected by the tuple equivalence is the actual
ambient endpoint of the corresponding cone product coordinate. -/
theorem partialConeModel_product_endpoint (k : Nat)
    (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
      (O.partialConeModel B c n base).boringSystem k) (i : Fin d) :
    let M := O.partialConeModel B c n base
    let node : M.forest.Level (0 + k) := ⟨i, v.1 i⟩
    let nodek : ((T.without c).coneForest n base).Level k := (Nat.zero_add k) ▸ node
    O.enum (n + k)
      (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index
        (((O.partialConeModel B c n base).boringProductEquiv k v).1
          ((O.partialConeModel B c n base).ordered.rootIndexEquiv.symm i))) =
    T.withoutEmbed c (((T.without c).coneLevelEquiv n base k) nodek).1 := by
  let M := O.partialConeModel B c n base
  let node : M.forest.Level (0 + k) := ⟨i, v.1 i⟩
  let nodek : M.forest.Level k := (Nat.zero_add k) ▸ node
  have hx : (M.boringProductEquiv k v).1 (M.ordered.rootIndexEquiv.symm i) =
      (M.enum k).symm nodek := by
    apply eq_of_heq
    exact (M.boringProductEquiv_component k v i).trans
      (enum_symm_cast_heq M.ordered (Nat.zero_add k) node)
  have he := O.partialConeEnum_ambient B c n base k
    ((M.boringProductEquiv k v).1 (M.ordered.rootIndexEquiv.symm i))
  change T.withoutEmbed c (((T.without c).coneLevelEquiv n base k)
    (M.enum k ((M.boringProductEquiv k v).1 (M.ordered.rootIndexEquiv.symm i)))).1 = _ at he
  rw [hx, Equiv.apply_symm_apply] at he
  change O.enum (n + k)
    (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index
      ((M.boringProductEquiv k v).1 (M.ordered.rootIndexEquiv.symm i))) =
    T.withoutEmbed c (((T.without c).coneLevelEquiv n base k) nodek).1
  rw [hx]
  exact he.symm

/-- Apply the `d`-dimensional strong theorem to the actual non-omitted cone
forest and homogenize the vector of all chosen default branches in the
omitted component. The branch order and the full tail colouring are explicit. -/
theorem partialCone_vector_homogeneous {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (branches : ι → Fin (((O.toLevelEvolution B).tail n).width 0))
    (_hcomponent : ∀ i, (O.enum n (branches i)).1 = c)
    (hleft : ∀ i r, r ∈ O.partialConeRootIndices c n base → branches i < r)
    (colour : (k : Nat) → ((O.toLevelEvolution B).tail n).BoringRootTuple k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, Milliken.GeneralTree.StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (_ : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hlevels) (value : ι → κ),
      ∀ k (v : (O.partialConeModel B c n base).ordered.BoringProductTuple
        (O.partialConeModel B c n base).boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        (O.shiftedEdges B n).rootSetDefaultColourVector
          (O.partialConeRootIndices c n base) branches hleft colour (levels k)
          ((O.partialConeModel B c n base).boringProductEquiv (levels k) v) = value := by
  let M := O.partialConeModel B c n base
  exact M.ordered.productStrong_rootSetDefaultVector M.boringSystem (O.shiftedEdges B n)
    (O.partialConeRootIndices c n base) branches hleft M.boringRootTupleEquiv colour hstrong

end OrderedForest
end BoringMilliken
