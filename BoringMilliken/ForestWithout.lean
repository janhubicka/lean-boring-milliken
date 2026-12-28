import BoringMilliken.RootBranchConditioning
import BoringMilliken.ForestTuples
import BoringMilliken.RelabelEvolution

/-! # The forest remaining after fixing the first branch

Remove its tree coordinate, inherit the level order, and transport the
branch-conditioned boring system to the resulting actual forest. -/

namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest (d + 1)) (c : Fin (d + 1))

/-- The forest obtained by omitting one coordinate. -/
def without : Forest d := fun i => T (c.succAbove i)

/-- The remaining coordinates enumerate the complement of the omitted one. -/
noncomputable def omitCoordEquiv : Fin d ≃ {j : Fin (d + 1) // j ≠ c} := by
  apply Equiv.ofBijective (fun i => ⟨c.succAbove i, Fin.succAbove_ne c i⟩)
  constructor
  · intro i j h
    apply (Fin.succAboveEmb c).injective
    exact congrArg Subtype.val h
  · intro ⟨j, hj⟩
    have hm : j ∈ Set.range c.succAbove := by
      rw [Fin.range_succAbove]
      simpa using hj
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, Subtype.ext hi⟩

/-- View the remaining forest nodes as the original nodes outside the
omitted component. -/
noncomputable def omitLevelEquiv (k : Nat) :
    (T.without c).Level k ≃ {z : T.Level k // z.1 ≠ c} :=
  (Equiv.sigmaCongrLeft (omitCoordEquiv c)).trans
    (Equiv.subtypeSigmaEquiv (fun j => {x : T j // (T j).level x = k})
      (fun j => j ≠ c)).symm

theorem omitLevelEquiv_val (k : Nat) (z : (T.without c).Level k) :
    (T.omitLevelEquiv c k z).val = ⟨c.succAbove z.1, z.2⟩ := rfl

end Forest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

/-- Every nonempty ordered forest has a first root, independently of its
coordinate labels. -/
noncomputable def firstRootIndex : Fin (O.width 0) := by
  have hwidth : 0 < O.width 0 := by
    let b := O.rootIndexEquiv.symm (0 : Fin (d + 1))
    have hb := b.isLt
    omega
  exact ⟨0, hwidth⟩

theorem firstRootIndex_first (b : Fin (O.width 0)) (hb : b ≠ O.firstRootIndex) :
    O.firstRootIndex < b := by
  have hne : b.val ≠ 0 := by
    intro he
    apply hb
    apply Fin.ext
    exact he
  change 0 < b.val
  omega

/-- Ordered indices of precisely the nodes whose decoded roots lie to the
right of the distinguished root. -/
noncomputable def rightIndexEquiv (k : Nat) :
    Fin (((O.parentEdges B).rightRootNodes a k).card) ≃
      {x : Fin (O.width k) // x ∈ (O.parentEdges B).rightRootNodes a k} := by
  let e := (O.parentEdges B).rightRootSublevel a k
  let f : Fin (((O.parentEdges B).rightRootNodes a k).card) →
      {x : Fin (O.width k) // x ∈ (O.parentEdges B).rightRootNodes a k} :=
    fun i => ⟨e.index i, (OrderedSublevel.mem_range_ofFinset _ _).1 ⟨i, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply e.injective
    exact congrArg Subtype.val h
  · intro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset _ x).2 hx
    exact ⟨i, Subtype.ext hi⟩

/-- Ordered free indices enumerate the actual levels in the other trees. -/
noncomputable def rightForestLevelEquiv (k : Nat) :
    Fin (((O.parentEdges B).rightRootNodes a k).card) ≃
      (T.without (O.enum 0 a).1).Level k :=
  (O.rightIndexEquiv B a k).trans
    ((Equiv.subtypeEquiv (O.enum k)
      (fun x => O.rightRootNodes_iff_other_component B a hfirst k x)).trans
      (T.omitLevelEquiv (O.enum 0 a).1 k).symm)

theorem rightForestLevelEquiv_embed (k : Nat)
    (i : Fin (((O.parentEdges B).rightRootNodes a k).card)) :
    (T.omitLevelEquiv (O.enum 0 a).1 k (O.rightForestLevelEquiv B a hfirst k i)).val =
      O.enum k (((O.parentEdges B).rightRootSublevel a k).index i) := by
  have h := (T.omitLevelEquiv (O.enum 0 a).1 k).apply_symm_apply
    ((Equiv.subtypeEquiv (O.enum k)
      (fun x => O.rightRootNodes_iff_other_component B a hfirst k x))
      (O.rightIndexEquiv B a k i))
  calc
    _ = ((Equiv.subtypeEquiv (O.enum k)
      (fun x => O.rightRootNodes_iff_other_component B a hfirst k x))
      (O.rightIndexEquiv B a k i)).val := congrArg Subtype.val h
    _ = _ := by rfl

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest (d + 1)) (c : Fin (d + 1))

def withoutEmbed {k : Nat} (z : (T.without c).Level k) : T.Level k :=
  ⟨c.succAbove z.1, z.2⟩

theorem withoutEmbed_injective {k : Nat} :
    Function.Injective (T.withoutEmbed c : (T.without c).Level k → T.Level k) := by
  intro x y he
  apply (T.omitLevelEquiv c k).injective
  apply Subtype.ext
  exact he

theorem withoutEmbed_next {k : Nat} (z : (T.without c).Level k)
    (v : (T.without c).ChildAt z) :
    T.withoutEmbed c ((T.without c).nextNode z v) =
      T.nextNode (T.withoutEmbed c z) v := rfl

theorem nextNode_cast {k : Nat} {p q : T.Level k} (h : p = q) (v : T.ChildAt p) :
    T.nextNode q ((Equiv.cast (congrArg T.ChildAt h)) v) = T.nextNode p v := by
  cases h
  rfl

end Forest

namespace OrderedForest
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

/-- The selected indices are literally the embedded nodes in the reduced
forest. -/
theorem rightForest_embed (k : Nat)
    (i : Fin (((O.parentEdges B).rightRootNodes a k).card)) :
    T.withoutEmbed (O.enum 0 a).1 (O.rightForestLevelEquiv B a hfirst k i) =
      O.enum k (((O.parentEdges B).rightRootSublevel a k).index i) := by
  exact O.rightForestLevelEquiv_embed B a hfirst k i

/-- Immediate children of a selected ambient node are exactly children in
the corresponding component of the reduced forest. -/
noncomputable def rightForestChildEquiv (k : Nat)
    (i : Fin (((O.parentEdges B).rightRootNodes a k).card)) :
    O.Child k (((O.parentEdges B).rightRootSublevel a k).index i) ≃
      (T.without (O.enum 0 a).1).ChildAt (O.rightForestLevelEquiv B a hfirst k i) := by
  let z := O.rightForestLevelEquiv B a hfirst k i
  have he := (O.rightForest_embed B a hfirst k i).symm
  change T.ChildAt (O.enum k (((O.parentEdges B).rightRootSublevel a k).index i)) ≃
    T.ChildAt (T.withoutEmbed (O.enum 0 a).1 z)
  exact Equiv.cast (congrArg T.ChildAt he)

theorem rightForestChildEquiv_next (k : Nat)
    (i : Fin (((O.parentEdges B).rightRootNodes a k).card))
    (v : O.Child k (((O.parentEdges B).rightRootSublevel a k).index i)) :
    T.withoutEmbed (O.enum 0 a).1
      ((T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k i)
        (O.rightForestChildEquiv B a hfirst k i v)) =
      T.nextNode (O.enum k (((O.parentEdges B).rightRootSublevel a k).index i)) v := by
  rw [T.withoutEmbed_next]
  exact T.nextNode_cast (O.rightForest_embed B a hfirst k i).symm v

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
  (P : (O.toLevelEvolution B).PathFamily)
  (hbor : ∀ k, ((O.toLevelEvolution B).safety k).boring
    (Prescription.empty.insert (P.node a k) (P.child a k)))

/-- The selected next node, represented in the reduced forest, is the
actual child corresponding to the ambient edge. -/
theorem rightForest_target (k : Nat)
    (i : Fin (((O.parentEdges B).branchConditioning P a hbor).freeWidth k))
    (v : ((O.parentEdges B).branchConditioning P a hbor).freeEvolution.child k i) :
    O.rightForestLevelEquiv B a hfirst (k + 1)
      (((O.parentEdges B).branchConditioning P a hbor).freeEvolution.target k i v) =
      (T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k i)
        (O.rightForestChildEquiv B a hfirst k i v) := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  apply T.withoutEmbed_injective (O.enum 0 a).1
  calc
    _ = O.enum (k + 1) (((O.parentEdges B).rightRootSublevel a (k + 1)).index
      (C.freeEvolution.target k i v)) := O.rightForest_embed B a hfirst (k + 1) _
    _ = O.enum (k + 1) ((O.toLevelEvolution B).target k
      (((O.parentEdges B).rightRootSublevel a k).index i) v) := by
        exact congrArg (O.enum (k + 1)) (C.freeTarget_index k i v)
    _ = T.nextNode (O.enum k (((O.parentEdges B).rightRootSublevel a k).index i)) v :=
      O.target_node B k _ _
    _ = _ := (O.rightForestChildEquiv_next B a hfirst k i v).symm

/-- The inherited order turns the actual forest with the first component
removed into an ordered forest. -/
noncomputable def rightForestOrdered : OrderedForest (T.without (O.enum 0 a).1) where
  width k := (((O.parentEdges B).branchConditioning P a hbor).freeWidth k)
  enum := O.rightForestLevelEquiv B a hfirst
  coherent := by
    intro k i j hij u v
    let C := (O.parentEdges B).branchConditioning P a hbor
    let ui := (O.rightForestChildEquiv B a hfirst k i).symm u
    let vj := (O.rightForestChildEquiv B a hfirst k j).symm v
    have hu := O.rightForest_target B a hfirst P hbor k i ui
    have hv := O.rightForest_target B a hfirst P hbor k j vj
    have htu : (O.rightForestLevelEquiv B a hfirst (k + 1)).symm
        ((T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k i) u) =
        C.freeEvolution.target k i ui := by
      have hchild : (O.rightForestChildEquiv B a hfirst k i) ui = u :=
        (O.rightForestChildEquiv B a hfirst k i).apply_symm_apply u
      have hu' : (O.rightForestLevelEquiv B a hfirst (k + 1))
          (C.freeEvolution.target k i ui) =
          (T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k i) u :=
        hu.trans (congrArg ((T.without (O.enum 0 a).1).nextNode _) hchild)
      exact (congrArg (O.rightForestLevelEquiv B a hfirst (k + 1)).symm hu'.symm).trans
        ((O.rightForestLevelEquiv B a hfirst (k + 1)).symm_apply_apply _)
    have htv : (O.rightForestLevelEquiv B a hfirst (k + 1)).symm
        ((T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k j) v) =
        C.freeEvolution.target k j vj := by
      have hchild : (O.rightForestChildEquiv B a hfirst k j) vj = v :=
        (O.rightForestChildEquiv B a hfirst k j).apply_symm_apply v
      have hv' : (O.rightForestLevelEquiv B a hfirst (k + 1))
          (C.freeEvolution.target k j vj) =
          (T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k j) v :=
        hv.trans (congrArg ((T.without (O.enum 0 a).1).nextNode _) hchild)
      exact (congrArg (O.rightForestLevelEquiv B a hfirst (k + 1)).symm hv'.symm).trans
        ((O.rightForestLevelEquiv B a hfirst (k + 1)).symm_apply_apply _)
    exact lt_of_eq_of_lt htu (lt_of_lt_of_eq
      (C.freeEvolution.target_order k i j hij ui vj) htv.symm)

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
  (P : (O.toLevelEvolution B).PathFamily)
  (hbor : ∀ k, ((O.toLevelEvolution B).safety k).boring
    (Prescription.empty.insert (P.node a k) (P.child a k)))

/-- Transport the induced ordered safety to the actual remaining forest. -/
noncomputable def rightForestBoringSystem :
    (O.rightForestOrdered B a hfirst P hbor).BoringSystem :=
  fun k => ((((O.parentEdges B).branchConditioning P a hbor).freeEvolution).safety k).transport
    (O.rightForestChildEquiv B a hfirst k)

/-- The immediate target in the actual forest is the conditioned target,
with the corresponding child relabelling. -/
theorem rightForestOrdered_target (k : Nat)
    (i : Fin ((O.rightForestOrdered B a hfirst P hbor).width k))
    (v : (O.rightForestOrdered B a hfirst P hbor).Child k i) :
    ((O.rightForestOrdered B a hfirst P hbor).toLevelEvolution
      (O.rightForestBoringSystem B a hfirst P hbor)).target k i v =
      (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).target k i
        ((O.rightForestChildEquiv B a hfirst k i).symm v) := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  let e := O.rightForestChildEquiv B a hfirst k i
  let u := e.symm v
  have hn := O.rightForest_target B a hfirst P hbor k i u
  have hv : e u = v := e.apply_symm_apply v
  have hn' : O.rightForestLevelEquiv B a hfirst (k + 1) (C.freeEvolution.target k i u) =
      (T.without (O.enum 0 a).1).nextNode (O.rightForestLevelEquiv B a hfirst k i) v :=
    hn.trans (congrArg ((T.without (O.enum 0 a).1).nextNode _) hv)
  exact (congrArg (O.rightForestLevelEquiv B a hfirst (k + 1)).symm hn'.symm).trans
    ((O.rightForestLevelEquiv B a hfirst (k + 1)).symm_apply_apply _)

/-- At every level the reduced forest carries exactly the branch-conditioned
safety predicate, after relabelling children. -/
theorem rightForest_boring_iff (k : Nat)
    (f : Prescription ((O.rightForestOrdered B a hfirst P hbor).Child k)) :
    (O.rightForestBoringSystem B a hfirst P hbor k).boring f ↔
      ((((O.parentEdges B).branchConditioning P a hbor).freeEvolution).safety k).boring
        (Prescription.mapChildren (fun i => (O.rightForestChildEquiv B a hfirst k i).symm) f) := Iff.rfl

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
  (P : (O.toLevelEvolution B).PathFamily)
  (hbor : ∀ k, ((O.toLevelEvolution B).safety k).boring
    (Prescription.empty.insert (P.node a k) (P.child a k)))

/-- The actual reduced forest's evolution is exactly the conditioned
level evolution after its immediate children are relabelled. -/
theorem rightForestEvolution_eq_relabel :
    (O.rightForestOrdered B a hfirst P hbor).toLevelEvolution
        (O.rightForestBoringSystem B a hfirst P hbor) =
      (((O.parentEdges B).branchConditioning P a hbor).freeEvolution).relabel
        (fun k i => (O.rightForestOrdered B a hfirst P hbor).Child k i)
        (fun k i => O.rightForestChildEquiv B a hfirst k i) := by
  let C := (O.parentEdges B).branchConditioning P a hbor
  let R := O.rightForestOrdered B a hfirst P hbor
  have ht : (fun k i v => (R.toLevelEvolution (O.rightForestBoringSystem B a hfirst P hbor)).target k i v) =
      (fun k i v => C.freeEvolution.target k i ((O.rightForestChildEquiv B a hfirst k i).symm v)) := by
    funext k i v
    exact O.rightForestOrdered_target B a hfirst P hbor k i v
  change LevelEvolution.mk _ _ _ _ _ = LevelEvolution.mk _ _ _ _ _
  congr 1

end OrderedForest
end BoringMilliken
