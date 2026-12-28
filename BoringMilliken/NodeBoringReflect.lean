import BoringMilliken.DefaultStrongChild
import BoringMilliken.ProductAssembly
import BoringMilliken.GenericThinPaths

/-! # Basic edges along an ambient boring node -/
namespace BoringMilliken
namespace OrderedSafety

/-- A singleton restriction of a boring prescription is boring. -/
theorem boring_singleton_of_some {m : Nat} {C : Fin m → Type u}
    (D : OrderedSafety C) (f : Prescription C) (hf : D.boring f)
    (i : Fin m) (v : C i) (hfv : f i = some v) :
    D.boring (Prescription.empty.insert i v) := by
  have h := D.hereditary f hf (fun j => decide (j = i))
  have he : f.restrict (fun j => decide (j = i)) = Prescription.empty.insert i v := by
    funext j
    by_cases hj : i = j
    · subst j
      simp [Prescription.restrict, hfv]
    · have hji : j ≠ i := Ne.symm hj
      simp [Prescription.restrict, Prescription.insert, Prescription.empty, hj, hji]
  rw [he] at h
  exact h

end OrderedSafety

namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem singleton_product_index (x : U)
    (a : Fin (((O.toLevelEvolution B).tail 0).width 0)) :
    HEq (O.productToRoot B (h := U.level x) (singletonProduct U x) a)
      (O.nodeIndex B x) := by
  have hi : O.rootIndexEquiv a = 0 := by
    apply Fin.ext
    have h := (O.rootIndexEquiv a).isLt
    omega
  change HEq ((O.enum (0 + U.level x)).symm
    ⟨O.rootIndexEquiv a, (singletonProduct U x) (O.rootIndexEquiv a)⟩)
    ((O.enum (0 + (U.level x + 0))).symm ⟨0, ⟨x, by simp [singletonForest]⟩⟩)
  rw [hi]
  have he : 0 + U.level x = 0 + (U.level x + 0) := by omega
  cases he
  rfl

private theorem path_node_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {m n : Nat} (he : m = n) : HEq (P.node a m) (P.node a n) := by
  cases he
  rfl

private theorem boring_insert_heq {m : Nat} {C : Fin m → Type u}
    (D : OrderedSafety C) (a b : Fin m) (ha : a = b) (v : C a) (w : C b)
    (hv : HEq v w) (hbor : D.boring (Prescription.empty.insert a v)) :
    D.boring (Prescription.empty.insert b w) := by
  cases ha
  cases hv
  exact hbor

/-- If an actual ambient child is a boring node, then its unique incoming
edge is boring as a singleton basic extension map. -/
theorem indexed_child_boring_of_nodeBoring (s : Nat) (a : Fin (O.width s))
    (v : O.Child s a)
    (hy : O.NodeBoring B ((O.enum (s + 1) (((O.toLevelEvolution B).tail s).target 0 a v)).2.1)) :
    (B s).boring (Prescription.empty.insert a v) := by
  let E := O.toLevelEvolution B
  let F := E.tail 0
  let q := (E.tail s).target 0 a v
  let y := (O.enum (s + 1) q).2.1
  have hylevel : U.level y = s + 1 := (O.enum (s + 1) q).2.2
  obtain ⟨P, hPnode, hP⟩ := hy
  let he : F = E := E.tail_zero
  let Q : E.PathFamily := he ▸ P
  let r : Fin (F.width 0) := (O.rootIndexEquiv).symm 0
  have hQbor : Q.Boring (fun _ => True) (U.level y) :=
    transport_path_boring_full he.symm P (U.level y) hP
  have hQend : Q.node r (s + 1) = q := by
    apply eq_of_heq
    have h₁ := (path_node_heq Q r hylevel).symm
    have h₂ := transport_path_node he.symm P r r HEq.rfl (U.level y)
    have h₃ := heq_of_eq (hPnode r)
    have h₄ := O.singleton_product_index B y r
    have h₅ := O.nodeIndex_enum B (s + 1) q
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  have hparent : Q.node r s = a := by
    let D := O.parentEdges B
    have h₁ := D.parent_target s (Q.node r s) (Q.child r s)
    have h₂ := D.parent_target s a v
    have hs := Q.step r s
    have hnext : E.target s (Q.node r s) (Q.child r s) = E.target s a v := hs.symm.trans hQend
    exact h₁.symm.trans ((congrArg (D.parent s) hnext).trans h₂)
  have hchild : HEq (Q.child r s) v := by
    have hs := Q.step r s
    have hnext : E.target s (Q.node r s) (Q.child r s) = E.target s a v := hs.symm.trans hQend
    have hp : (⟨Q.node r s, Q.child r s⟩ : Σ x : Fin (E.width s), E.child s x) = ⟨a, v⟩ :=
      O.edge_targets_injective B s hnext
    exact (Sigma.mk.inj hp).2
  have hf := hQbor s (by omega)
  have hspecific := Q.induced_selected (fun _ => True) r trivial s
  have hsingle := OrderedSafety.boring_singleton_of_some (E.safety s) (Q.induced (fun _ => True) s)
    hf (Q.node r s) (Q.child r s) hspecific
  exact boring_insert_heq (B s) _ _ hparent _ _ hchild hsingle


/-- The immediate predecessor of a boring ambient node is boring. -/
theorem indexed_parent_boring_of_nodeBoring (s : Nat) (a : Fin (O.width s))
    (v : O.Child s a)
    (hy : O.NodeBoring B ((O.enum (s + 1) (((O.toLevelEvolution B).tail s).target 0 a v)).2.1)) :
    O.NodeBoring B (O.enum s a).2.1 := by
  let E := O.toLevelEvolution B
  let F := E.tail 0
  let q := (E.tail s).target 0 a v
  let y := (O.enum (s + 1) q).2.1
  let x := (O.enum s a).2.1
  have hylevel : U.level y = s + 1 := (O.enum (s + 1) q).2.2
  have hxlevel : U.level x = s := (O.enum s a).2.2
  obtain ⟨P, hPnode, hP⟩ := hy
  let he : F = E := E.tail_zero
  let Q : E.PathFamily := he ▸ P
  let r : Fin (F.width 0) := (O.rootIndexEquiv).symm 0
  have hQend : Q.node r (s + 1) = q := by
    apply eq_of_heq
    have h₁ := (path_node_heq Q r hylevel).symm
    have h₂ := transport_path_node he.symm P r r HEq.rfl (U.level y)
    have h₃ := heq_of_eq (hPnode r)
    have h₄ := O.singleton_product_index B y r
    have h₅ := O.nodeIndex_enum B (s + 1) q
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  have hparent : Q.node r s = a := by
    let D := O.parentEdges B
    have h₁ := D.parent_target s (Q.node r s) (Q.child r s)
    have h₂ := D.parent_target s a v
    have hs := Q.step r s
    have hnext : E.target s (Q.node r s) (Q.child r s) = E.target s a v := hs.symm.trans hQend
    exact h₁.symm.trans ((congrArg (D.parent s) hnext).trans h₂)
  have hstart : HEq (P.node r (U.level x)) a := by
    have h₁ := path_node_heq P r hxlevel
    have h₂ := (transport_path_node he.symm P r r HEq.rfl s).symm
    exact h₁.trans (h₂.trans (heq_of_eq hparent))
  have hroots : ∀ b : Fin (F.width 0), b = r := by
    intro b
    apply O.rootIndexEquiv.injective
    exact Subsingleton.elim _ _
  refine ⟨P, ?_, ?_⟩
  · intro b
    have htarget : HEq (O.productToRoot B (h := U.level x) (singletonProduct U x) r) a :=
      (O.singleton_product_index B x r).trans (O.nodeIndex_enum B s a)
    apply eq_of_heq
    rw [hroots b]
    exact hstart.trans htarget.symm
  · intro k hk
    apply hP k
    change k < U.level y
    have hk' : k < U.level x := hk
    omega


/-- An ambient child is boring exactly when its parent is boring and its
incoming singleton edge is boring. -/
theorem indexed_child_nodeBoring_iff (s : Nat) (a : Fin (O.width s)) (v : O.Child s a) :
    O.NodeBoring B ((O.enum (s + 1) (((O.toLevelEvolution B).tail s).target 0 a v)).2.1) ↔
      O.NodeBoring B (O.enum s a).2.1 ∧ (B s).boring (Prescription.empty.insert a v) := by
  constructor
  · intro hy
    exact ⟨O.indexed_parent_boring_of_nodeBoring B s a v hy,
      O.indexed_child_boring_of_nodeBoring B s a v hy⟩
  · rintro ⟨hx, hv⟩
    exact O.nodeBoring_of_indexed_boring_child B s a v hx hv

private theorem singletonChild_cast_value {s : Nat} (p q : (singletonForest U).Level s)
    (he : p = q) (v : (singletonForest U).ChildAt q) :
    ((he.symm ▸ v : (singletonForest U).ChildAt p)).1 = v.1 := by
  cases he
  rfl

/-- Every ambient ancestor of a boring node is boring. -/
theorem nodeBoring_ancestor {x y : U} (hxy : x ≤ y) (hy : O.NodeBoring B y) :
    O.NodeBoring B x := by
  have aux : ∀ n (z : U), U.level z = n → x ≤ z → O.NodeBoring B z → O.NodeBoring B x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzlevel hxz hzboring
      by_cases he : x = z
      · exact he.symm ▸ hzboring
      · have hxzlt : x < z := lt_of_le_of_ne hxz he
        have hzbot : z ≠ (⊥ : U) := ne_of_gt (lt_of_le_of_lt bot_le hxzlt)
        have hcov : Order.pred z ⋖ z :=
          Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hzbot)
        let p := Order.pred z
        let s := U.level p
        let a := (O.enum s).symm ⟨0, ⟨p, rfl⟩⟩
        have ha : O.enum s a = ⟨0, ⟨p, rfl⟩⟩ := (O.enum s).apply_symm_apply _
        let v₀ : (singletonForest U).ChildAt (⟨0, ⟨p, rfl⟩⟩ : (singletonForest U).Level s) := ⟨z, hcov⟩
        let v : O.Child s a := by
          change (singletonForest U).ChildAt (O.enum s a)
          exact ha.symm ▸ v₀
        have hv : ((singletonForest U).nextNode (O.enum s a) v).2.1 = z := by
          change v.1 = z
          exact singletonChild_cast_value (O.enum s a) _ ha v₀
        have hnode : (O.enum (s + 1) (((O.toLevelEvolution B).tail s).target 0 a v)).2.1 = z := by
          change (O.enum (s + 1) ((O.toLevelEvolution B).target s a v)).2.1 = z
          rw [O.target_node B s a v]
          exact hv
        have hparent : O.NodeBoring B (O.enum s a).2.1 :=
          O.indexed_parent_boring_of_nodeBoring B s a v (hnode.symm ▸ hzboring)
        have hpboring : O.NodeBoring B p := by
          rw [ha] at hparent
          exact hparent
        have hlt : U.level p < n := (U.level_lt hcov.lt).trans_eq hzlevel
        exact ih (U.level p) hlt p rfl (Order.le_pred_of_lt hxzlt) hpboring
  exact aux (U.level y) y rfl hxy hy

end OrderedForest
end BoringMilliken
