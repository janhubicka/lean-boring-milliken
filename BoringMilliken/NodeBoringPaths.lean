import BoringMilliken.DefaultNodeBoring
import BoringMilliken.GapTransport

/-! # Extending a boring node along a boring path -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- The ambient enumeration index of a node at its own level. -/
noncomputable def nodeIndex (x : U) :
    Fin ((((O.toLevelEvolution B).tail 0).tail (U.level x)).width 0) := by
  change Fin (O.width (0 + (U.level x + 0)))
  exact (O.enum (0 + (U.level x + 0))).symm ⟨0, ⟨x, by simp [singletonForest]⟩⟩

private theorem enum_single_heq {s t : Nat} (he : s = t) (x : U)
    (hx : U.level x = s) (hy : U.level x = t) :
    HEq ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩) ((O.enum t).symm ⟨0, ⟨x, hy⟩⟩) := by
  cases he
  rfl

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
  exact O.enum_single_heq (by omega) x (by simp) (by simp)

private theorem nodeIndex_heq (x : U) :
    HEq (O.nodeIndex B x) ((O.enum (U.level x)).symm ⟨0, ⟨x, rfl⟩⟩) := by
  change HEq ((O.enum (0 + (U.level x + 0))).symm ⟨0, ⟨x, by simp [singletonForest]⟩⟩)
    ((O.enum (U.level x)).symm ⟨0, ⟨x, rfl⟩⟩)
  exact O.enum_single_heq (by omega) x (by simp) rfl

private theorem path_node_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {m n : Nat} (he : m = n) : HEq (P.node a m) (P.node a n) := by
  cases he
  rfl

/-- A boring path from a boring node ends at a boring node. Its path family
may make arbitrary choices away from the single active source. -/
theorem nodeBoring_of_boring_path (x : U) (h : Nat)
    (Q : (((O.toLevelEvolution B).tail 0).tail (U.level x)).PathFamily)
    (hx : O.NodeBoring B x)
    (hQ : Q.Boring (fun a => a = O.nodeIndex B x) h) :
    O.NodeBoring B
      ((O.enum (0 + (U.level x + h)) (Q.node (O.nodeIndex B x) h)).2.1) := by
  let E := O.toLevelEvolution B
  let F := E.tail 0
  let n := U.level x
  let a := O.nodeIndex B x
  let z := (O.enum (0 + (n + h)) (Q.node a h)).2.1
  have hz : U.level z = 0 + (n + h) := (O.enum (0 + (n + h)) (Q.node a h)).2.2
  obtain ⟨P, hPnode, hP⟩ := hx
  have hstart : ∀ b, P.node b n = a := by
    intro b
    apply eq_of_heq
    exact (heq_of_eq (hPnode b)).trans (O.singleton_product_index B x b)
  obtain ⟨R, hR, hRend⟩ := F.compose_paths P n Q (fun _ => True) (fun q => q = a) h hP hQ
  have hRfull : R.Boring (fun _ => True) (n + h) :=
    R.boring_restrict _ _ _ hR (by intro b hb; exact ⟨trivial, hstart b⟩)
  have hRz : R.Boring (fun _ => True) (U.level z) := by simpa [hz] using hRfull
  refine ⟨R, ?_, hRz⟩
  intro b
  have hend : R.node b (n + h) = Q.node a h := by
    have he := hRend b ⟨trivial, hstart b⟩
    simpa [hstart b] using he
  have hidx : (O.enum (0 + (n + h))).symm ⟨0, ⟨z, hz⟩⟩ = Q.node a h :=
    O.singletonEnum_inverse (0 + (n + h)) (Q.node a h)
  have htarget : HEq (O.productToRoot B (h := U.level z) (singletonProduct U z) b) (Q.node a h) :=
    (O.singleton_product_index B z b).trans
      ((O.nodeIndex_heq B z).trans ((O.enum_single_heq hz z rfl hz).trans (heq_of_eq hidx)))
  apply eq_of_heq
  have hz' : U.level z = n + h := by omega
  exact (path_node_heq R b hz').trans ((heq_of_eq hend).trans htarget.symm)


/-- A boring immediate edge out of a boring node has a boring endpoint. -/
theorem nodeBoring_of_boring_child (x : U)
    (v : (((O.toLevelEvolution B).tail 0).tail (U.level x)).child 0 (O.nodeIndex B x))
    (hx : O.NodeBoring B x)
    (hv : ((((O.toLevelEvolution B).tail 0).tail (U.level x)).safety 0).boring
      (Prescription.empty.insert (O.nodeIndex B x) v)) :
    O.NodeBoring B
      ((O.enum (0 + (U.level x + 1))
        ((((O.toLevelEvolution B).tail 0).tail (U.level x)).target 0 (O.nodeIndex B x) v)).2.1) := by
  let E := (((O.toLevelEvolution B).tail 0).tail (U.level x))
  let a := O.nodeIndex B x
  let f : Prescription (E.child 0) := Prescription.empty.insert a v
  let c := fun j => (E.safety 0).completedChild f j
  let Q := E.afterFirst.defaultPathFamily
  let P := E.graft c Q
  have hfull : P.Boring (fun j => f j ≠ none) 1 :=
    (E.graft_boring_iff f Q 0 (E.afterFirst.defaultPathFamily_boring (fun _ => True) 0)).2 hv
  have hP : P.Boring (fun j => j = a) 1 := by
    apply P.boring_restrict (fun j => f j ≠ none) (fun j => j = a) 1 hfull
    intro j hj
    subst j
    simp [f]
  have he : c a = v := (E.safety 0).completedChild_agrees f a v (Prescription.insert_self _ _ _)
  have hp : P.node a 1 = E.target 0 a v := by
    change Q.node (E.target 0 a (c a)) 0 = _
    exact (Q.start (E.target 0 a (c a))).trans (congrArg (E.target 0 a) he)
  have hb := O.nodeBoring_of_boring_path B x 1 P hx hP
  rw [hp] at hb
  exact hb


/-- The node's canonical index agrees with the index of its ambient level
representation, with the harmless root shift made explicit. -/
theorem nodeIndex_enum (s : Nat) (a : Fin (O.width s)) :
    HEq (O.nodeIndex B (O.enum s a).2.1) a := by
  let x := (O.enum s a).2.1
  have hx : U.level x = s := (O.enum s a).2.2
  exact (O.nodeIndex_heq B x).trans
    ((O.enum_single_heq hx x rfl hx).trans (heq_of_eq (O.singletonEnum_inverse s a)))

private def childCast {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b)
    (v : E₂.child 0 b) : E₁.child 0 a := by
  cases he
  cases hab
  exact v

private theorem childCast_boring {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b)
    (v : E₂.child 0 b)
    (hv : (E₂.safety 0).boring (Prescription.empty.insert b v)) :
    (E₁.safety 0).boring (Prescription.empty.insert a (childCast he a b hab v)) := by
  cases he
  cases hab
  exact hv

private theorem childCast_target_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (v : E₂.child 0 b) :
    HEq (E₁.target 0 a (childCast he a b hab v)) (E₂.target 0 b v) := by
  cases he
  cases hab
  rfl

private theorem enum_node_heq {s t : Nat} (he : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    (O.enum s a).2.1 = (O.enum t b).2.1 := by
  cases he
  cases hab
  rfl

/-- The indexed version: a boring ambient node followed by a boring
immediate child yields a boring ambient node. -/
theorem nodeBoring_of_indexed_boring_child (s : Nat) (a : Fin (O.width s))
    (v : O.Child s a) (hx : O.NodeBoring B (O.enum s a).2.1)
    (hv : (B s).boring (Prescription.empty.insert a v)) :
    O.NodeBoring B ((O.enum (s + 1) (((O.toLevelEvolution B).tail s).target 0 a v)).2.1) := by
  let x := (O.enum s a).2.1
  let E := O.toLevelEvolution B
  let F := (E.tail 0).tail (U.level x)
  let G := E.tail s
  have hxlevel : U.level x = s := (O.enum s a).2.2
  have he : F = G := (E.tail_tail 0 (U.level x)).trans (congrArg E.tail (by omega))
  have ha : HEq (O.nodeIndex B x) a := O.nodeIndex_enum B s a
  let w := childCast he (O.nodeIndex B x) a ha v
  have hw : (F.safety 0).boring (Prescription.empty.insert (O.nodeIndex B x) w) :=
    childCast_boring he (O.nodeIndex B x) a ha v hv
  have hb := O.nodeBoring_of_boring_child B x w hx hw
  have ht := childCast_target_heq he (O.nodeIndex B x) a ha v
  have helevel : 0 + (U.level x + 1) = s + 1 := by omega
  have hnode := O.enum_node_heq helevel _ _ ht
  exact hnode ▸ hb

end OrderedForest
end BoringMilliken
