import BoringMilliken.ForestEndpoints
import BoringMilliken.RootTuples

/-! # Product tuples in the actual forest

A root-indexed tuple with one endpoint in each original component corresponds
bijectively to a synchronized product of actual ambient-tree levels. Its
boringness agrees exactly with boringness of the corresponding root-to-endpoint
map. This is a finite-level identification, not a Halpern--Läuchli theorem.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The selected endpoint above each root stays in its own tree. -/
def RootTupleFollowsComponents {h : Nat}
    (x : ((O.toLevelEvolution B).tail 0).RootTuple h) : Prop :=
  ∀ a, (O.enum (0 + h) (x a)).1 = (O.enum 0 a).1

/-- Every boring root tuple has exactly one node in each tree. -/
theorem boring_rootTuple_components {h : Nat}
    {x : ((O.toLevelEvolution B).tail 0).RootTuple h} (hx : x.Boring) :
    O.RootTupleFollowsComponents B x := by
  obtain ⟨P, hp, _⟩ := hx
  intro a
  have hr := (O.shiftedEdges B 0).root_node P a h
  rw [hp a] at hr
  have ha := O.shifted_root_ancestor B 0 h (x a)
  rw [hr] at ha
  exact ha.1.symm

/-- The root-to-endpoint map associated with a coordinate-preserving tuple. -/
def rootTupleEndpoint {h : Nat} (x : ((O.toLevelEvolution B).tail 0).RootTuple h)
    (hx : O.RootTupleFollowsComponents B x) : O.EndpointMap 0 h where
  endpoint := fun a => some (x a)
  descends := by
    intro a z hz
    have he : x a = z := Option.some.inj hz
    subst z
    have ha := O.shifted_root_ancestor B 0 h (x a)
    have hc : (O.enum 0 ((O.shiftedEdges B 0).root h (x a))).1 =
        (O.enum 0 a).1 := ha.1.trans (hx a)
    have hr : (O.shiftedEdges B 0).root h (x a) = a := by
      apply (O.enum 0).injective
      apply T.rootEquiv.symm.injective
      exact hc
    rw [hr] at ha
    exact ha

/-- The abstract tuple predicate is exactly the manuscript's boring root map. -/
theorem rootTuple_boring_iff_endpoint {h : Nat}
    (x : ((O.toLevelEvolution B).tail 0).RootTuple h)
    (hx : O.RootTupleFollowsComponents B x) :
    x.Boring ↔ (O.rootTupleEndpoint B x hx).Boring B := by
  let F := O.rootTupleEndpoint B x hx
  have hactive : F.active = (fun _ => True) := by
    funext a
    apply propext
    simp [F, rootTupleEndpoint, EndpointMap.active]
  constructor
  · rintro ⟨P, hp, hb⟩
    apply (F.boring_iff_paths B P ?_).2
    · rw [hactive]
      exact hb
    · intro a z hz
      have he : x a = z := Option.some.inj hz
      exact (hp a).trans he
  · intro hb
    refine ⟨F.paths B, ?_, ?_⟩
    · intro a
      exact F.paths_agree B a (x a) rfl
    · change (F.paths B).Boring F.active h at hb
      rw [hactive] at hb
      exact hb

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace Forest
variable {d : Nat} (T : Forest d)
/-- The synchronized level product of the actual coordinate trees. -/
abbrev ProductLevel (h : Nat) := ∀ i : Fin d, {x : T i // (T i).level x = h}
end Forest

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Initial level indices enumerate the coordinate trees. -/
noncomputable def rootIndexEquiv : Fin (O.width 0) ≃ Fin d :=
  (O.enum 0).trans T.rootEquiv.symm

theorem rootIndexEquiv_apply (a : Fin (O.width 0)) :
    O.rootIndexEquiv a = (O.enum 0 a).1 := rfl

/-- Read an actual product tuple as a component-preserving root tuple. -/
noncomputable def productToRoot {h : Nat} (v : T.ProductLevel (0 + h)) :
    ((O.toLevelEvolution B).tail 0).RootTuple h :=
  fun a => (O.enum (0 + h)).symm ⟨O.rootIndexEquiv a, v (O.rootIndexEquiv a)⟩

theorem productToRoot_follows {h : Nat} (v : T.ProductLevel (0 + h)) :
    O.RootTupleFollowsComponents B (O.productToRoot B v) := by
  intro a
  change (O.enum (0 + h) ((O.enum (0 + h)).symm
    ⟨O.rootIndexEquiv a, v (O.rootIndexEquiv a)⟩)).1 = _
  rw [Equiv.apply_symm_apply]
  exact O.rootIndexEquiv_apply a

/-- Read a component-preserving root tuple as an actual product tuple. -/
noncomputable def rootToProduct {h : Nat}
    (x : ((O.toLevelEvolution B).tail 0).RootTuple h)
    (hx : O.RootTupleFollowsComponents B x) : T.ProductLevel (0 + h) := fun i => by
  let a := O.rootIndexEquiv.symm i
  let z := O.enum (0 + h) (x a)
  have he : z.1 = i := by
    change (O.enum (0 + h) (x a)).1 = i
    rw [hx a, ← O.rootIndexEquiv_apply, O.rootIndexEquiv.apply_symm_apply]
  exact he ▸ z.2

private theorem sigma_cast_fst {α : Type u} {β : α → Type v} {i j : α}
    (he : i = j) (z : β i) : (⟨j, he ▸ z⟩ : Σ k, β k) = ⟨i, z⟩ := by
  cases he
  rfl

/-- The selected product node is exactly the original forest endpoint. -/
theorem rootToProduct_spec {h : Nat}
    (x : ((O.toLevelEvolution B).tail 0).RootTuple h)
    (hx : O.RootTupleFollowsComponents B x) (i : Fin d) :
    (⟨i, O.rootToProduct B x hx i⟩ : T.Level (0 + h)) =
      O.enum (0 + h) (x (O.rootIndexEquiv.symm i)) := by
  dsimp only [rootToProduct]
  exact sigma_cast_fst _ _

/-- Converting a product tuple to root indices and back preserves each node. -/
theorem rootToProduct_productToRoot {h : Nat} (v : T.ProductLevel (0 + h)) :
    O.rootToProduct B (O.productToRoot B v) (O.productToRoot_follows B v) = v := by
  funext i
  have hs := O.rootToProduct_spec B (O.productToRoot B v) (O.productToRoot_follows B v) i
  simp only [productToRoot, Equiv.apply_symm_apply] at hs
  rw [O.rootIndexEquiv.apply_symm_apply] at hs
  exact eq_of_heq (Sigma.mk.inj hs).2

/-- Converting a component-preserving root tuple to product nodes and back
preserves each endpoint. -/
theorem productToRoot_rootToProduct {h : Nat}
    (x : ((O.toLevelEvolution B).tail 0).RootTuple h)
    (hx : O.RootTupleFollowsComponents B x) :
    O.productToRoot B (O.rootToProduct B x hx) = x := by
  funext a
  change Fin (O.width 0) at a
  apply (O.enum (0 + h)).injective
  change (O.enum (0 + h)) ((O.enum (0 + h)).symm
    ⟨O.rootIndexEquiv a, (O.rootToProduct B x hx) (O.rootIndexEquiv a)⟩) = _
  rw [Equiv.apply_symm_apply]
  have hs := O.rootToProduct_spec B x hx (O.rootIndexEquiv a)
  simp only [Equiv.symm_apply_apply] at hs
  exact hs

/-- Product tuples are exactly the root-indexed tuples that remain in their
original coordinate trees. -/
noncomputable def productRootEquiv {h : Nat} :
    T.ProductLevel (0 + h) ≃
      {x : ((O.toLevelEvolution B).tail 0).RootTuple h // O.RootTupleFollowsComponents B x} where
  toFun v := ⟨O.productToRoot B v, O.productToRoot_follows B v⟩
  invFun x := O.rootToProduct B x.1 x.2
  left_inv := O.rootToProduct_productToRoot B
  right_inv := by
    intro x
    apply Subtype.ext
    exact O.productToRoot_rootToProduct B x.1 x.2

/-- The synchronized product tuple is boring exactly when its actual
root-to-endpoint extension map is boring. -/
theorem product_boring_iff_endpoint {h : Nat} (v : T.ProductLevel (0 + h)) :
    (O.productToRoot B v).Boring ↔
      (O.rootTupleEndpoint B (O.productToRoot B v) (O.productToRoot_follows B v)).Boring B :=
  O.rootTuple_boring_iff_endpoint B _ _

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The path-family image is the actual endpoint selected by the map. -/
theorem rootTuple_endpoint_image_spec {m h : Nat}
    (F : O.EndpointMap m h) (x : (O.toLevelEvolution B).RootTuple m)
    (hdom : ∀ a, F.active (x a)) (a : Fin (O.width 0)) :
    F.endpoint (x a) = some ((F.paths B).node (x a) h) := by
  cases he : F.endpoint (x a) with
  | none => exact False.elim ((hdom a) he)
  | some z =>
      rw [F.paths_agree B (x a) z he]
      rfl

/-- An actual boring partial endpoint map preserves and reflects the joint
boringness of any root tuple contained in its domain. -/
theorem rootTuple_endpoint_image_boring_iff {m h : Nat}
    (F : O.EndpointMap m h) (x : (O.toLevelEvolution B).RootTuple m)
    (hf : F.Boring B) (hdom : ∀ a, F.active (x a)) :
    LevelEvolution.RootTuple.Boring (O.toLevelEvolution B)
      (fun a => (F.paths B).node (x a) h) ↔ x.Boring :=
  LevelEvolution.RootTuple.boring_image_iff (O.toLevelEvolution B)
    (O.parentEdges B) x (F.paths B) F.active hf hdom

/-- An endpoint map preserves the component of each tuple coordinate. -/
theorem rootTuple_endpoint_image_components {m h : Nat}
    (F : O.EndpointMap m h) (x : (O.toLevelEvolution B).RootTuple m)
    (hdom : ∀ a, F.active (x a))
    (hx : ∀ a, (O.enum m (x a)).1 = (O.enum 0 a).1) :
    ∀ a, (O.enum (m + h) ((F.paths B).node (x a) h)).1 = (O.enum 0 a).1 := by
  intro a
  have ha := F.descends (x a) ((F.paths B).node (x a) h)
    (O.rootTuple_endpoint_image_spec B F x hdom a)
  exact ha.1.symm.trans (hx a)

end OrderedForest
end BoringMilliken
