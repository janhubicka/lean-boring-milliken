import BoringMilliken.ForestComposition
import BoringMilliken.ProductColourTransport

/-! # Full boring extension maps

Full schemes retain the endpoints of every source node, not only the
endpoints that eventually belong to their projected strong product.
Keep the existing actual endpoint-map representation and its boring
predicate. -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- A full boring extension map from level `s` over a gap of length `h`. -/
structure FullExtensionMap (s h : Nat) where
  map : O.EndpointMap s h
  full : ∀ a, map.active a
  boring : map.Boring B

namespace FullExtensionMap

variable {O B} {s h : Nat} (F : O.FullExtensionMap B s h)

noncomputable def image (a : Fin (O.width s)) : Fin (O.width (s + h)) :=
  (F.map.paths B).node a h

theorem endpoint_eq (a : Fin (O.width s)) : F.map.endpoint a = some (F.image a) := by
  cases he : F.map.endpoint a with
  | none => exact False.elim (F.full a he)
  | some z =>
    have hz := F.map.paths_agree B a z he
    change F.image a = z at hz
    rw [hz]

theorem image_descends (a : Fin (O.width s)) :
    T.Ancestor (O.enum s a) (O.enum (s + h) (F.image a)) :=
  F.map.descends a (F.image a) (F.endpoint_eq a)

theorem image_injective : Function.Injective F.image := by
  intro a b hab
  exact (O.enum s).injective (T.ancestor_unique _ _ _ (F.image_descends a)
    (by rw [hab]; exact F.image_descends b))

theorem paths_boring : (F.map.paths B).Boring (fun _ => True) h := by
  have he : F.map.active = (fun _ => True) := by
    funext a
    exact propext ⟨fun _ => trivial, fun _ => F.full a⟩
  have hb : (F.map.paths B).Boring F.map.active h := F.boring
  rw [he] at hb
  exact hb

@[ext] theorem ext_map {F Q : O.FullExtensionMap B s h}
    (he : F.map.endpoint = Q.map.endpoint) : F = Q := by
  cases F with
  | mk f hf hb =>
    cases Q with
    | mk q hq hqb =>
      cases f
      cases q
      cases he
      rfl

theorem ext_image {F Q : O.FullExtensionMap B s h}
    (he : F.image = Q.image) : F = Q := by
  apply ext_map
  funext a
  rw [F.endpoint_eq, Q.endpoint_eq, he]

instance : Finite (O.FullExtensionMap B s h) :=
  Finite.of_injective (fun F => F.map.endpoint) fun _ _ he => ext_map he

/-- Boring partial maps extend on the whole level without changing any
prescribed endpoint, including when the prescribed domain is empty. -/
noncomputable def ofPartial (P : O.EndpointMap s h) (hp : P.Boring B) :
    O.FullExtensionMap B s h where
  map := P.completionMap B
  full := by intro a; simp [EndpointMap.active, EndpointMap.completionMap]
  boring := P.completionMap_boring B hp

theorem ofPartial_agrees (P : O.EndpointMap s h) (hp : P.Boring B)
    (a : Fin (O.width s)) (z : Fin (O.width (s + h))) (hz : P.endpoint a = some z) :
    (ofPartial P hp).image a = z := by
  have he := (ofPartial P hp).endpoint_eq a
  change (P.completionMap B).endpoint a = _ at he
  rw [P.completionMap_agrees B a z hz] at he
  exact (Option.some.inj he).symm

/-- The gap-zero full boring map at any level. -/
def identity (s : Nat) : O.FullExtensionMap B s 0 where
  map := O.identityEndpoint s
  full := by intro a; simp [EndpointMap.active, identityEndpoint]
  boring := O.identityEndpoint_boring B s

/-- At the roots, the map is equivalent to its boring product tuple. -/
noncomputable def rootProduct (F : O.FullExtensionMap B 0 h) :
    O.BoringProductTuple B h :=
  (O.boringProductTailEquiv B h).symm
    ⟨F.image, F.map.paths B, (fun _ => rfl), F.paths_boring⟩

noncomputable def ofRootProduct (v : O.BoringProductTuple B h) :
    O.FullExtensionMap B 0 h where
  map := O.rootTupleEndpoint B (O.productToRoot B v.1)
    (O.productToRoot_follows B v.1)
  full := by intro a; simp [EndpointMap.active, rootTupleEndpoint]
  boring := (O.product_boring_iff_endpoint B v.1).1 v.2

theorem ofRootProduct_image (v : O.BoringProductTuple B h) (a : Fin (O.width 0)) :
    (ofRootProduct v).image a = O.productToRoot B v.1 a := by
  exact (ofRootProduct v).map.paths_agree B a _ rfl

theorem rootProduct_toRoot (F : O.FullExtensionMap B 0 h) :
    O.productToRoot B F.rootProduct.1 = F.image :=
  congrArg Subtype.val ((O.boringProductTailEquiv B h).apply_symm_apply _)

theorem ofRootProduct_rootProduct (F : O.FullExtensionMap B 0 h) :
    ofRootProduct F.rootProduct = F := by
  apply ext_image
  funext a
  exact (ofRootProduct_image F.rootProduct a).trans (congrFun F.rootProduct_toRoot a)

theorem rootProduct_ofRootProduct (v : O.BoringProductTuple B h) :
    (ofRootProduct v).rootProduct = v := by
  apply (O.boringProductTailEquiv B h).injective
  apply Subtype.ext
  exact ((ofRootProduct v).rootProduct_toRoot).trans (funext (ofRootProduct_image v))

noncomputable def rootProductEquiv (h : Nat) :
    O.FullExtensionMap B 0 h ≃ O.BoringProductTuple B h where
  toFun := rootProduct
  invFun := ofRootProduct
  left_inv := ofRootProduct_rootProduct
  right_inv := rootProduct_ofRootProduct

end FullExtensionMap
end OrderedForest
end BoringMilliken
