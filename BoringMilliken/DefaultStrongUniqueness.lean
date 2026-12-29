import BoringMilliken.IntrinsicFiniteBoring

/-! # Uniqueness of default strong products

The existing prefix agreement lemma for full extension schemes shows
that the selected levels, root map, and boundary restrictions determine
the entire default strong product, including every finite prefix.
-/

namespace BoringMilliken.OrderedForest
open LevelEvolution Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The full ambient extension map following only default successors. -/
noncomputable def defaultFullMap (s h : Nat) : O.FullExtensionMap B s h := by
  let P := ((O.toLevelEvolution B).tail s).defaultPathFamily
  let F : O.EndpointMap s h := {
    endpoint := fun a => some (P.node a h)
    descends := by
      intro a z hz
      have he := Option.some.inj hz
      subst z
      have hr := (O.shiftedEdges B s).root_node P a h
      have ha := O.shifted_root_ancestor B s h (P.node a h)
      rwa [hr] at ha }
  refine ⟨F,fun a => by simp [EndpointMap.active,F],?_⟩
  apply (F.boring_iff_paths B P (by intro a z hz; exact Option.some.inj hz)).2
  exact P.boring_restrict (fun _ => True) F.active h
    (((O.toLevelEvolution B).tail s).defaultPathFamily_boring (fun _ => True) h)
    (fun _ _ => trivial)

theorem defaultFullMap_image (s h : Nat) (a : Fin (O.width s)) :
    (O.defaultFullMap B s h).image a = ((O.toLevelEvolution B).tail s).defaultPath a h := by
  exact (O.defaultFullMap B s h).map.paths_agree B a _ rfl

variable (L : Nat → Nat) (hL : StrictMono L)

/-- A scheme with the default root product and all default boundary maps. -/
noncomputable def defaultScheme : O.FullScheme B :=
  FullScheme.ofMaps L hL (FullExtensionMap.ofRootProduct (O.defaultStrongProductRoot B L))
    (fun n => O.defaultFullMap B (L n+1) (strongGap L n))

theorem defaultScheme_projection :
    (O.defaultScheme B L hL).projection = O.defaultStrongProduct B L hL := by
  apply FullScheme.ofMaps_projection_of_agrees _ _ _ _
  · rw [FullExtensionMap.rootProduct_ofRootProduct]
    exact (O.selectedForestPaths_rootProduct B L hL _ _).symm
  · intro j a z hz
    rw [O.defaultFullMap_image]
    exact O.defaultStrongProduct_boundary_default B L hL j a z hz

/-- The ambient root map follows default paths exactly when its actual
product of selected roots is the default root product. -/
theorem default_root_iff
    (S : ∀ i, StrongSubtree (T i)) (hs : ∀ i, (S i).levels = L) :
    (∀ a, O.strongAmbientRootTuple B S L hs hL a =
      (O.toLevelEvolution B).defaultPath a (L 0)) ↔
      strongRootProduct S L hs = (O.defaultStrongProductRoot B L).1 := by
  let W := O.defaultStrongProduct B L hL
  let hw := O.defaultStrongProduct_levels B L hL
  have he : O.strongAmbientRootTuple B W L hw hL =
      fun a => (O.toLevelEvolution B).defaultPath a (L 0) := by
    exact (O.selectedForestPaths_ambient_root B L hL _ _).trans
      (funext (O.defaultStrongProduct_root_path B L))
  have hr : strongRootProduct W L hw = (O.defaultStrongProductRoot B L).1 :=
    O.selectedForestPaths_rootProduct B L hL _ _
  rw [← hr]
  constructor
  · intro h
    apply (O.productRootEquiv B).injective
    apply Subtype.ext
    apply eq_of_heq
    exact (O.strongRootProduct_toRoot_heq B S L hs hL).trans
      ((heq_of_eq ((funext h).trans he.symm)).trans
        (O.strongRootProduct_toRoot_heq B W L hw hL).symm)
  · intro h a
    have H := congrArg (O.productToRoot B) h
    have H' := eq_of_heq ((O.strongRootProduct_toRoot_heq B S L hs hL).symm.trans
      ((heq_of_eq H).trans (O.strongRootProduct_toRoot_heq B W L hw hL)))
    exact (congrFun H' a).trans (congrFun he a)

/-- Finite uniqueness only needs agreement on the retained prefix,
not any assumptions on later levels of an ordinary realizer. -/
theorem defaultStrongProduct_initialPart_unique
    (S : ∀ i, StrongSubtree (T i)) (hs : ∀ i, (S i).levels = L)
    (hr : strongRootProduct S L hs = (O.defaultStrongProductRoot B L).1)
    (n : Nat)
    (hgap : ∀ j, j+1<n → ∀ a z,
      (O.strongBoundaryMap B S L hs j (strongGap L j)
        (strongGap_eq L hL j)).endpoint a = some z →
        ((O.toLevelEvolution B).tail (L j+1)).defaultPath a (strongGap L j) = z)
    (i : Fin d) :
    (S i).initialPart n = (O.defaultStrongProduct B L hL i).initialPart n := by
  have he := FullScheme.ofMaps_initialPart_of_prefix_agrees S L hs hL
    (FullExtensionMap.ofRootProduct (O.defaultStrongProductRoot B L))
    (fun j => O.defaultFullMap B (L j+1) (strongGap L j))
    (by rw [FullExtensionMap.rootProduct_ofRootProduct]; exact hr.symm) n
    (fun j hj a z hz => (O.defaultFullMap_image B _ _ _).trans (hgap j hj a z hz)) i
  change ((O.defaultScheme B L hL).projection i).initialPart n = _ at he
  rw [O.defaultScheme_projection] at he
  exact he.symm

/-- The synchronized infinite default strong product is unique. -/
theorem defaultStrongProduct_unique
    (S : ∀ i, StrongSubtree (T i)) (hs : ∀ i, (S i).levels = L)
    (hr : strongRootProduct S L hs = (O.defaultStrongProductRoot B L).1)
    (hgap : ∀ j a z,
      (O.strongBoundaryMap B S L hs j (strongGap L j)
        (strongGap_eq L hL j)).endpoint a = some z →
        ((O.toLevelEvolution B).tail (L j+1)).defaultPath a (strongGap L j) = z) :
    S = O.defaultStrongProduct B L hL := by
  have he := FullScheme.ofMaps_projection_of_agrees S L hs hL
    (FullExtensionMap.ofRootProduct (O.defaultStrongProductRoot B L))
    (fun j => O.defaultFullMap B (L j+1) (strongGap L j))
    (by rw [FullExtensionMap.rootProduct_ofRootProduct]; exact hr.symm)
    (fun j a z hz => (O.defaultFullMap_image B _ _ _).trans (hgap j a z hz))
  change (O.defaultScheme B L hL).projection = S at he
  rw [O.defaultScheme_projection] at he
  exact he.symm

end BoringMilliken.OrderedForest
