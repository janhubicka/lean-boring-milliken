import BoringMilliken.DenseStrongProduct
import BoringMilliken.SelectedForestPreimage

/-! # Monochromaticity of the dense-witness strong product -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  {κ : Type u} (colour : (n : Nat) → O.BoringProductTuple B n → κ)
  (m : Nat) (base : O.BoringProductTuple B m) (c : κ)
  (hdense : ∀ t, 0 < t → O.ProductEndpointHasHomogeneous B m base colour t c)

private theorem ancestor_cast_right {m s t : Nat} (he : s = t)
    (x : (O.toLevelEvolution B).RootTuple m) (y : (O.toLevelEvolution B).RootTuple s) :
    (∀ a, T.Ancestor (O.enum m (x a)) (O.enum s (y a))) ↔
      (∀ a, T.Ancestor (O.enum m (x a)) (O.enum t ((RootTuple.castLevel he y) a))) := by
  cases he
  rfl

private theorem tuple_heq_apply {s t : Nat} (he : s = t)
    (f : (O.toLevelEvolution B).RootTuple s) (g : (O.toLevelEvolution B).RootTuple t)
    (h : HEq f g) (a : Fin ((O.toLevelEvolution B).width 0)) : HEq (f a) (g a) := by
  cases he
  have h' : f = g := eq_of_heq h
  cases h'
  rfl

/-- Every boring root tuple of the generated strong product has the
homogeneous colour when read in the original forest. -/
theorem denseStrongProduct_selected_monochromatic (n : Nat)
    (x : (O.strongEvolution B (O.denseStrongProduct B colour m base c hdense)
      (O.denseProductLevels B colour m base c hdense)
      (O.denseStrongProduct_levels B colour m base c hdense)
      (O.denseProductLevels_strict B colour m base c hdense)).BoringRootTuple n) :
    let L := O.denseProductLevels B colour m base c hdense
    let S := O.denseStrongProduct B colour m base c hdense
    let hs := O.denseStrongProduct_levels B colour m base c hdense
    let hl := O.denseProductLevels_strict B colour m base c hdense
    let hS := O.denseStrongProduct_boring B colour m base c hdense
    O.strongSelectedRootColour B S L hs hl hS.ambient_root_boring hS.boundary_boring
      (O.productColourToRoots B colour) n x = c := by
  let G := O.toLevelEvolution B
  let D := O.parentEdges B
  let baseR := O.boringProductRootEquiv B m base
  let χ := O.productColourToRoots B colour
  let h := O.productDense_rootWitness B colour m base c hdense
  let L := O.denseProductLevels B colour m base c hdense
  let hl := O.denseProductLevels_strict B colour m base c hdense
  let root := O.denseProductRoot B colour m base c hdense
  let P := O.denseProductPaths B colour m base c hdense
  let S := O.denseStrongProduct B colour m base c hdense
  let hs := O.denseStrongProduct_levels B colour m base c hdense
  let hS := O.denseStrongProduct_boring B colour m base c hdense
  let E := O.strongEvolution B S L hs hl
  have hP (k : Nat) : (P k).Boring (fun _ => True) (strongGap L k) :=
    G.denseScheduledPath_boring D m baseR χ c h k
  cases n with
  | zero =>
      have hxid : x.1 = (fun a => a : E.RootTuple 0) := by
        obtain ⟨Q, hQ, _⟩ := x.2
        funext a
        exact (hQ a).symm.trans (Q.start a)
      have hroot : O.strongBoringRootTupleToAmbient B S L hs hl
          hS.ambient_root_boring hS.boundary_boring 0 x =
          O.boringProductRootEquiv B (L 0) root := by
        apply Subtype.ext
        have he := congrArg (O.strongRootTupleToAmbient B S L hs hl 0) hxid
        exact he.trans (O.selectedForestPaths_ambient_root B L hl root P)
      change χ (L 0) (O.strongBoringRootTupleToAmbient B S L hs hl
        hS.ambient_root_boring hS.boundary_boring 0 x) = c
      rw [hroot]
      exact (O.productColourToRoots_apply B colour (L 0) root).trans
        (O.denseStrongProduct_root_colour B colour m base c hdense)
  | succ n =>
      obtain ⟨y, himage, hyroot⟩ := O.selectedForestPaths_boring_preimage B L hl root P hP n x
      let k := G.denseOffset D m baseR χ c h (n + 1)
      let hsource : L n + 1 = m + (k + 1) := (G.denseSelectedLevel_next_source D m baseR χ c h n).symm
      have hbase (a : Fin (G.width 0)) :
          T.Ancestor (O.enum m (baseR.1 a)) (O.enum (L n + 1) (y.1 a)) :=
        T.ancestor_trans (O.denseStrongProduct_root_ancestor B colour m base c hdense a) (hyroot a)
      have hbase' : ∀ a, T.Ancestor (O.enum m (baseR.1 a))
          (O.enum (m + (k + 1)) ((RootTuple.castBoringLevel hsource y).1 a)) :=
        (O.ancestor_cast_right B hsource baseR.1 y.1).1 hbase
      have hy : RootTuple.Extends G D baseR.1 (RootTuple.castBoringLevel hsource y).1 := by
        intro a
        exact O.shifted_root_eq_of_ancestor B m (k + 1) (baseR.1 a)
          ((RootTuple.castBoringLevel hsource y).1 a) (hbase' a)
      have hc := G.denseScheduledPath_homogeneous D m baseR χ c h n y hy
      let hh := strongGap_eq L hl n
      let hbor := G.denseScheduledPath_boring D m baseR χ c h n
      let z := O.strongBoringRootTupleToAmbient B S L hs hl
        hS.ambient_root_boring hS.boundary_boring (n + 1) x
      have heq : RootTuple.castBoringLevel hh (RootTuple.image G y (P n) hbor) = z := by
        apply Subtype.ext
        funext a
        apply eq_of_heq
        have hcast := RootTuple.castLevel_apply_heq hh (RootTuple.image G y (P n) hbor).1 a
        exact hcast.trans (O.tuple_heq_apply B hh _ _ himage a)
      change χ (L (n + 1)) z = c
      change χ (L (n + 1)) (RootTuple.castBoringLevel hh (RootTuple.image G y (P n) hbor)) = c at hc
      rw [heq] at hc
      exact hc

end OrderedForest
end BoringMilliken
