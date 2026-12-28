import BoringMilliken.DenseStrongMonochrome
import BoringMilliken.SelectedTupleCoverage
import BoringMilliken.CompressedOriginalHomogeneous
import BoringMilliken.DefaultStrongTransfer

/-! # Dense homogeneous witnesses give a monochromatic strong product -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Every actual boring product in the generated strong product has the
common colour. -/
theorem denseStrongProduct_monochromatic {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (m : Nat) (base : O.BoringProductTuple B m) (c : κ)
    (hdense : ∀ t, 0 < t → O.ProductEndpointHasHomogeneous B m base colour t c)
    (n : Nat) (v : O.BoringProductTuple B (O.denseProductLevels B colour m base c hdense n))
    (hv : ∀ i, (v.1 i).1 ∈ (O.denseStrongProduct B colour m base c hdense i).carrier) :
    colour (O.denseProductLevels B colour m base c hdense n) v = c := by
  let L := O.denseProductLevels B colour m base c hdense
  let S := O.denseStrongProduct B colour m base c hdense
  let hs := O.denseStrongProduct_levels B colour m base c hdense
  let hl := O.denseProductLevels_strict B colour m base c hdense
  let hS := O.denseStrongProduct_boring B colour m base c hdense
  let y := O.boringProductRootEquiv B (L n) v
  have hy := O.selectedProduct_indices B S L n v hv
  obtain ⟨x, hx⟩ := O.selectedBoringTuple_surjective B S L hs hl
    hS.ambient_root_boring hS.boundary_boring n y hy
  have hc := O.denseStrongProduct_selected_monochromatic B colour m base c hdense n x
  change O.productColourToRoots B colour (L n)
    (O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring n x) = c at hc
  calc
    colour (L n) v = O.productColourToRoots B colour (L n) y :=
      (O.productColourToRoots_apply B colour (L n) v).symm
    _ = O.productColourToRoots B colour (L n)
        (O.strongBoringRootTupleToAmbient B S L hs hl hS.ambient_root_boring hS.boundary_boring n x) :=
      congrArg (O.productColourToRoots B colour (L n)) hx.symm
    _ = c := hc

/-- The strong-product conclusion for actual boring products and original
product colours. -/
def ProductStrongConclusion {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ) : Prop :=
  ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (hs : ∀ i, (S i).levels = levels),
    O.BoringStrongProduct B S levels hs hlevels ∧
      ∃ c, ∀ n (v : O.BoringProductTuple B (levels n)),
        (∀ i, (v.1 i).1 ∈ (S i).carrier) → colour (levels n) v = c

/-- For each ordered forest and colouring, dense homogeneous witnesses
produce a monochromatic boring strong product. -/
theorem productDense_implies_strong {κ : Type u}
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hdense : O.ProductDenseConclusion B colour) : O.ProductStrongConclusion B colour := by
  obtain ⟨m, base, c, hdense⟩ := hdense
  exact ⟨O.denseProductLevels B colour m base c hdense,
    O.denseProductLevels_strict B colour m base c hdense,
    O.denseStrongProduct B colour m base c hdense,
    O.denseStrongProduct_levels B colour m base c hdense,
    O.denseStrongProduct_boring B colour m base c hdense,
    c, O.denseStrongProduct_monochromatic B colour m base c hdense⟩

end OrderedForest

/-- The strong-product statement in a fixed dimension. -/
def ProductStrongStatement (d : Nat) (κ : Type u) : Prop :=
  ∀ (T : Forest d) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ),
    O.ProductStrongConclusion B colour

/-- The universal dense statement implies the universal strong-product
statement, without any extra assumptions on the colour type. -/
theorem productDenseStatement_implies_strong {d : Nat} {κ : Type u}
    (hdense : ProductDenseStatement d κ) : ProductStrongStatement d κ := by
  intro T O B colour
  exact O.productDense_implies_strong B colour (hdense T O B colour)

/-- The previously proved SD-to-DS implication and this construction give
the strong-product statement from the somewhere-dense statement. -/
theorem productSomewhereDense_implies_strong {d : Nat} {κ : Type u} [Fintype κ]
    (hsd : ProductSomewhereDenseStatement d κ) : ProductStrongStatement d κ :=
  productDenseStatement_implies_strong (productSomewhereDense_implies_dense hsd)

/-- The one-dimensional boring strong-product theorem. -/
theorem productStrong_one {κ : Type u} [Fintype κ] : ProductStrongStatement 1 κ :=
  productDenseStatement_implies_strong productDense_one

end BoringMilliken
