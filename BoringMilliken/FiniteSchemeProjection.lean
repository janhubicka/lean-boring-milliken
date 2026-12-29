import BoringMilliken.SchemeProjectionOrder
import BoringMilliken.SchemeDepth

/-! # Finite projection and its prefix compatibility -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

/-- Projection on the first n levels depends only on the first n blocks. -/
theorem projection_initialPart_subset_of_prefix_eq {g f : O.FullScheme B} {n : Nat}
    (h : g.approx n = f.approx n) (i : Fin d) :
    (g.projection i).initialPart n ⊆ (f.projection i).initialPart n := by
  rintro x ⟨hx,k,hk,hxl⟩
  have he (j : Nat) (hj : j < n) : g.block j = f.block j :=
    g.block_eq_of_prefix_eq h hj
  have hL : g.levels k = f.levels k := congrArg ExtensionBlock.finish (he k hk)
  let z : T.Level (f.levels k) := ⟨i,⟨x,hxl.trans hL⟩⟩
  have hz := f.projection_of_earlier_ranges k z (by
    intro j hj
    obtain ⟨a,ha⟩ := g.projection_ancestor_in_range j k hj i x ⟨hx,hxl⟩
    change T.Ancestor (O.enum (g.levels j) ((g.block j).map.image a)) _ at ha
    change T.Ancestor (O.enum (g.block j).finish ((g.block j).map.image a))
      (⟨i,⟨x,hxl⟩⟩ : T.Level (g.levels k)) at ha
    have H : ∃ a : Fin (O.width (g.block j).source),
        T.Ancestor (O.enum (g.block j).finish ((g.block j).map.image a)) z :=
      ⟨a,ha.1,ha.2⟩
    rw [he j (lt_of_le_of_lt hj hk)] at H
    exact H)
  exact ⟨hz.1,k,hk,hz.2⟩

theorem projection_initialPart_eq_of_prefix_eq {g f : O.FullScheme B} {n : Nat}
    (h : g.approx n = f.approx n) (i : Fin d) :
    (g.projection i).initialPart n = (f.projection i).initialPart n :=
  Set.Subset.antisymm (projection_initialPart_subset_of_prefix_eq h i)
    (projection_initialPart_subset_of_prefix_eq h.symm i)

end FullScheme

namespace FiniteScheme

variable {n m : Nat}

/-- Finite projection is the first n levels of the projection of any
infinite extension; independence of the extension is proved below. -/
noncomputable def projectionCarrier (a : O.FiniteScheme B n) (i : Fin d) : Set (T i) :=
  (a.extend.projection i).initialPart n

theorem projectionCarrier_eq_of_extension (a : O.FiniteScheme B n)
    (f : O.FullScheme B) (hf : f.approx n = a) (i : Fin d) :
    a.projectionCarrier i = (f.projection i).initialPart n :=
  FullScheme.projection_initialPart_eq_of_prefix_eq ((FullScheme.prefix_extend a).trans hf.symm) i

theorem projectionCarrier_approx (f : O.FullScheme B) (n : Nat) (i : Fin d) :
    (f.approx n).projectionCarrier i = (f.projection i).initialPart n :=
  projectionCarrier_eq_of_extension _ f rfl i

/-- A finite subscheme of a prefix lifts into the actual infinite
ambient scheme, by extending at its exact depth. -/
theorem exists_relativeExtension {a : O.FiniteScheme B n} {f : O.FullScheme B}
    (h : a.RangeSubscheme (f.approx m)) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ g.approx n = a := by
  obtain ⟨k,hk⟩ := ((O.schemeFinitization B).exists_hasDepth_iff a f).2 ⟨m,h⟩
  exact FullScheme.extend_at_depth hk

/-- Monotonicity of finite projection inside an infinite ambient scheme. -/
theorem projectionCarrier_subset {a : O.FiniteScheme B n} {f : O.FullScheme B}
    (h : a.RangeSubscheme (f.approx m)) (i : Fin d) :
    a.projectionCarrier i ⊆ (f.projection i).carrier := by
  obtain ⟨g,hg,hga⟩ := exists_relativeExtension h
  rw [a.projectionCarrier_eq_of_extension g hga]
  exact ((g.projection i).initialPart_subset n).trans (FullScheme.projection_mono hg i)

/-- The finite projection is also monotone between two finite schemes. -/
theorem projectionCarrier_mono {a : O.FiniteScheme B n} {b : O.FiniteScheme B m}
    (h : a.RangeSubscheme b) (i : Fin d) :
    a.projectionCarrier i ⊆ b.projectionCarrier i := by
  have h' : a.RangeSubscheme (b.extend.approx m) := by
    rwa [FullScheme.prefix_extend]
  intro x hx
  have hmem := projectionCarrier_subset h' i hx
  obtain ⟨k,hk,hxl⟩ := hx.2
  obtain ⟨j,hj⟩ := h.levels ⟨k,hk⟩
  refine ⟨hmem,j,j.isLt,?_⟩
  change (T i).level x = a.extend.levels k at hxl
  change (T i).level x = b.extend.levels j
  rw [a.extend_levels ⟨k,hk⟩] at hxl
  rw [b.extend_levels j]
  exact hxl.trans hj

end FiniteScheme
end OrderedForest
end BoringMilliken
