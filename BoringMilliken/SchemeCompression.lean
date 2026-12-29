import BoringMilliken.SchemeProjectionOrder
import BoringMilliken.AbsoluteFullMap

/-! # Compressing a full extension scheme by common basic maps

A strictly increasing subsequence starting at zero determines the retained
blocks. Each skipped free split is replaced by one full boring basic map.
The resulting scheme refines the original in the exact range order.
-/
namespace BoringMilliken.OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullScheme

variable (f : O.FullScheme B)

/-- A later original block viewed on its absolute source level. -/
noncomputable def boundaryAbsolute (j : Nat) :
    O.AbsoluteFullMap B (f.levels j+1) (f.levels (j+1)) :=
  (AbsoluteFullMap.ofBlock (f.block (j+1))).reindexSource (f.consecutive j).symm

theorem boundaryAbsolute_image (j : Nat) (x : Fin (O.width (f.levels j+1))) :
    (f.boundaryAbsolute j).image x =
      (f.block (j+1)).map.image (O.castLevel (f.consecutive j).symm x) := by
  exact (AbsoluteFullMap.reindexSource_image _ _ _).trans (AbsoluteFullMap.ofBlock_image _ _)

variable (q : ∀ j, O.BasicChoice B (f.levels j))

/-- Cross k omitted splits after the original block a. -/
noncomputable def runInterval (a : Nat) :
    (k : Nat) → O.AbsoluteFullMap B (f.block a).source (f.levels (a+k))
  | 0 => AbsoluteFullMap.ofBlock (f.block a)
  | k+1 => ((runInterval a k).compose (AbsoluteFullMap.ofBasic (q (a+k)))).compose
      (f.boundaryAbsolute (a+k))

@[simp] theorem runInterval_zero_image (a : Nat) (x : Fin (O.width (f.block a).source)) :
    (f.runInterval q a 0).image x = (f.block a).map.image x := rfl

theorem runInterval_succ_image (a k : Nat) (x : Fin (O.width (f.block a).source)) :
    (f.runInterval q a (k+1)).image x =
      (f.boundaryAbsolute (a+k)).image ((q (a+k)).image ((f.runInterval q a k).image x)) := by
  rw [runInterval, AbsoluteFullMap.compose_image, AbsoluteFullMap.compose_image,
    AbsoluteFullMap.ofBasic_image]

/-- Every new route respects all original blocks it crosses. -/
theorem runInterval_respects (a k j : Nat) (haj : a ≤ j) (hjb : j ≤ a+k) :
    (f.runInterval q a k).Respects (f.block j) := by
  induction k with
  | zero =>
    have he : j = a := by omega
    subst j
    intro x
    exact ⟨x,T.ancestor_refl _⟩
  | succ k ih =>
    by_cases h : j ≤ a+k
    · exact ((f.runInterval q a k).compose (AbsoluteFullMap.ofBasic (q (a+k)))).respects_compose
        (f.boundaryAbsolute (a+k)) _
        ((f.runInterval q a k).respects_compose _ _ (ih h))
    · have he : j = a+k+1 := by omega
      subst j
      intro x
      refine ⟨O.castLevel (f.consecutive (a+k)).symm
        ((q (a+k)).image ((f.runInterval q a k).image x)),?_⟩
      rw [f.runInterval_succ_image q a k x, f.boundaryAbsolute_image]
      exact T.ancestor_refl _

/-- An interval with specified first and last original blocks. -/
noncomputable def intervalMap (a b : Nat) (hab : a ≤ b) :
    O.AbsoluteFullMap B (f.block a).source (f.levels b) :=
  (f.runInterval q a (b-a)).reindexTarget (congrArg f.levels (by omega : a+(b-a)=b))

theorem intervalMap_respects (a b : Nat) (hab : a ≤ b) (j : Nat)
    (haj : a ≤ j) (hjb : j ≤ b) :
    (f.intervalMap q a b hab).Respects (f.block j) := by
  intro x
  obtain ⟨y,hy⟩ := f.runInterval_respects q a (b-a) j haj (by omega) x
  refine ⟨y,?_⟩
  unfold intervalMap
  rw [AbsoluteFullMap.reindexTarget_image]
  have transport {s t : Nat} (e : s = t) (z : Fin (O.width s)) :
      T.Ancestor (O.enum (f.block j).finish ((f.block j).map.image y)) (O.enum s z) →
      T.Ancestor (O.enum (f.block j).finish ((f.block j).map.image y))
        (O.enum t (O.castLevel e z)) := by
    subst t
    exact id
  exact transport _ _ hy

/-- The composite interval follows any route on which its chosen basic
maps agree, including all of the original full boundary maps. -/
theorem runInterval_follows (a k : Nat) (trace : ∀ j, Fin (O.width (f.levels j)))
    (x : Fin (O.width (f.block a).source))
    (hstart : (f.block a).map.image x = trace a)
    (hstep : ∀ j, a ≤ j → j < a+k →
      (f.boundaryAbsolute j).image ((q j).image (trace j)) = trace (j+1)) :
    (f.runInterval q a k).image x = trace (a+k) := by
  induction k with
  | zero => exact hstart
  | succ k ih =>
    rw [f.runInterval_succ_image q a k x,ih (fun j hj hk => hstep j hj (by omega))]
    exact hstep (a+k) (by omega) (by omega)

theorem intervalMap_hits (a b : Nat) (hab : a ≤ b)
    (trace : ∀ j, Fin (O.width (f.levels j)))
    (x : Fin (O.width (f.block a).source))
    (hstart : (f.block a).map.image x = trace a)
    (hstep : ∀ j, a ≤ j → j < b →
      (f.boundaryAbsolute j).image ((q j).image (trace j)) = trace (j+1)) :
    (f.intervalMap q a b hab).image x = trace b := by
  unfold intervalMap
  rw [AbsoluteFullMap.reindexTarget_image,
    f.runInterval_follows q a (b-a) trace x hstart (fun j hj hk => hstep j hj (by omega))]
  have transport (s t : Nat) (e : s = t) :
      O.castLevel (congrArg f.levels e) (trace s) = trace t := by
    subst t
    rfl
  exact transport _ _ (by omega)

variable (μ : Nat → Nat) (hμ : StrictMono μ) (h0 : μ 0 = 0)

/-- Compress the scheme on the specified increasing subsequence. -/
noncomputable def compress : O.FullScheme B where
  block
    | 0 => f.block 0
    | n+1 => (f.intervalMap q (μ n+1) (μ (n+1)) (hμ (Nat.lt_succ_self n))).toBlock
  source_zero := f.source_zero
  consecutive n := by
    cases n with
    | zero =>
      change (f.block (μ 0+1)).source = (f.block 0).finish+1
      rw [h0]
      exact f.consecutive 0
    | succ n =>
      change (f.block (μ (n+1)+1)).source =
        (f.intervalMap q (μ n+1) (μ (n+1)) _).toBlock.finish + 1
      rw [AbsoluteFullMap.toBlock_finish]
      exact f.consecutive (μ (n+1))

theorem compress_levels (n : Nat) :
    (f.compress q μ hμ h0).levels n = f.levels (μ n) := by
  cases n with
  | zero => rw [h0]; rfl
  | succ n => exact (f.intervalMap q (μ n+1) (μ (n+1)) _).toBlock_finish

/-- Compression is a genuine relative subscheme, not just a map on
projected carriers. -/
theorem compress_rangeSubscheme : (f.compress q μ hμ h0).RangeSubscheme f := by
  refine ⟨fun n => ⟨μ n,f.compress_levels q μ hμ h0 n⟩,?_⟩
  intro n j hs ht
  rw [f.compress_levels q μ hμ h0] at ht
  have hj : j ≤ μ n := f.levels_strict.le_iff_le.mp ht
  cases n with
  | zero =>
    rw [h0] at hj
    have he : j = 0 := by omega
    subst j
    exact ExtensionBlock.respects_refl _
  | succ n =>
    change (f.block (μ n+1)).source ≤ f.levels j at hs
    rw [f.consecutive] at hs
    change f.levels (μ n)+1 ≤ f.levels j at hs
    have hlt : μ n < j := f.levels_strict.lt_iff_lt.mp (by omega)
    exact AbsoluteFullMap.respects_toBlock _ _
      (f.intervalMap_respects q (μ n+1) (μ (n+1)) _ j (by omega) hj)

/-- A route through the original scheme is retained by compression
provided each replaced free split follows that route. -/
theorem compress_trace_mem (n : Nat) (trace : ∀ j, Fin (O.width (f.levels j)))
    (hRange : ∀ j ≤ μ n, ∃ x : Fin (O.width (f.block j).source),
      (f.block j).map.image x = trace j)
    (hAnc : ∀ j ≤ μ n, T.Ancestor (O.enum (f.levels j) (trace j))
      (O.enum (f.levels (μ n)) (trace (μ n))))
    (hstep : ∀ j < μ n, j ∉ Set.range μ →
      (f.boundaryAbsolute j).image ((q j).image (trace j)) = trace (j+1)) :
    let z := O.enum (f.levels (μ n)) (trace (μ n))
    z.2.1 ∈ ((f.compress q μ hμ h0).projection z.1).sourceLevel n := by
  let g := f.compress q μ hμ h0
  let z := O.enum (f.levels (μ n)) (trace (μ n))
  let z' : T.Level (g.levels n) :=
    ⟨z.1,⟨z.2.1,z.2.2.trans (f.compress_levels q μ hμ h0 n).symm⟩⟩
  apply g.projection_of_earlier_ranges n z'
  intro k hk
  have hμk := hμ.monotone hk
  have hanc := hAnc (μ k) hμk
  cases k with
  | zero =>
    rw [h0] at hμk hanc
    obtain ⟨x,hx⟩ := hRange 0 hμk
    refine ⟨x,?_⟩
    change T.Ancestor (O.enum (f.levels 0) ((f.block 0).map.image x)) z'
    rw [hx]
    exact hanc
  | succ k =>
    let a := μ k+1
    let b := μ (k+1)
    have hab : a ≤ b := hμ (Nat.lt_succ_self k)
    obtain ⟨x,hx⟩ := hRange a (hab.trans hμk)
    have hh := f.intervalMap_hits q a b hab trace x hx (by
      intro j hj hjb
      apply hstep j (hjb.trans_le hμk)
      rintro ⟨i,hi⟩
      have hki : k < i := hμ.lt_iff_lt.mp (by omega : μ k < μ i)
      have hik : i < k+1 := hμ.lt_iff_lt.mp (hi.trans_lt hjb)
      omega)
    let G := f.intervalMap q a b hab
    refine ⟨x,?_⟩
    change T.Ancestor (O.enum G.toBlock.finish (G.map.image x)) z'
    have hcompare {s t : Nat} (e : s = t) (v : Fin (O.width s)) :
        T.Ancestor (O.enum t (O.castLevel e v)) z' →
        T.Ancestor (O.enum s v) z' := by
      subst t
      exact id
    apply hcompare G.finish_eq (G.map.image x)
    change T.Ancestor (O.enum (f.levels b) (G.image x)) z'
    rw [hh]
    exact hanc

end FullScheme
end BoringMilliken.OrderedForest
