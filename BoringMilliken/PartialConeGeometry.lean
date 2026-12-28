import BoringMilliken.ForestWithout
import BoringMilliken.ForestConeSelection

/-! # Cones in the forest with one component omitted

The common free roots can be chosen in the `d` trees other than a
distinguished component of a `(d+1)`-forest. Their descendants are exactly
the corresponding actual cone forest, retaining ambient coordinate labels.
-/
namespace BoringMilliken
namespace Forest

variable {d : Nat} (T : Forest (d + 1)) (c : Fin (d + 1))

/-- Omitting a component preserves and reflects ambient ancestry. -/
theorem withoutEmbed_ancestor_iff {k l : Nat}
    (x : (T.without c).Level k) (y : (T.without c).Level l) :
    T.Ancestor (T.withoutEmbed c x) (T.withoutEmbed c y) ↔
      (T.without c).Ancestor x y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · rintro ⟨h, hle⟩
    have hij : i = j := (Fin.succAboveEmb c).injective h
    cases hij
    exact ⟨rfl, hle⟩
  · rintro ⟨h, hle⟩
    cases h
    exact ⟨rfl, hle⟩

end Forest
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)

/-- The ambient indices of one prescribed root in each non-omitted tree. -/
def partialConeRootIndices : Finset (Fin (O.width n)) :=
  Finset.univ.image (fun i : Fin d =>
    (O.enum n).symm (T.withoutEmbed c ⟨i, base i⟩))

@[simp] theorem partialConeRootIndices_mem (i : Fin d) :
    (O.enum n).symm (T.withoutEmbed c ⟨i, base i⟩) ∈
      O.partialConeRootIndices c n base := by
  simp [partialConeRootIndices]

/-- These root-set nodes are exactly the ambient images of the free cone
nodes. -/
theorem partialConeNodes_iff (k : Nat) (z : Fin (O.width (n + k))) :
    z ∈ (O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k ↔
    ∃ x : (T.without c).ConeLevel n base k,
      T.withoutEmbed c x.1 = O.enum (n + k) z := by
  constructor
  · intro hz
    obtain ⟨r, hr, hanc⟩ :=
      (O.rootSetNodes_iff_ambient_cones B n k (O.partialConeRootIndices c n base) z).1 hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    subst r
    rw [(O.enum n).apply_symm_apply] at hanc
    let y := O.enum (n + k) z
    have hne : y.1 ≠ c := by
      intro he
      exact Fin.succAbove_ne c i (hanc.1.trans he)
    let x := (T.omitLevelEquiv c (n + k)).symm ⟨y, hne⟩
    have hemb : T.withoutEmbed c x = y := by
      exact congrArg Subtype.val ((T.omitLevelEquiv c (n + k)).apply_symm_apply ⟨y, hne⟩)
    have ha : (T.without c).Ancestor ⟨i, base i⟩ x := by
      apply (T.withoutEmbed_ancestor_iff c _ _).1
      rw [hemb]
      exact hanc
    have hx : (base x.1).1 ≤ x.2.1 := by
      rcases ha with ⟨he, hle⟩
      cases he
      exact hle
    exact ⟨⟨x, hx⟩, hemb⟩
  · rintro ⟨⟨x, hx⟩, hemb⟩
    apply (O.rootSetNodes_iff_ambient_cones B n k (O.partialConeRootIndices c n base) z).2
    refine ⟨(O.enum n).symm (T.withoutEmbed c ⟨x.1, base x.1⟩),
      O.partialConeRootIndices_mem c n base x.1, ?_⟩
    rw [(O.enum n).apply_symm_apply, ← hemb]
    apply (T.withoutEmbed_ancestor_iff c _ _).2
    exact ⟨rfl, hx⟩

/-- The descendant node represented by one selected ordered index. -/
noncomputable def partialConeNode (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card)) :
    (T.without c).ConeLevel n base k := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let e := D.rootSetIndex roots k
  apply Classical.choose (p := fun x : (T.without c).ConeLevel n base k =>
    T.withoutEmbed c x.1 = O.enum (n + k) (e.index i))
  apply (O.partialConeNodes_iff B c n base k _).1
  exact (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) _).1 ⟨i, rfl⟩

@[simp] theorem partialConeNode_ambient (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card)) :
    T.withoutEmbed c ((O.partialConeNode B c n base k i).1) =
      O.enum (n + k) (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index i) := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let e := D.rootSetIndex roots k
  have h : ∃ x : (T.without c).ConeLevel n base k,
      T.withoutEmbed c x.1 = O.enum (n + k) (e.index i) := by
    apply (O.partialConeNodes_iff B c n base k _).1
    exact (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) _).1 ⟨i, rfl⟩
  exact Classical.choose_spec h

/-- The selected free indices enumerate the actual descendant nodes in the
non-omitted forest. -/
noncomputable def partialConeLevelEquiv (k : Nat) :
    Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card) ≃
      (T.without c).ConeLevel n base k := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let e := D.rootSetIndex roots k
  let f := O.partialConeNode B c n base k
  have hf (i) : T.withoutEmbed c (f i).1 = O.enum (n + k) (e.index i) := by
    exact O.partialConeNode_ambient B c n base k i
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply e.injective
    apply (O.enum (n + k)).injective
    rw [← hf i, ← hf j, hij]
  · intro x
    let z := (O.enum (n + k)).symm (T.withoutEmbed c x.1)
    have hz : z ∈ D.rootSetNodes roots k := by
      apply (O.partialConeNodes_iff B c n base k z).2
      exact ⟨x, ((O.enum (n + k)).apply_symm_apply _).symm⟩
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) z).2 hz
    refine ⟨i, ?_⟩
    apply Subtype.ext
    apply T.withoutEmbed_injective c
    have hi' : e.index i = z := hi
    rw [hf i, hi']
    exact (O.enum (n + k)).apply_symm_apply _

@[simp] theorem partialConeLevelEquiv_ambient (k : Nat)
    (i : Fin (((O.shiftedEdges B n).rootSetNodes (O.partialConeRootIndices c n base) k).card)) :
    T.withoutEmbed c ((O.partialConeLevelEquiv B c n base k i).1) =
      O.enum (n + k) (((O.shiftedEdges B n).rootSetIndex (O.partialConeRootIndices c n base) k).index i) := by
  exact O.partialConeNode_ambient B c n base k i

end OrderedForest
end BoringMilliken
