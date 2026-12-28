import BoringMilliken.ConeForestGeometry
import BoringMilliken.ForestEndpoints

/-! # The forest of all cones above one ambient level

Reindex the original trees by the actual nodes on a fixed level and take
the corresponding full cone in each coordinate. Every later ambient node
belongs to exactly one such cone.
-/
namespace BoringMilliken
namespace Forest

variable {d : Nat} (T : Forest d)

private def fiberFromWitness {t : Nat} {i j : Fin d} (h : i = j)
    (x : T i) (y : T j) (hy : (T j).level y = t) (hxy : (h ▸ x) ≤ y) :
    {z : T i // (T i).level z = t ∧ x ≤ z} := by
  cases h
  exact ⟨y, hy, hxy⟩

private theorem fiberFromWitness_value {t : Nat} {i j : Fin d} (h : i = j)
    (x : T i) (y : T j) (hy : (T j).level y = t) (hxy : (h ▸ x) ≤ y) :
    (⟨i, ⟨(T.fiberFromWitness h x y hy hxy).1,
      (T.fiberFromWitness h x y hy hxy).2.1⟩⟩ : T.Level t) = ⟨j, ⟨y, hy⟩⟩ := by
  cases h
  rfl

/-- Regard a descendant as a node in the ancestor's original coordinate. -/
noncomputable def ancestorFiber {s t : Nat} (x : T.Level s) (y : T.Level t) (h : T.Ancestor x y) :
    {z : T x.1 // (T x.1).level z = t ∧ x.2.1 ≤ z} :=
  T.fiberFromWitness (Classical.choose h) x.2.1 y.2.1 y.2.2 (Classical.choose_spec h)

/-- Forgetting the dependent-coordinate cast recovers the original node. -/
theorem ancestorFiber_value {s t : Nat} (x : T.Level s) (y : T.Level t) (h : T.Ancestor x y) :
    (⟨x.1, ⟨(T.ancestorFiber x y h).1, (T.ancestorFiber x y h).2.1⟩⟩ : T.Level t) = y := by
  exact T.fiberFromWitness_value (Classical.choose h) x.2.1 y.2.1 y.2.2 (Classical.choose_spec h)

end Forest
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- One copy of the original coordinate tree for each node at level `n`. -/
def levelIndexedForest (n : Nat) : Forest (O.width n) :=
  fun i => T (O.enum n i).1

/-- The node indexing each copy is its cone root. -/
def levelIndexedBase (n : Nat) : (O.levelIndexedForest n).ProductLevel n :=
  fun i => (O.enum n i).2

/-- Forget which copy of the original tree was used to index a node. -/
def levelIndexedEmbed (n m : Nat) (x : (O.levelIndexedForest n).Level m) : T.Level m :=
  ⟨(O.enum n x.1).1, x.2⟩

/-- Once the two nodes use the same copy, forgetting the copy preserves
and reflects the original ancestry relation. -/
theorem levelIndexedEmbed_ancestor_iff (n : Nat) {k l : Nat}
    (x : (O.levelIndexedForest n).Level k) (y : (O.levelIndexedForest n).Level l)
    (hcomponent : x.1 = y.1) :
    T.Ancestor (O.levelIndexedEmbed n k x) (O.levelIndexedEmbed n l y) ↔
      (O.levelIndexedForest n).Ancestor x y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  cases hcomponent
  constructor
  · rintro ⟨h, hxy⟩
    cases h
    exact ⟨rfl, hxy⟩
  · rintro ⟨h, hxy⟩
    cases h
    exact ⟨rfl, hxy⟩

/-- The actual forest of all full cones at a given ambient level. -/
noncomputable def allLevelCones (n : Nat) : Forest (O.width n) :=
  (O.levelIndexedForest n).coneForest n (O.levelIndexedBase n)

/-- Forget the unique level-`n` cone root and retain the original node. -/
noncomputable def allLevelConeValue (n k : Nat) (x : (O.allLevelCones n).Level k) :
    T.Level (n + k) := by
  let z := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k x
  exact ⟨(O.enum n z.1.1).1, z.1.2⟩

/-- The indexing root is an actual ancestor of the represented node. -/
theorem allLevelConeValue_ancestor (n k : Nat) (x : (O.allLevelCones n).Level k) :
    T.Ancestor (O.enum n x.1) (O.allLevelConeValue n k x) := by
  let z := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k x
  change T.Ancestor (O.enum n z.1.1) ⟨(O.enum n z.1.1).1, z.1.2⟩
  exact ⟨rfl, z.2⟩

/-- Two cone nodes with the same original value have the same cone root. -/
theorem allLevelConeValue_component_injective (n k : Nat)
    (x y : (O.allLevelCones n).Level k) (h : O.allLevelConeValue n k x = O.allLevelConeValue n k y) :
    x.1 = y.1 := by
  apply (O.enum n).injective
  apply T.ancestor_unique _ _ (O.allLevelConeValue n k x)
  · exact O.allLevelConeValue_ancestor n k x
  · rw [h]
    exact O.allLevelConeValue_ancestor n k y

/-- The original ambient node determines the cone node. -/
theorem allLevelConeValue_injective (n k : Nat) : Function.Injective (O.allLevelConeValue n k) := by
  intro x y h
  have hxy := O.allLevelConeValue_component_injective n k x y h
  let e := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k
  apply e.injective
  apply Subtype.ext
  have hc : (e x).1.1 = (e y).1.1 := hxy
  cases hx : (e x).1 with
  | mk i a =>
    cases hy : (e y).1 with
    | mk j b =>
      simp only [hx, hy] at hc
      cases hc
      change (⟨(O.enum n (e x).1.1).1, (e x).1.2⟩ : T.Level (n + k)) =
        ⟨(O.enum n (e y).1.1).1, (e y).1.2⟩ at h
      rw [hx, hy] at h
      have hab : a = b := by cases h; rfl
      cases hab
      rfl

/-- Put an ambient node into the cone above its unique ancestor at level `n`. -/
noncomputable def allLevelConePreimage (B : O.BoringSystem) (n k : Nat) (y : T.Level (n + k)) :
    (O.allLevelCones n).Level k := by
  let z := (O.enum (n + k)).symm y
  let i := (O.shiftedEdges B n).root k z
  have ha : T.Ancestor (O.enum n i) y := by
    have h := O.shifted_root_ancestor B n k z
    change T.Ancestor (O.enum n i) (O.enum (n + k) ((O.enum (n + k)).symm y)) at h
    rw [(O.enum (n + k)).apply_symm_apply] at h
    exact h
  let w := T.ancestorFiber (O.enum n i) y ha
  let x : (O.levelIndexedForest n).ConeLevel n (O.levelIndexedBase n) k :=
    ⟨⟨i, ⟨w.1, w.2.1⟩⟩, w.2.2⟩
  exact ((O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k).symm x

/-- The cone preimage has exactly the original ambient value. -/
theorem allLevelConePreimage_value (B : O.BoringSystem) (n k : Nat) (y : T.Level (n + k)) :
    O.allLevelConeValue n k (O.allLevelConePreimage B n k y) = y := by
  let z := (O.enum (n + k)).symm y
  let i := (O.shiftedEdges B n).root k z
  let ha : T.Ancestor (O.enum n i) y := by
    have h := O.shifted_root_ancestor B n k z
    change T.Ancestor (O.enum n i) (O.enum (n + k) ((O.enum (n + k)).symm y)) at h
    rw [(O.enum (n + k)).apply_symm_apply] at h
    exact h
  let w := T.ancestorFiber (O.enum n i) y ha
  let x : (O.levelIndexedForest n).ConeLevel n (O.levelIndexedBase n) k :=
    ⟨⟨i, ⟨w.1, w.2.1⟩⟩, w.2.2⟩
  let e := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k
  change (⟨(O.enum n (e (e.symm x)).1.1).1, (e (e.symm x)).1.2⟩ : T.Level (n + k)) = y
  rw [e.apply_symm_apply]
  exact T.ancestorFiber_value (O.enum n i) y ha

/-- The forest of all level-`n` cones enumerates the whole original level
`n+k`, without duplicating any nodes. -/
noncomputable def allLevelConeEquiv (B : O.BoringSystem) (n k : Nat) :
    (O.allLevelCones n).Level k ≃ T.Level (n + k) :=
  Equiv.ofBijective (O.allLevelConeValue n k)
    ⟨O.allLevelConeValue_injective n k,
      fun y => ⟨O.allLevelConePreimage B n k y, O.allLevelConePreimage_value B n k y⟩⟩

/-- The cone forest's ancestry is exactly the original forest ancestry. -/
theorem allLevelConeValue_ancestor_iff (n : Nat) {k l : Nat}
    (x : (O.allLevelCones n).Level k) (y : (O.allLevelCones n).Level l) :
    (O.allLevelCones n).Ancestor x y ↔
      T.Ancestor (O.allLevelConeValue n k x) (O.allLevelConeValue n l y) := by
  let eK := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) k
  let eL := (O.levelIndexedForest n).coneLevelEquiv n (O.levelIndexedBase n) l
  have he : (O.allLevelCones n).Ancestor x y ↔
      (O.levelIndexedForest n).Ancestor (eK x).1 (eL y).1 :=
    (O.levelIndexedForest n).coneLevelEquiv_ancestor_iff n (O.levelIndexedBase n) x y
  constructor
  · intro h
    have hc : x.1 = y.1 := h.1
    apply (O.levelIndexedEmbed_ancestor_iff n (eK x).1 (eL y).1 hc).2
    exact he.1 h
  · intro h
    have hrx := T.ancestor_trans (O.allLevelConeValue_ancestor n k x) h
    have hry := O.allLevelConeValue_ancestor n l y
    have hc : x.1 = y.1 := (O.enum n).injective (T.ancestor_unique _ _ _ hrx hry)
    apply he.2
    exact (O.levelIndexedEmbed_ancestor_iff n (eK x).1 (eL y).1 hc).1 h

end OrderedForest
end BoringMilliken
