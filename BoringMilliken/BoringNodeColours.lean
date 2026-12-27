import BoringMilliken.ForestTuples
import BoringMilliken.StableColours

/-! # Finite-color stabilization on actual boring nodes

The root-to-endpoint predicate comes from the actual one-coordinate
Milliken ambient tree. The stable node exists above any boring node;
the root is boring, so the set of boring nodes is nonempty.
-/

namespace BoringMilliken
open LevelEvolution

/-- A singleton-coordinate forest over the given ambient tree. -/
def singletonForest (U : Milliken.AmbientTree) : Forest 1 := fun _ => U

/-- The one-coordinate level product represented by an actual ambient node. -/
def singletonProduct (U : Milliken.AmbientTree) (x : U) :
    (singletonForest U).ProductLevel (0 + U.level x) :=
  fun _ => ⟨x, by simp [singletonForest]⟩

namespace OrderedForest
variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- An actual node is boring when its unique one-coordinate product tuple
has a boring root-to-node map. -/
def NodeBoring (x : U) : Prop :=
  RootTuple.Boring ((O.toLevelEvolution B).tail 0) (h := U.level x)
    (O.productToRoot B (h := U.level x) (singletonProduct U x))

/-- The node predicate is precisely boringness of its actual endpoint map. -/
theorem nodeBoring_iff_endpoint (x : U) :
    O.NodeBoring B x ↔
      (O.rootTupleEndpoint B (O.productToRoot B (h := U.level x) (singletonProduct U x))
        (O.productToRoot_follows B (h := U.level x) (singletonProduct U x))).Boring B :=
  O.product_boring_iff_endpoint B (h := U.level x) (singletonProduct U x)

/-- The root is boring: its root-to-root map has no basic steps. -/
theorem nodeBoring_root : O.NodeBoring B (⊥ : U) := by
  apply (O.nodeBoring_iff_endpoint B (⊥ : U)).2
  intro k hk
  have hz : U.level (⊥ : U) = 0 := U.level_root
  omega

/-- The manuscript's boring nodes, ordered by actual ambient ancestry. -/
abbrev BoringNode := {x : U // O.NodeBoring B x}

/-- Above any boring node, one finds a boring node such that each color
reachable above it remains reachable above every later boring node. -/
theorem exists_stable_boringNode {κ : Type*} [Fintype κ]
    (colour : O.BoringNode B → κ) (x₀ : O.BoringNode B) :
    ∃ x : O.BoringNode B, x₀ ≤ x ∧ ∀ y : O.BoringNode B, x ≤ y →
      ∀ c, (∃ z : O.BoringNode B, x ≤ z ∧ colour z = c) ↔
        (∃ z : O.BoringNode B, y ≤ z ∧ colour z = c) := by
  obtain ⟨x, hx, hstable⟩ := StableColours.exists_stable_upperColours colour x₀
  refine ⟨x, hx, ?_⟩
  intro y hy c
  rw [← StableColours.mem_upperColours colour x c, ← StableColours.mem_upperColours colour y c,
    hstable y hy]

/-- A stable boring node exists unconditionally, starting at the boring root. -/
theorem exists_stable_boringNode_any {κ : Type*} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ x : O.BoringNode B, ∀ y : O.BoringNode B, x ≤ y →
      ∀ c, (∃ z : O.BoringNode B, x ≤ z ∧ colour z = c) ↔
        (∃ z : O.BoringNode B, y ≤ z ∧ colour z = c) := by
  let r : O.BoringNode B := ⟨⊥, O.nodeBoring_root B⟩
  obtain ⟨x, _, hx⟩ := O.exists_stable_boringNode B colour r
  exact ⟨x, hx⟩

end OrderedForest
end BoringMilliken
