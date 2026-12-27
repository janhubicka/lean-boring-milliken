import BoringMilliken.ForestEndpoints
import BoringMilliken.LongGapSafety

/-! # Thinning a forest to retained levels

Retain every ambient node at a chosen sequence of levels. The children in
the new level system are exactly all ambient descendants on the next retained
level. Boringness of a compressed basic map is equivalent to boringness of
the actual endpoint map through the skipped ambient levels. The inherited
ordered safety uses prefix-dependent completions, not a universal zero.

This constructs the ordered-level system used in the SD-to-DS thinning
argument. Packaging the levels as actual rooted cone trees and transporting
the colorings and homogeneous-map witnesses remain separate obligations.
-/

namespace BoringMilliken

/-- Accumulate a prescribed sequence of jumps between ambient levels. -/
def retainedLevel (s : Nat) (jump : Nat → Nat) : Nat → Nat
  | 0 => s
  | n + 1 => retainedLevel s jump n + jump n

theorem retainedLevel_strict (s : Nat) (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    StrictMono (retainedLevel s jump) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [retainedLevel]
  have h := hj n
  omega

/-- Every strictly increasing sequence is obtained from its initial value
and successive gap lengths. -/
theorem retainedLevel_reconstruct (levels : Nat → Nat) (hl : StrictMono levels) :
    retainedLevel (levels 0) (fun n => levels (n + 1) - levels n) = levels := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [retainedLevel, ih]
      exact Nat.add_sub_of_le (Nat.le_of_lt (hl (Nat.lt_succ_self n)))

namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The retained levels with all descendants and their induced ordered
safety system. Positive jumps give a strictly increasing level sequence. -/
noncomputable def thinEvolution (s : Nat) (jump : Nat → Nat) : LevelEvolution where
  width := fun k => O.width (retainedLevel s jump k)
  child := fun k x => (O.shiftedEdges B (retainedLevel s jump k)).GapChild (jump k) x
  target := fun _ _ z => z.1
  target_order := by
    intro k x y h a b
    exact (O.shiftedEdges B (retainedLevel s jump k)).gapChild_order h a b
  safety := fun k => (O.shiftedEdges B (retainedLevel s jump k)).gapOrderedSafety (jump k)
    (O.shifted_edges_injective B (retainedLevel s jump k))

/-- Every compressed child is an actual ambient descendant. -/
theorem thin_child_descends (s : Nat) (jump : Nat → Nat) (k : Nat)
    (x : Fin ((O.thinEvolution B s jump).width k))
    (v : (O.thinEvolution B s jump).child k x) :
    T.Ancestor (O.enum (retainedLevel s jump k) x)
      (O.enum (retainedLevel s jump (k + 1)) v.1) := by
  have ha := O.shifted_root_ancestor B (retainedLevel s jump k) (jump k) v.1
  rw [v.2] at ha
  exact ha

/-- Every ambient descendant at the next retained level is a compressed
child; no branches are discarded. -/
def thin_child_of_ancestor (s : Nat) (jump : Nat → Nat) (k : Nat)
    (x : Fin ((O.thinEvolution B s jump).width k))
    (z : Fin ((O.thinEvolution B s jump).width (k + 1)))
    (hz : T.Ancestor (O.enum (retainedLevel s jump k) x)
      (O.enum (retainedLevel s jump (k + 1)) z)) :
    (O.thinEvolution B s jump).child k x :=
  ⟨z, O.shifted_root_eq_of_ancestor B (retainedLevel s jump k) (jump k) x z hz⟩

/-- Interpret a compressed basic map as an actual ambient endpoint map. -/
def thinEndpointMap (s : Nat) (jump : Nat → Nat) (k : Nat)
    (f : Prescription ((O.thinEvolution B s jump).child k)) :
    O.EndpointMap (retainedLevel s jump k) (jump k) where
  endpoint x := (f x).map Subtype.val
  descends := by
    intro x z hz
    cases he : f x with
    | none =>
        rw [he] at hz
        change (none : Option (Fin (O.width (retainedLevel s jump k + jump k)))) = some z at hz
        cases hz
    | some v =>
        rw [he] at hz
        change some (show Fin (O.width (retainedLevel s jump k + jump k)) from v.1) = some z at hz
        cases hz
        exact O.thin_child_descends B s jump k x v

/-- The induced predicate is exactly the original long-map boringness. -/
theorem thin_boring_iff (s : Nat) (jump : Nat → Nat) (k : Nat)
    (f : Prescription ((O.thinEvolution B s jump).child k)) :
    ((O.thinEvolution B s jump).safety k).boring f ↔
      (O.thinEndpointMap B s jump k f).Boring B := by
  let D := O.shiftedEdges B (retainedLevel s jump k)
  let F := O.thinEndpointMap B s jump k f
  have hactive : D.gapActive f = F.active := by
    funext x
    apply propext
    change (f x ≠ none) ↔ ((f x).map Subtype.val ≠ none)
    cases he : f x <;> simp [Option.map]
  change (D.gapPaths f).Boring (D.gapActive f) (jump k) ↔ (F.paths B).Boring F.active (jump k)
  rw [hactive]
  rfl

/-- Compressed edges are uniquely named by their ambient endpoint. -/
noncomputable def thinStageEquiv (s : Nat) (jump : Nat → Nat) (k : Nat) :
    (Σ x : Fin ((O.thinEvolution B s jump).width k), (O.thinEvolution B s jump).child k x) ≃
      Fin ((O.thinEvolution B s jump).width (k + 1)) where
  toFun p := p.2.1
  invFun z := ⟨(O.shiftedEdges B (retainedLevel s jump k)).root (jump k) z, ⟨z, rfl⟩⟩
  left_inv := by
    rintro ⟨x, ⟨z, hz⟩⟩
    cases hz
    rfl
  right_inv := by intro z; rfl

/-- The retained levels have unique parents, so they can be thinned again. -/
noncomputable def thinParentEdges (s : Nat) (jump : Nat → Nat) :
    (O.thinEvolution B s jump).ParentEdges where
  parent k z := ((O.thinStageEquiv B s jump k).symm z).1
  child k z := ((O.thinStageEquiv B s jump k).symm z).2
  target_eq := by
    intro k z
    exact (O.thinStageEquiv B s jump k).apply_symm_apply z

theorem thin_edges_injective (s : Nat) (jump : Nat → Nat) (k : Nat) :
    Function.Injective (fun p : Σ x : Fin ((O.thinEvolution B s jump).width k),
      (O.thinEvolution B s jump).child k x => (O.thinEvolution B s jump).target k p.1 p.2) := by
  exact (O.thinStageEquiv B s jump k).injective

end OrderedForest
end BoringMilliken
