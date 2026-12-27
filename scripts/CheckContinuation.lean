import BoringMilliken.RelabelEvolution
import BoringMilliken.StableColours
import BoringMilliken.Examples
import BoringMilliken.RootPrefix

namespace BoringMilliken.ContinuationExample
open LevelEvolution

/-- A two-node system with the coupled at-most-one-right safety rule. -/
def evolution : LevelEvolution where
  width := fun _ => 2
  child := fun _ _ => Bool
  target := fun _ x _ => x
  target_order := by intro k x y h a b; exact h
  safety := fun _ => Examples.oneRight 2

def flip : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def allLeft : evolution.PathFamily where
  node := fun a _ => a
  child := fun _ _ => false
  start := by intro a; rfl
  step := by intro a k; rfl

theorem allLeft_boring (h : Nat) : allLeft.Boring (fun _ => True) h := by
  intro k hk a b ha hb
  have he := allLeft.induced_selected (fun _ => True) a trivial k
  change allLeft.induced (fun _ => True) k a = some false at he
  rw [he] at ha
  cases ha

def parents : evolution.ParentEdges where
  parent := fun _ x => x
  child := fun _ _ => false
  target_eq := by intro k x; rfl

def initialTuple : evolution.BoringRootTuple 1 :=
  ⟨fun a => a, allLeft, (fun _ => rfl), allLeft_boring 1⟩

example (h : Nat) : RootTuple.Boring evolution (h := 1 + h)
    (fun a => (evolution.tail 1).defaultPath (initialTuple.1 a) h : evolution.RootTuple (1 + h)) :=
  RootTuple.default_image_boring evolution (h := h) initialTuple

example (h : Nat) : RootTuple.Extends evolution (m := 1) (h := h) parents initialTuple.1
    (fun a => (evolution.tail 1).defaultPath (initialTuple.1 a) h : evolution.RootTuple (1 + h)) :=
  RootTuple.default_image_extends evolution parents (h := h) initialTuple

/-- Flipping every edge label changes both displayed labels but keeps the
dependent, coupled boring system and the whole long map. -/
example (k : Nat) :
    (allLeft.relabel evolution (fun _ _ => Bool) (fun _ _ => flip)).child
      (show Fin ((evolution.relabel (fun _ _ => Bool) (fun _ _ => flip)).width 0) from (0 : Fin 2)) k = true := rfl

example (h : Nat) :
    (allLeft.relabel evolution (fun _ _ => Bool) (fun _ _ => flip)).Boring (fun _ => True) h :=
  (allLeft.relabel_boring_iff evolution (fun _ _ => Bool) (fun _ _ => flip) _ h).2 (allLeft_boring h)

/-- A concrete coloring whose reachable color set shrinks above the root. -/
def colour (n : Nat) : Bool := n == 0

example : true ∈ StableColours.upperColours colour 0 :=
  (StableColours.mem_upperColours colour 0 true).2 ⟨0, le_rfl, rfl⟩

example : false ∈ StableColours.upperColours colour 0 :=
  (StableColours.mem_upperColours colour 0 false).2 ⟨1, by decide, rfl⟩

example : true ∉ StableColours.upperColours colour 1 := by
  intro hc
  obtain ⟨z, hz, hcolour⟩ := (StableColours.mem_upperColours colour 1 true).1 hc
  have hz0 : z = 0 := by simpa [colour] using hcolour
  subst z
  exact Nat.not_succ_le_zero _ hz

example : ∃ x, 0 ≤ x ∧ ∀ y, x ≤ y →
    StableColours.upperColours colour y = StableColours.upperColours colour x :=
  StableColours.exists_stable_upperColours colour 0

end BoringMilliken.ContinuationExample
