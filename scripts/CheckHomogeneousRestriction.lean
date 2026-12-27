import BoringMilliken.HomogeneousRestriction
import BoringMilliken.RelabelHasHomogeneous
import BoringMilliken.PathFamilyTail
import BoringMilliken.GenericThinPaths

/-! A two-root binary evolution with a coupled initial safety rule. -/

namespace BoringMilliken.LongGapExample
open LevelEvolution

def coupled : OrderedSafety (fun _ : Fin 2 => Bool) where
  boring := fun f => f 0 ≠ some true ∨ f 1 ≠ some false
  nonempty := ⟨Prescription.empty, by simp [Prescription.empty]⟩
  hereditary := by
    intro f hf keep
    rcases hf with h0 | h1
    · left; cases hk : keep 0 <;> simp [Prescription.restrict, hk, h0]
    · right; cases hk : keep 1 <;> simp [Prescription.restrict, hk, h1]
  safe := fun _ before => if before 0 = some true then true else false
  safety := by
    intro f hf x hx
    have hcases : x = 0 ∨ x = 1 := by have := x.isLt; omega
    rcases hcases with h0 | h1
    · subst x; left; simp [Prescription.before, Prescription.restrict]
    · subst x
      by_cases h0 : f 0 = some true
      · right; simp [Prescription.before, Prescription.restrict, h0]
      · left; simpa [Prescription.insert_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)] using h0

def safety : (k : Nat) → OrderedSafety (fun _ : Fin (2 ^ (k + 1)) => Bool)
  | 0 => coupled
  | _ + 1 =>
    { boring := fun _ => True
      nonempty := ⟨Prescription.empty, trivial⟩
      hereditary := by intro f hf keep; trivial
      safe := fun _ _ => false
      safety := by intro f hf x hx; trivial }

abbrev E : LevelEvolution where
  width := fun k => 2 ^ (k + 1)
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := safety

abbrev D : E.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 2 ^ ((k + 1) + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 2 ^ (k + 1)
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [E, h]; omega
    · simp [E, h]; omega

noncomputable def base : E.BoringRootTuple 0 :=
  ⟨fun a => a, E.defaultPathFamily, (by intro a; rfl), (by intro k hk; omega)⟩

noncomputable def laterMap : (E.tail (0 + (1 + 1))).PathFamily :=
  (E.tail (0 + (1 + 1))).defaultPathFamily

theorem laterBoring : laterMap.Boring (fun _ => True) 1 :=
  (E.tail (0 + (1 + 1))).defaultPathFamily_boring (fun _ => True) 1

/-- A nonconstant coloring: the first endpoint's parity. -/
def colour (n : Nat) (x : E.BoringRootTuple n) : Bool := (x.1 0).val % 2 == 0

def allRightMaps : E.Maps := fun _ _ => some true
noncomputable def allRightPaths : E.PathFamily := E.completedPaths allRightMaps

theorem allRight_boring : allRightPaths.Boring (fun _ => True) 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  change allRightPaths.induced (fun _ => True) 0 0 ≠ some true ∨
    allRightPaths.induced (fun _ => True) 0 1 ≠ some false
  right
  have hc : allRightPaths.child 1 0 = true := by
    change (E.safety 0).completedChild (allRightMaps 0) (E.walk allRightMaps 1 0) = true
    exact (E.safety 0).completedChild_agrees (allRightMaps 0) 1 true rfl
  have hi := allRightPaths.induced_selected (fun _ => True) 1 trivial 0
  rw [allRightPaths.start, hc] at hi
  rw [hi]
  decide

theorem allRight_boring_two : allRightPaths.Boring (fun _ => True) 2 := by
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    exact allRight_boring 0 (by decide)
  · have hk1 : k = 1 := by omega
    subst k
    change True
    trivial

/-- Cutting the coupled paths at level one gives a boring full continuation
which retains their original endpoints at level two. -/
example : (allRightPaths.tailCompletion (fun _ => True) 1).Boring (fun _ => True) 1 ∧
    ∀ a, (allRightPaths.tailCompletion (fun _ => True) 1).node
      (allRightPaths.node a 1) 1 = allRightPaths.node a 2 := by
  constructor
  · exact allRightPaths.tailCompletion_boring (fun _ => True) 1 1 (fun _ => True) allRight_boring_two
  · intro a
    exact allRightPaths.tailCompletion_node (fun _ => True) 1 a trivial 1

noncomputable def leftTuple : E.BoringRootTuple 1 :=
  RootTuple.defaultImage E (h := 1) base

noncomputable def rightTuple : E.BoringRootTuple 1 :=
  ⟨fun a => allRightPaths.node a 1, allRightPaths, (by intro a; rfl), allRight_boring⟩

example : colour 1 leftTuple = true := by
  change (((E.tail 0).defaultPath (base.1 0) 1).val % 2 == 0) = true
  have hs := (E.tail 0).defaultPath_step (base.1 0) 0
  change (E.tail 0).defaultPath (base.1 0) 1 = E.target 0 0 false at hs
  rw [hs]
  decide

example : colour 1 rightTuple = false := by
  change (((allRightPaths.node 0 1).val % 2 == 0) = false)
  have hc : allRightPaths.child 0 0 = true := by
    change (E.safety 0).completedChild (allRightMaps 0) (E.walk allRightMaps 0 0) = true
    exact (E.safety 0).completedChild_agrees (allRightMaps 0) 0 true rfl
  have hs := allRightPaths.step 0 0
  rw [allRightPaths.start, hc] at hs
  rw [hs]
  decide

/-- The default map at level two makes every image even. -/
theorem laterHomogeneous : RootTuple.Homogeneous E D 0 (1 + 1) 1 base
    laterMap laterBoring (colour ((0 + (1 + 1)) + 1)) true := by
  intro y hy
  change ((laterMap.node (y.1 0) 1).val % 2 == 0) = true
  have hstep := (E.tail (0 + (1 + 1))).defaultPath_step (y.1 0) 0
  change laterMap.node (y.1 0) 1 = E.target 2 (y.1 0) false at hstep
  rw [hstep]
  simp [E]

example : RootTuple.HasHomogeneous E D 0 base colour 1 true := by
  have hlater : RootTuple.HasHomogeneous E D 0 base colour 2 true :=
    ⟨1, laterMap, laterBoring, laterHomogeneous⟩
  exact RootTuple.hasHomogeneous_down E D 0 base colour (by decide : 1 ≤ 2) true hlater

/-- The tested restriction has the specified composed endpoints and keeps
the nonconstant coloring homogeneous above the same base. -/
example : ∃ (R : (E.tail (0 + 1)).PathFamily) (hR : R.Boring (fun _ => True) (1 + 1)),
    (∀ a : Fin (E.width (0 + 1)),
      HEq (R.node a (1 + 1))
        (laterMap.node (LevelEvolution.castIndex E (Nat.add_assoc 0 1 1)
          ((E.tail (0 + 1)).defaultPath a 1)) 1)) ∧
    RootTuple.Homogeneous E D 0 1 (1 + 1) base R hR (colour ((0 + 1) + (1 + 1))) true := by
  obtain ⟨R, hR, hends, hh⟩ := RootTuple.homogeneous_restrict_default E D 0 1 1 1
    base laterMap laterBoring (colour ((0 + (1 + 1)) + 1)) true laterHomogeneous
  refine ⟨R, hR, hends, ?_⟩
  intro y hy
  have hc := hh y hy
  simpa only [RootTuple.colour_cast] using hc

/-- Flip the labels without changing the actual binary-tree targets. -/
def flippedLabel : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

abbrev flippedEvolution : LevelEvolution :=
  E.relabel (fun _ _ => Bool) (fun _ _ => flippedLabel)

/-- Construct the decoder directly, independently of the transport operation. -/
def flippedDecoder : flippedEvolution.ParentEdges where
  parent := D.parent
  child k y := !(D.child k y)
  target_eq := by
    intro k y
    change E.target k (D.parent k y) (Bool.not (Bool.not (D.child k y))) = y
    simpa using D.target_eq k y

theorem binary_target_injective (k : Nat) (x : Fin (E.width k)) :
    Function.Injective (E.target k x) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  change 2 * x.val + (if a then 1 else 0) =
    2 * x.val + (if b then 1 else 0) at hv
  cases a <;> cases b <;> simp_all

/-- The nonconstant parity colouring still has its homogeneous witness after
the coupled system's child labels and decoder are changed. -/
example : RootTuple.HasHomogeneous flippedEvolution flippedDecoder 0
    (RootTuple.relabelEquiv E (fun _ _ => Bool) (fun _ _ => flippedLabel) 0 base)
    (RootTuple.relabelColour E (fun _ _ => Bool) (fun _ _ => flippedLabel) colour) 2 true := by
  apply (RootTuple.relabel_hasHomogeneous_iff_anyDecoder E (fun _ _ => Bool)
    (fun _ _ => flippedLabel) D flippedDecoder binary_target_injective 0 base colour 2 true).2
  exact ⟨1, laterMap, laterBoring, laterHomogeneous⟩

theorem binary_edge_injective (k : Nat) :
    Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x => E.target k p.1 p.2) := by
  intro ⟨x, a⟩ ⟨y, b⟩ h
  have hv := congrArg Fin.val h
  change 2 * x.val + (if a then 1 else 0) = 2 * y.val + (if b then 1 else 0) at hv
  have hxy : x = y := by
    apply Fin.ext
    cases a <;> cases b <;> simp_all <;> omega
  subst y
  have hab : a = b := by cases a <;> cases b <;> simp_all
  subst b
  rfl

/-- A two-gap retained path with only the first root active lifts through
the coupled initial level and preserves that root's exact endpoint. -/
example : ∃ P : E.PathFamily,
    P.Boring (fun a => a = 0) 4 ∧
    P.node 0 4 = ((E.gapEvolution D binary_edge_injective (fun _ => 2)).defaultPathFamily).node
      (0 : Fin (E.width 0)) 2 := by
  let G := E.gapEvolution D binary_edge_injective (fun _ => 2)
  let Q := G.defaultPathFamily
  have hQ : Q.Boring (fun a => a = (0 : Fin (E.width 0))) 2 :=
    G.defaultPathFamily_boring (fun a => a = (0 : Fin (E.width 0))) 2
  obtain ⟨P, hP, hp⟩ := E.gapEvolution_lift D binary_edge_injective (fun _ => 2)
    Q (fun a => a = 0) 2 hQ
  exact ⟨P, hP, hp 0 rfl⟩

end BoringMilliken.LongGapExample
