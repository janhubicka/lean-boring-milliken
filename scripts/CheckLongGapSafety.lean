import BoringMilliken.RootTuples
import BoringMilliken.LongGapSafety

namespace BoringMilliken.LongGapExample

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

theorem edge_injective (k : Nat) :
    Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x => E.target k p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hv := congrArg Fin.val h
  change 2 * a.val + (if b then 1 else 0) = 2 * c.val + (if d then 1 else 0) at hv
  cases b <;> cases d <;> simp at hv
  all_goals
    have he : a = c := Fin.ext (by omega)
    subst c
    first | rfl | omega

def firstEndpoint : D.GapChild 2 0 := ⟨2, by decide⟩
def secondBad : D.GapChild 2 1 := ⟨4, by decide⟩

def bad : Prescription (D.GapChild 2) :=
  (Prescription.empty.insert 0 firstEndpoint).insert 1 secondBad

theorem bad_first : bad 0 = some firstEndpoint := by
  rw [bad, Prescription.insert_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
  exact Prescription.insert_self _ _ _
theorem bad_second : bad 1 = some secondBad := by simp [bad]

theorem gap_rejects_incompatible_paths : ¬ (D.gapOrderedSafety 2 edge_injective).boring bad := by
  intro hf
  change D.gapBoring bad at hf
  let P := D.gapPaths bad
  have h0 : P.node 0 2 = 2 := D.gapPaths_agree bad 0 firstEndpoint bad_first
  have h1 : P.node 1 2 = 4 := D.gapPaths_agree bad 1 secondBad bad_second
  have hp0 : D.parent 1 (P.node 0 2) = P.node 0 1 := by rw [P.step, D.parent_target]
  have hp1 : D.parent 1 (P.node 1 2) = P.node 1 1 := by rw [P.step, D.parent_target]
  rw [h0] at hp0
  rw [h1] at hp1
  have hn0 : P.node 0 1 = 1 := by simpa [D, E] using hp0.symm
  have hn1 : P.node 1 1 = 2 := by
    apply Fin.ext
    have he := congrArg Fin.val hp1.symm
    change (P.node 1 1).val = 4 / 2 at he
    change (P.node 1 1).val = 2
    omega
  have hc0 : P.child 0 0 = true := by
    have hs := P.step 0 0
    rw [P.start, hn0] at hs
    cases hc : P.child 0 0 <;> simp [E, hc] at hs ⊢
  have hc1 : P.child 1 0 = false := by
    have hs := P.step 1 0
    rw [P.start, hn1] at hs
    cases hc : P.child 1 0 <;> simp [E, hc] at hs ⊢
  have ha0 : D.gapActive bad 0 := by simp [LevelEvolution.ParentEdges.gapActive, bad_first]
  have ha1 : D.gapActive bad 1 := by simp [LevelEvolution.ParentEdges.gapActive, bad_second]
  have hi0 := P.induced_selected (D.gapActive bad) 0 ha0 0
  have hi1 := P.induced_selected (D.gapActive bad) 1 ha1 0
  rw [P.start, hc0] at hi0
  rw [P.start, hc1] at hi1
  have hb := hf 0 (by decide)
  change P.induced (D.gapActive bad) 0 0 ≠ some true ∨
    P.induced (D.gapActive bad) 0 1 ≠ some false at hb
  rcases hb with h | h
  · exact h hi0
  · exact h hi1

/-- Both individual endpoints exist, but their simultaneous root map violates
the coupled safety rule. -/
def incompatibleTuple : E.RootTuple 1 := fun a => if a = 0 then 1 else 2

theorem incompatible_tuple_not_boring : ¬ incompatibleTuple.Boring := by
  intro ⟨P, hp, hb⟩
  have hp0 : P.node 0 1 = 1 := by simpa [incompatibleTuple] using hp 0
  have hp1 : P.node 1 1 = 2 := by simpa [incompatibleTuple] using hp 1
  have hc0 : P.child 0 0 = true := by
    have hs := P.step 0 0
    rw [P.start, hp0] at hs
    cases hc : P.child 0 0 <;> simp [E, hc] at hs ⊢
  have hc1 : P.child 1 0 = false := by
    have hs := P.step 1 0
    rw [P.start, hp1] at hs
    cases hc : P.child 1 0 <;> simp [E, hc] at hs ⊢
  have hi0 := P.induced_selected (fun _ => True) 0 trivial 0
  have hi1 := P.induced_selected (fun _ => True) 1 trivial 0
  rw [P.start, hc0] at hi0
  rw [P.start, hc1] at hi1
  have h := hb 0 (by decide)
  change P.induced (fun _ => True) 0 0 ≠ some true ∨
    P.induced (fun _ => True) 0 1 ≠ some false at h
  exact h.elim (fun h0 => h0 hi0) (fun h1 => h1 hi1)

example : ∃ x : E.RootTuple 1, x.Boring := E.exists_boring_rootTuple 1

/-- A partial extension defined on exactly the two tuple nodes. -/
def tupleDomain (z : Fin (E.width 1)) : Prop := z = 1 ∨ z = 2

noncomputable def laterPaths : (E.tail 1).PathFamily :=
  (E.tail 1).completedPaths (fun _ => Prescription.empty)

theorem laterPaths_boring : laterPaths.Boring tupleDomain 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  trivial

theorem tuple_in_domain (a : Fin (E.width 0)) : tupleDomain (incompatibleTuple a) := by
  have hc : a.val = 0 ∨ a.val = 1 := by
    have ha := a.isLt
    change a.val < 2 at ha
    omega
  rcases hc with h0 | h1
  · have he : a = 0 := by apply Fin.ext; change a.val = 0; exact h0
    subst a
    simp [tupleDomain, incompatibleTuple]
  · have he : a = 1 := by apply Fin.ext; change a.val = 1; exact h1
    subst a
    simp [tupleDomain, incompatibleTuple]

/-- A boring partial map cannot repair the incompatible root tuple. -/
theorem partial_extension_reflects_nonboring :
    ¬ LevelEvolution.RootTuple.Boring E (fun a => laterPaths.node (incompatibleTuple a) 1) := by
  intro h
  have iff := LevelEvolution.RootTuple.boring_image_iff E D incompatibleTuple laterPaths tupleDomain
    laterPaths_boring tuple_in_domain
  exact incompatible_tuple_not_boring (iff.mp h)

end BoringMilliken.LongGapExample
