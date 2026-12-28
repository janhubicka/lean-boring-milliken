import BoringMilliken.DefaultStrongColours

namespace BoringMilliken.DefaultStrongTreeExample

/-- Nontrivial gaps with the first selected level above the ambient root. -/
def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) : (O.defaultStrongTree B oddLevels oddLevels_strict).levels 0 = 1 := rfl

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat) :
    let h := oddLevels (n + 1) - (oddLevels n + 1)
    let hh : (oddLevels n + 1) + h = oddLevels (n + 1) :=
      Nat.add_sub_of_le (Nat.succ_le_of_lt (oddLevels_strict (Nat.lt_succ_self n)))
    (O.strongBoundaryMap B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) n h hh).Boring B :=
  O.defaultStrongTree_boundary_boring B oddLevels oddLevels_strict n


example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (x : U) (h : Nat) (hx : O.NodeBoring B x) :
    O.NodeBoring B (O.defaultNode B (U.level x) x rfl h) :=
  O.defaultNode_boring B x h hx

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) :
    O.NodeBoring B (O.defaultStrongTree B oddLevels oddLevels_strict).root :=
  O.defaultStrongTree_root_boring B oddLevels oddLevels_strict

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (colour : U → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      ∀ n (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n),
        colour (O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n)) = colour x :=
  O.exists_color_stable_defaultStrongTree B colour

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (colour : O.BoringNode B → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      ∀ n (x : U) (hx : x ∈ (O.defaultStrongTree B levels hlevels).sourceLevel n)
        (hbor : O.NodeBoring B x),
        ∃ (hnext : O.NodeBoring B (O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n))),
          colour ⟨O.defaultNode B (levels n) x hx.2 (levels (n + 1) - levels n), hnext⟩ =
            colour ⟨x, hbor⟩ :=
  O.exists_boringColor_stable_defaultStrongTree B colour


example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat) (x : U)
    (hx : x ∈ (O.defaultStrongTree B oddLevels oddLevels_strict).sourceLevel n) :
    O.defaultNode B (oddLevels n) x hx.2 (oddLevels (n + 1) - oddLevels n) ∈
      (O.defaultStrongTree B oddLevels oddLevels_strict).sourceLevel (n + 1) :=
  O.defaultStrongTree_default_mem B oddLevels oddLevels_strict n x hx

end BoringMilliken.DefaultStrongTreeExample
