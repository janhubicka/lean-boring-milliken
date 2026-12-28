import BoringMilliken.StrongEvolutionRoots
import BoringMilliken.DefaultStrongEvolution
import BoringMilliken.OneDimensionalBase

/-! # The finite base construction inside a stabilized default strong tree

This gives a homogeneous witness in the induced level evolution. Comparison
of its boring root tuples and maps with the original forest is separate.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- The selected one-coordinate evolution has a distinguished unique root. -/
noncomputable def defaultStrongEvolutionRoot (levels : Nat → Nat) (hlevels : StrictMono levels) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    Fin ((O.strongEvolution B S levels hs hlevels).width 0) := by
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  have hone := O.strongEvolution_width_zero S levels hs B hlevels
  exact ⟨0, by change 0 < (O.strongEvolution B S levels hs hlevels).width 0; omega⟩

/-- Read a selected boring root tuple as its single actual ambient node and
apply an ambient colouring. -/
noncomputable def defaultStrongEvolutionColour {κ : Type u}
    (levels : Nat → Nat) (hlevels : StrictMono levels) (colour : U → κ)
    (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).BoringRootTuple n) : κ :=
  colour (O.defaultStrongEvolutionNode B levels hlevels n
    (x.1 (O.defaultStrongEvolutionRoot B levels hlevels)))

/-- Any finite ambient colouring has a selected default strong tree whose
induced evolution has a homogeneous witness above a boring root tuple. -/
theorem exists_defaultStrongEvolution_homogeneous {κ : Type u} [Fintype κ] (colour : U → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      let D := O.strongEvolutionParentEdges B S levels hs hlevels
      let χ := O.defaultStrongEvolutionColour B levels hlevels colour
      ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
        RootTuple.HasHomogeneous E D m base χ 1 c := by
  obtain ⟨levels, hlevels, hstable⟩ := O.exists_color_stable_defaultStrongEvolution B colour
  let S := O.defaultStrongVector B levels hlevels
  let hs := O.defaultStrongVector_levels B levels hlevels
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let r := O.defaultStrongEvolutionRoot B levels hlevels
  let χ := O.defaultStrongEvolutionColour B levels hlevels colour
  have hone : E.width 0 = 1 := O.strongEvolution_width_zero S levels hs B hlevels
  have hstep : ∀ n (x : E.BoringRootTuple n),
      χ (n + 1) (RootTuple.defaultImage E (h := 1) x) = χ n x := by
    intro n x
    have he := (E.tail n).defaultPath_step (x.1 r) 0
    change (E.tail n).defaultPath (x.1 r) 1 = E.target n (x.1 r) ((E.safety n).defaultChild (x.1 r)) at he
    change colour (O.defaultStrongEvolutionNode B levels hlevels (n + 1)
      ((E.tail n).defaultPath (x.1 r) 1)) = colour (O.defaultStrongEvolutionNode B levels hlevels n (x.1 r))
    exact (congrArg (fun j => colour (O.defaultStrongEvolutionNode B levels hlevels (n + 1) j)) he).trans
      (hstable n (x.1 r))
  exact ⟨levels, hlevels, E.one_dimensional_somewhereDense_of_defaultStep D hone χ hstep⟩


/-- Extend a colouring of ambient boring nodes to all ambient nodes, using
the boring root's colour away from the original domain. -/
noncomputable def extendBoringNodeColour {κ : Type u} (colour : O.BoringNode B → κ) : U → κ := by
  classical
  exact fun x => if hx : O.NodeBoring B x then colour ⟨x, hx⟩ else colour ⟨⊥, O.nodeBoring_root B⟩

@[simp] theorem extendBoringNodeColour_boring {κ : Type u} (colour : O.BoringNode B → κ)
    (x : U) (hx : O.NodeBoring B x) :
    O.extendBoringNodeColour B colour x = colour ⟨x, hx⟩ := by
  classical
  simp [extendBoringNodeColour, hx]

/-- The selected-evolution homogeneous witness also exists for a finite
colouring originally defined only on ambient boring nodes. The extension
agrees with the given colouring on that domain. -/
theorem exists_defaultStrongEvolution_homogeneous_boringColour {κ : Type u} [Fintype κ]
    (colour : O.BoringNode B → κ) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      let D := O.strongEvolutionParentEdges B S levels hs hlevels
      let χ := O.defaultStrongEvolutionColour B levels hlevels (O.extendBoringNodeColour B colour)
      ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
        RootTuple.HasHomogeneous E D m base χ 1 c :=
  O.exists_defaultStrongEvolution_homogeneous B (O.extendBoringNodeColour B colour)

end OrderedForest
end BoringMilliken
