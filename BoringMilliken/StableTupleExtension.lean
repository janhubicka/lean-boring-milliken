import BoringMilliken.HomogeneousRestriction
import BoringMilliken.NestedLevelFusion

/-! # Persistence of stability along a default extension

The stability of one tuple persists after any jointly boring extension
that moves its distinguished coordinate along the default path. This is
the order-theoretic core of preserving earlier fusion requirements.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Stability of a single boring tuple under all boring extensions that
follow defaults in the distinguished coordinate. -/
def DefaultStableAt {κ : Type u} (D : E.ParentEdges) (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : E.BoringRootTuple n) : Prop :=
  ∀ h (y : E.BoringRootTuple (n + h)), RootTuple.Extends E D x.1 y.1 →
    y.1 a = (E.tail n).defaultPath (x.1 a) h → colour (n + h) y = colour n x

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (h : Nat) :
    HEq (E₁.defaultPath a h) (E₂.defaultPath b h) := by
  cases he
  cases hab
  rfl

/-- If a tuple is stable, any boring extension that uses defaults in the
distinguished coordinate is stable as well. -/
theorem DefaultStableAt.extend_default {κ : Type u} (D : E.ParentEdges) (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (n s : Nat)
    (x : E.BoringRootTuple n) (y : E.BoringRootTuple (n + s))
    (hx : E.DefaultStableAt D a colour n x)
    (hxy : RootTuple.Extends E D x.1 y.1)
    (hdefault : y.1 a = (E.tail n).defaultPath (x.1 a) s) :
    E.DefaultStableAt D a colour (n + s) y := by
  intro t z hyz hzdefault
  let z' := RootTuple.castBoringLevel (Nat.add_assoc n s t) z
  have hxz : RootTuple.Extends E D x.1 z'.1 :=
    RootTuple.boring_extends_trans E D n s t x y z hxy hyz
  have hpaths : HEq (((E.tail n).tail s).defaultPath ((E.tail n).defaultPath (x.1 a) s) t)
      ((E.tail (n + s)).defaultPath (y.1 a) t) :=
    defaultPath_evolution_heq (E.tail_tail n s) _ _ (heq_of_eq hdefault.symm) t
  have hdef : z'.1 a = (E.tail n).defaultPath (x.1 a) (s + t) := by
    apply eq_of_heq
    have hc := RootTuple.castLevel_apply_heq (Nat.add_assoc n s t) z.1 a
    exact hc.trans ((heq_of_eq hzdefault).trans (hpaths.symm.trans
      (heq_of_eq ((E.tail n).defaultPath_add (x.1 a) s t).symm)))
  have hycolour := hx s y hxy hdefault
  have hzcolour := hx (s + t) z' hxz hdef
  have hcast := RootTuple.colour_cast E colour (Nat.add_assoc n s t) z
  exact hcast.symm.trans (hzcolour.trans hycolour.symm)

end LevelEvolution
end BoringMilliken
