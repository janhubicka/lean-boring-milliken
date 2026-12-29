import BoringMilliken.TailMapTransport
import BoringMilliken.SchemeDepth

/-! # Transport of full scheme blocks and comparison on the tail -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

private theorem ancestor_congr_levels {s s' t t' : Nat}
    (hs : s = s') (ht : t = t') {x : Fin (O.width s)} {x' : Fin (O.width s')}
    {y : Fin (O.width t)} {y' : Fin (O.width t')}
    (hx : HEq x x') (hy : HEq y y') :
    T.Ancestor (O.enum s x) (O.enum t y) ↔
      T.Ancestor (O.enum s' x') (O.enum t' y') := by
  subst s'
  subst t'
  cases hx
  cases hy
  rfl

variable (O B)

/-- Move a cone block back to its original absolute levels. -/
noncomputable def blockFromCones (n : Nat)
    (b : (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem) :
    O.ExtensionBlock B :=
  ⟨n+b.source,b.gap,O.mapFromCones B n b.source b.gap b.map⟩

theorem blockFromCones_source (n : Nat)
    (b : (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem) :
    (O.blockFromCones B n b).source = n+b.source := rfl

theorem blockFromCones_finish (n : Nat)
    (b : (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem) :
    (O.blockFromCones B n b).finish = n+b.finish :=
  Nat.add_assoc n b.source b.gap

/-- Move a block to a specified relative level of the cone forest. -/
noncomputable def blockToConesAt (n s : Nat) (b : O.ExtensionBlock B)
    (hs : b.source = n+s) :
    (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem :=
  ⟨s,b.gap,O.mapToCones B n s b.gap
    (b.asMap (n+s) b.gap hs (congrArg (·+b.gap) hs))⟩

theorem blockFromCones_toAt (n s : Nat) (b : O.ExtensionBlock B)
    (hs : b.source = n+s) :
    O.blockFromCones B n (O.blockToConesAt B n s b hs) = b := by
  cases b with
  | mk t h F =>
    change t = n+s at hs
    subst t
    change (⟨n+s,h,O.mapFromCones B n s h (O.mapToCones B n s h F)⟩ : O.ExtensionBlock B) = _
    rw [O.mapFromCones_toCones]

/-- Every block starting no earlier than the cut has a unique rebasing. -/
noncomputable def blockToCones (n : Nat) (b : O.ExtensionBlock B) (hs : n ≤ b.source) :
    (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem :=
  O.blockToConesAt B n (b.source-n) b (Nat.add_sub_of_le hs).symm

theorem blockFromCones_toCones (n : Nat) (b : O.ExtensionBlock B) (hs : n ≤ b.source) :
    O.blockFromCones B n (O.blockToCones B n b hs) = b :=
  O.blockFromCones_toAt B n _ b _

theorem blockToCones_source (n : Nat) (b : O.ExtensionBlock B) (hs : n ≤ b.source) :
    (O.blockToCones B n b hs).source = b.source-n := rfl

/-- The absolute image determines the entire cone block. -/
theorem blockFromCones_injective (n : Nat) :
    Function.Injective (O.blockFromCones B n) := by
  intro b c h
  cases b with
  | mk s k F =>
    cases c with
    | mk t l G =>
      have hs := congrArg ExtensionBlock.source h
      change n+s = n+t at hs
      have hst : s=t := by omega
      subst t
      have hh := congrArg ExtensionBlock.gap h
      change k=l at hh
      subst l
      change (⟨n+s,k,O.mapFromCones B n s k F⟩ : O.ExtensionBlock B) =
        ⟨n+s,k,O.mapFromCones B n s k G⟩ at h
      injection h with hsrc hgap hmap
      have hFG : F = G := (O.coneFullMapEquiv B n s k).symm.injective hmap
      subst G
      rfl

/-- Ancestry between cone block endpoints is exactly ambient ancestry. -/
theorem blockFromCones_respects_iff (n : Nat)
    (g f : (O.allLevelConeModel B n).ordered.ExtensionBlock (O.allLevelConeModel B n).boringSystem) :
    (O.blockFromCones B n g).Respects (O.blockFromCones B n f) ↔ g.Respects f := by
  let A := O.allLevelConeModel B n
  have hh (a : Fin (A.ordered.width g.source)) (b : Fin (A.ordered.width f.source)) :
      T.Ancestor (O.enum (O.blockFromCones B n f).finish ((O.blockFromCones B n f).map.image b))
        (O.enum (O.blockFromCones B n g).finish ((O.blockFromCones B n g).map.image a)) ↔
      A.forest.Ancestor (A.ordered.enum f.finish (f.map.image b))
        (A.ordered.enum g.finish (g.map.image a)) := by
    have hc := (O.allLevelConeValue_ancestor_iff n
      (A.ordered.enum f.finish (f.map.image b)) (A.ordered.enum g.finish (g.map.image a)))
    change A.forest.Ancestor _ _ ↔
      T.Ancestor (O.allLevelConeValue n f.finish (O.allLevelConeEnum B n f.finish (f.map.image b)))
        (O.allLevelConeValue n g.finish (O.allLevelConeEnum B n g.finish (g.map.image a))) at hc
    have hef := O.allLevelConeEnum_value B n f.finish (f.map.image b)
    have heg := O.allLevelConeEnum_value B n g.finish (g.map.image a)
    have hc' : A.forest.Ancestor (A.ordered.enum f.finish (f.map.image b))
        (A.ordered.enum g.finish (g.map.image a)) ↔
        T.Ancestor (O.enum (n+f.finish) (f.map.image b))
          (O.enum (n+g.finish) (g.map.image a)) :=
      hc.trans (Iff.of_eq (congrArg₂ (fun x y => T.Ancestor x y) hef heg))
    exact (ancestor_congr_levels (O.blockFromCones_finish B n f)
      (O.blockFromCones_finish B n g)
      (O.mapFromCones_image B n f.source f.gap f.map b)
      (O.mapFromCones_image B n g.source g.gap g.map a)).trans hc'.symm
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h a
    exact ⟨b,(hh a b).1 hb⟩
  · intro h a
    obtain ⟨b,hb⟩ := h a
    exact ⟨b,(hh a b).2 hb⟩

end OrderedForest
end BoringMilliken
