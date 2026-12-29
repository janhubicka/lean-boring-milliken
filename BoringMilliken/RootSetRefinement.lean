import BoringMilliken.RootSetDensityGraft
import BoringMilliken.BoringConeRefinementTuples

/-! # Exact root-extension geometry for arbitrary selected cones -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))
set_option quotPrecheck false
local notation "F" => (O.shiftedEdges B s).rootSetFreeCones X
local notation "M" => O.rootSetConeModel B s X
variable (Q : StrongVectorSubtree (O.rootSetConeForest s X))

/-- The extension from each original frontier node to the chosen root
of its completed cone. This is a joint boring map. -/
noncomputable def rootSetRefinementMap (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) : O.EndpointMap s (Q.levels 0) :=
  O.boringConeRefinementRootMap B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

theorem rootSetRefinementMap_boring (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) :
    (O.rootSetRefinementMap B s X Q hQ).Boring B :=
  O.boringConeRefinementRootMap_boring B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

theorem rootSetRefinementMap_total (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (a : Fin (O.width s)) :
    (O.rootSetRefinementMap B s X Q hQ).active a :=
  O.boringConeRefinementRootMap_total B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ a

theorem rootSetRefinementMap_injective (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) :
    Function.Injective (O.rootSetRefinementMap B s X Q hQ).endpoint :=
  O.boringConeRefinementRootMap_injective B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ

theorem rootSetRefinementMap_image_iff (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (z : Fin (O.width (s+Q.levels 0))) :
    (∃ a, (O.rootSetRefinementMap B s X Q hQ).endpoint a = some z) ↔
      (O.enum (s+Q.levels 0) z).2.1 ∈ ((O.rootSetGraft B s X Q hQ hd).coordinate (O.enum (s+Q.levels 0) z).1).carrier :=
  O.boringConeRefinementRootMap_image_iff B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ z

/-- The root-extension map is a bijection onto the actual new frontier. -/
noncomputable def rootSetRefinementEquiv (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) :
    Fin (O.width s) ≃ {z : Fin (O.width (s+Q.levels 0)) //
      (O.enum (s+Q.levels 0) z).2.1 ∈ ((O.rootSetGraft B s X Q hQ hd).coordinate (O.enum (s+Q.levels 0) z).1).carrier} := by
  let R := O.rootSetRefinementMap B s X Q hQ
  have hex (a : Fin (O.width s)) : ∃ z, R.endpoint a = some z := by
    have ha := O.rootSetRefinementMap_total B s X Q hQ a
    cases he : R.endpoint a with
    | none => exact False.elim (ha he)
    | some z => exact ⟨z,rfl⟩
  let f (a : Fin (O.width s)) := Classical.choose (hex a)
  have hf (a : Fin (O.width s)) : R.endpoint a = some (f a) :=
    Classical.choose_spec (hex a)
  let g (a : Fin (O.width s)) : {z : Fin (O.width (s+Q.levels 0)) //
        (O.enum (s+Q.levels 0) z).2.1 ∈ ((O.rootSetGraft B s X Q hQ hd).coordinate (O.enum (s+Q.levels 0) z).1).carrier} :=
    ⟨f a,(O.rootSetRefinementMap_image_iff B s X Q hQ hd (f a)).1 ⟨a,hf a⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b he
    apply O.rootSetRefinementMap_injective B s X Q hQ
    exact (hf a).trans ((congrArg (fun z => some z.val) he).trans (hf b).symm)
  · intro z
    obtain ⟨a,ha⟩ := (O.rootSetRefinementMap_image_iff B s X Q hQ hd z.val).2 z.property
    refine ⟨a,Subtype.ext ?_⟩
    exact Option.some.inj ((hf a).symm.trans ha)

/-- Root extension on tuples in the actual graft: no restriction to one
selected cone per original coordinate is imposed. -/
noncomputable def rootSetRefinementTuple (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (x : (O.toLevelEvolution B).RootTuple s) :
    (O.strongEvolution B (O.rootSetGraft B s X Q hQ hd).coordinate (O.rootSetGraft B s X Q hQ hd).levels (O.rootSetGraft B s X Q hQ hd).synchronized (O.rootSetGraft B s X Q hQ hd).levels_strictMono).RootTuple s :=
  O.boringConeRefinementTuple B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ x

theorem rootSetRefinementTuple_boring_iff (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (x : (O.toLevelEvolution B).RootTuple s) :
    (O.rootSetRefinementTuple B s X Q hQ hd x).Boring ↔ x.Boring :=
  O.boringConeRefinementTuple_boring_iff B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ x

theorem rootSetRefinementTuple_ambient (hQ : (M).ordered.BoringStrongProduct (M).boringSystem Q.coordinate Q.levels
    Q.synchronized Q.levels_strictMono) (hd : 0 < d) (x : (O.toLevelEvolution B).RootTuple s) :
    HEq (O.strongRootTupleToAmbient B (O.rootSetGraft B s X Q hQ hd).coordinate (O.rootSetGraft B s X Q hQ hd).levels (O.rootSetGraft B s X Q hQ hd).synchronized (O.rootSetGraft B s X Q hQ hd).levels_strictMono s
      (O.rootSetRefinementTuple B s X Q hQ hd x))
      (fun a => (O.boringConeRefinementRootPaths B s F M Q.coordinate Q.levels
        Q.synchronized Q.levels_strictMono hQ).node (x a) (Q.levels 0) :
          (O.toLevelEvolution B).RootTuple (s+Q.levels 0)) :=
  O.boringConeRefinementTuple_ambient B s F M Q.coordinate Q.levels Q.synchronized Q.levels_strictMono hQ x

end OrderedForest
end BoringMilliken
