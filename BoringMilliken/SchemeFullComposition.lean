import BoringMilliken.SchemeBasicChoices

/-! # Full boring maps are closed under composition

This provides the typed operations needed to build relative completions
by alternating ambient blocks with safely completed basic choices. -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullExtensionMap
variable {s h j : Nat} (F : O.FullExtensionMap B s h) (G : O.FullExtensionMap B (s+h) j)

/-- Ordinary composition of full maps remains full and boring. -/
noncomputable def compose : O.FullExtensionMap B s (h+j) where
  map := F.map.compose B G.map
  full a := (F.map.compose_active B G.map a).mpr ⟨F.image a,F.endpoint_eq a,G.full _⟩
  boring := F.map.compose_boring B G.map F.boring G.boring

theorem compose_image (a : Fin (O.width s)) :
    (F.compose G).image a = O.castLevel (Nat.add_assoc s h j) (G.image (F.image a)) := by
  have he := (F.compose G).endpoint_eq a
  change (F.map.compose B G.map).endpoint a = _ at he
  rw [F.map.compose_some B G.map a (F.image a) (G.image (F.image a))
    (F.endpoint_eq a) (G.endpoint_eq (F.image a))] at he
  exact (Option.some.inj he).symm

end FullExtensionMap

/-- The source indexing used in composition witnesses is literally
equivalent to the range of the injective full map. -/
noncomputable def FullExtensionMap.imageRangeEquiv {s h : Nat} (F : O.FullExtensionMap B s h) :
    Fin (O.width s) ≃ Set.range F.image :=
  Equiv.ofInjective F.image F.image_injective

namespace BasicChoice
variable {t : Nat} (p : O.BasicChoice B t)

/-- Regard a full basic choice as an actual one-step endpoint map. -/
def endpointMap : O.EndpointMap t 1 where
  endpoint x := some (p.image x)
  descends x z hz := by
    have h := Option.some.inj hz
    rw [← h]
    exact p.image_ancestor x

theorem endpointMap_boring : p.endpointMap.Boring B := by
  let E := (O.toLevelEvolution B).tail t
  let f : E.Maps := fun k => match k with
    | 0 => fun x => some (p.child x)
    | _+1 => fun _ => none
  let P := E.completedPaths f
  have hnode (x : Fin (O.width t)) : P.node x 1 = p.image x := by
    change E.target 0 x ((E.safety 0).completedChild (f 0) x) = p.image x
    have h := (E.safety 0).completedChild_agrees (f 0) x (p.child x) rfl
    rw [h]
    rfl
  apply (p.endpointMap.boring_iff_paths B P ?_).2
  · intro k hk
    have hzero : k=0 := by omega
    subst k
    change (E.safety 0).boring (P.induced p.endpointMap.active 0)
    rw [PathFamily.induced_completed f p.endpointMap.active 0]
    exact (E.safety 0).hereditary _ ((E.safety 0).complete_boring _ p.boring) _
  · intro x z hz
    exact (hnode x).trans (Option.some.inj hz)

noncomputable def toFullMap : O.FullExtensionMap B t 1 where
  map := p.endpointMap
  full x := by intro h; cases h
  boring := p.endpointMap_boring

theorem toFullMap_image (x : Fin (O.width t)) : p.toFullMap.image x = p.image x :=
  p.toFullMap.map.paths_agree B x _ rfl

/-- Restrict a full boring basic map to the exact range of a preceding
full map, as in the omitted-level definition. -/
noncomputable def rangePrescription (f : O.ExtensionBlock B)
    (q : O.BasicChoice B f.finish) : Prescription (O.Child f.finish) := by
  classical
  exact Prescription.restrict (fun y => some (q.child y) : Prescription (O.Child f.finish))
    (fun y => decide (y ∈ Set.range f.map.image))

theorem rangePrescription_boring (f : O.ExtensionBlock B) (q : O.BasicChoice B f.finish) :
    ((O.toLevelEvolution B).safety f.finish).boring (rangePrescription f q) := by
  classical
  unfold rangePrescription
  exact ((O.toLevelEvolution B).safety f.finish).hereditary _ q.boring _

theorem rangePrescription_agrees (f : O.ExtensionBlock B) (q : O.BasicChoice B f.finish)
    (x : Fin (O.width f.source)) :
    rangePrescription f q (f.map.image x) = some (q.child (f.map.image x)) := by
  classical
  have hx : f.map.image x ∈ Set.range f.map.image := ⟨x,rfl⟩
  simp [rangePrescription,Prescription.restrict]
  exact hx

end BasicChoice
end OrderedForest
end BoringMilliken
