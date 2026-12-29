import BoringMilliken.SchemeFullComposition
import BoringMilliken.SchemeCompositionOrder

/-! # Full boring maps with absolute source and target

The wrapper keeps the existing gap-indexed map and its exact endpoint
level, exposing ordinary typed composition without repeated transports. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

structure AbsoluteFullMap (s t : Nat) where
  gap : Nat
  finish_eq : s + gap = t
  map : O.FullExtensionMap B s gap

private theorem castLevel_cancel {s t : Nat} (e : s = t) (z : Fin (O.width s)) :
    O.castLevel e.symm (O.castLevel e z) = z := by
  cases e
  rfl

namespace AbsoluteFullMap
variable {O B} {s t u : Nat} (F : O.AbsoluteFullMap B s t)

noncomputable def image (x : Fin (O.width s)) : Fin (O.width t) :=
  O.castLevel F.finish_eq (F.map.image x)

theorem image_ancestor (x : Fin (O.width s)) :
    T.Ancestor (O.enum s x) (O.enum t (F.image x)) := by
  cases F with
  | mk k hk F =>
    subst t
    exact F.image_descends x

/-- Composition of maps on adjacent absolute levels. -/
noncomputable def compose (G : O.AbsoluteFullMap B t u) : O.AbsoluteFullMap B s u := by
  cases F with
  | mk h hh F =>
    subst t
    exact ⟨h+G.gap,(Nat.add_assoc s h G.gap).symm.trans G.finish_eq,F.compose G.map⟩

theorem compose_image (G : O.AbsoluteFullMap B t u) (x : Fin (O.width s)) :
    (F.compose G).image x = G.image (F.image x) := by
  cases F with
  | mk h hh F =>
    subst t
    cases G with
    | mk k hk G =>
      subst u
      change O.castLevel (Nat.add_assoc s h k).symm ((F.compose G).image x) = G.image (F.image x)
      -- The composite map's target is s+(h+k); compose_image already
      -- transports the endpoint from (s+h)+k to that level.
      rw [F.compose_image]
      exact O.castLevel_cancel (Nat.add_assoc s h k) _

/-- The gap-indexed full map interpreted at its literal endpoint. -/
def ofMap {h : Nat} (F : O.FullExtensionMap B s h) : O.AbsoluteFullMap B s (s+h) :=
  ⟨h,rfl,F⟩

theorem ofMap_image {h : Nat} (F : O.FullExtensionMap B s h) (x : Fin (O.width s)) :
    (ofMap F).image x = F.image x := rfl

def ofBlock (f : O.ExtensionBlock B) : O.AbsoluteFullMap B f.source f.finish :=
  ofMap f.map

theorem ofBlock_image (f : O.ExtensionBlock B) (x : Fin (O.width f.source)) :
    (ofBlock f).image x = f.map.image x := rfl

noncomputable def ofBasic {t : Nat} (q : O.BasicChoice B t) : O.AbsoluteFullMap B t (t+1) :=
  ofMap q.toFullMap

theorem ofBasic_image {t : Nat} (q : O.BasicChoice B t) (x : Fin (O.width t)) :
    (ofBasic q).image x = q.image x := q.toFullMap_image x

/-- Reindex the source along a known equality of absolute levels. -/
def reindexSource {r : Nat} (e : r = s) : O.AbsoluteFullMap B r t := by
  subst r
  exact F

theorem reindexSource_image {r : Nat} (e : r = s) (x : Fin (O.width r)) :
    (F.reindexSource e).image x = F.image (O.castLevel e x) := by
  subst r
  rfl

/-- Reindex the target along a known equality of absolute levels. -/
def reindexTarget {r : Nat} (e : t = r) : O.AbsoluteFullMap B s r := by
  subst r
  exact F

theorem reindexTarget_image {r : Nat} (e : t = r) (x : Fin (O.width s)) :
    (F.reindexTarget e).image x = O.castLevel e (F.image x) := by
  subst r
  rfl

/-- Regard an absolute map as a block. -/
def toBlock : O.ExtensionBlock B := ⟨s,F.gap,F.map⟩

theorem toBlock_source : F.toBlock.source = s := rfl

theorem toBlock_finish : F.toBlock.finish = t := F.finish_eq

/-- Range comparison expressed on absolute typed endpoints. -/
def Respects (f : O.ExtensionBlock B) : Prop :=
  ∀ x : Fin (O.width s), ∃ y : Fin (O.width f.source),
    T.Ancestor (O.enum f.finish (f.map.image y)) (O.enum t (F.image x))

theorem respects_toBlock (f : O.ExtensionBlock B) (h : F.Respects f) :
    F.toBlock.Respects f := by
  cases F with
  | mk k hk F =>
    subst t
    exact h

theorem respects_compose (G : O.AbsoluteFullMap B t u) (f : O.ExtensionBlock B)
    (h : F.Respects f) : (F.compose G).Respects f := by
  intro x
  obtain ⟨y,hy⟩ := h x
  rw [compose_image]
  exact ⟨y,T.ancestor_trans hy (G.image_ancestor _)⟩

end AbsoluteFullMap
end OrderedForest
end BoringMilliken
