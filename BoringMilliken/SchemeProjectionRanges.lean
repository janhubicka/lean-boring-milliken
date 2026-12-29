import BoringMilliken.SchemeRelativeCompletion
import BoringMilliken.FullSchemeProjection

/-! # The ranges of projected full schemes

Every node of the projected strong product at a retained level lies
in the corresponding full map's range. Thus endpoints belonging to
the projected carrier meet the relative-completion condition at
every earlier crossed map. -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

private theorem castLevel_enum_symm {s t : Nat} (e : s = t) (i : Fin d)
    (x : T i) (hx : (T i).level x = s) :
    O.castLevel e ((O.enum s).symm ⟨i,⟨x,hx⟩⟩) =
      (O.enum t).symm ⟨i,⟨x,hx.trans e⟩⟩ := by
  subst t
  rfl

namespace ExtensionBlock

/-- Transport the images of a reindexed block back to its actual range. -/
theorem asMap_image_toRange (f : O.ExtensionBlock B) (s h : Nat)
    (hs : f.source = s) (ht : f.finish = s+h) (a : Fin (O.width s)) :
    f.map.image (O.castLevel hs.symm a) =
      O.castLevel ht.symm ((f.asMap s h hs ht).image a) := by
  cases f with
  | mk r k F =>
    dsimp at hs
    subst s
    have he : k = h := by change r+k = r+h at ht; omega
    subst h
    rfl

end ExtensionBlock

namespace FullExtensionMap

/-- The root product representation identifies the actual image of the
unique root index from each component. -/
theorem rootProduct_image_enum {h : Nat} (F : O.FullExtensionMap B 0 h) (i : Fin d) :
    F.image (O.rootIndexEquiv.symm i) =
      (O.enum (0+h)).symm ⟨i,F.rootProduct.1 i⟩ := by
  rw [← F.rootProduct_toRoot]
  change (O.enum (0+h)).symm
    ⟨O.rootIndexEquiv (O.rootIndexEquiv.symm i),F.rootProduct.1 (O.rootIndexEquiv (O.rootIndexEquiv.symm i))⟩ =
      (O.enum (0+h)).symm ⟨i,F.rootProduct.1 i⟩
  exact congrArg (O.enum (0+h)).symm
    (congrArg (fun j : Fin d => (⟨j,F.rootProduct.1 j⟩ : T.Level (0+h)))
      (O.rootIndexEquiv.apply_symm_apply i))

end FullExtensionMap

namespace FullScheme

/-- All projected nodes at selected level j lie in the range of block j
(on the ambient, not reindexed, level). -/
theorem projection_node_in_range (f : O.FullScheme B) (j : Nat) (i : Fin d)
    (x : T i) (hx : x ∈ (f.projection i).sourceLevel j) :
    ∃ a : Fin (O.width (f.block j).source),
      (f.block j).map.image a = (O.enum (f.levels j)).symm ⟨i,⟨x,hx.2⟩⟩ := by
  cases j with
  | zero =>
    have he : x = (f.projection i).root := by
      rwa [(f.projection i).sourceLevel_zero_eq_singleton] at hx
    subst x
    let a := O.rootIndexEquiv.symm i
    let ht : (f.block 0).finish = 0+f.levels 0 := (Nat.zero_add _).symm
    refine ⟨O.castLevel f.source_zero.symm a,?_⟩
    have hmap := (f.block 0).asMap_image_toRange 0 (f.levels 0) f.source_zero ht a
    change (f.block 0).map.image (O.castLevel f.source_zero.symm a) =
      O.castLevel ht.symm (f.rootMap.image a) at hmap
    rw [hmap,FullExtensionMap.rootProduct_image_enum]
    exact castLevel_enum_symm ht.symm i (f.rootMap.rootProduct.1 i).1 (f.rootMap.rootProduct.1 i).2
  | succ n =>
    let C := O.selectedForestPathData B f.levels f.levels_strict f.rootMap.rootProduct
      (fun j => (f.boundaryMap j).map.paths B) i
    have hxC : x ∈ C.frontier (n+1) := by
      rw [← C.toStrongSubtree_sourceLevel]
      exact hx
    obtain ⟨p,hp,y,hpy,he⟩ := (C.frontier_succ_iff n x).1 hxC
    have hpL : (T i).level p = f.levels n := C.frontier_level n hp
    have hy : (T i).level y = f.levels n+1 :=
      ((T i).level_covBy hpy).trans (congrArg (·+1) hpL)
    let gap := strongGap f.levels n
    let R := (f.boundaryMap n).map.paths B
    have he' : x = O.forestPathNode B (f.levels n+1) gap R i y hy := he
    subst x
    obtain ⟨hl,_,hnode⟩ := O.forestPathNode_spec B (f.levels n+1) gap R i y hy
    let a := (O.enum (f.levels n+1)).symm ⟨i,⟨y,hy⟩⟩
    let ht : (f.block (n+1)).finish = (f.levels n+1)+gap :=
      (strongGap_eq f.levels f.levels_strict n).symm
    refine ⟨O.castLevel (f.consecutive n).symm a,?_⟩
    have hmap := (f.block (n+1)).asMap_image_toRange (f.levels n+1) gap (f.consecutive n) ht a
    change (f.block (n+1)).map.image (O.castLevel (f.consecutive n).symm a) =
      O.castLevel ht.symm ((f.boundaryMap n).image a) at hmap
    have heval : (f.boundaryMap n).image a =
        (O.enum ((f.levels n+1)+gap)).symm
          ⟨i,⟨O.forestPathNode B (f.levels n+1) gap R i y hy,hl⟩⟩ := by
      apply (O.enum ((f.levels n+1)+gap)).injective
      rw [Equiv.apply_symm_apply]
      exact hnode
    exact hmap.trans ((congrArg (O.castLevel ht.symm) heval).trans
      (castLevel_enum_symm ht.symm i _ hl))

/-- The ancestor of a projected endpoint at an earlier selected level
lies in the range of the corresponding ambient full map. -/
theorem projection_ancestor_in_range (f : O.FullScheme B) (j k : Nat) (hjk : j ≤ k)
    (i : Fin d) (x : T i) (hx : x ∈ (f.projection i).sourceLevel k) :
    ∃ a : Fin (O.width (f.block j).source),
      T.Ancestor (O.enum (f.levels j) ((f.block j).map.image a))
        (⟨i,⟨x,hx.2⟩⟩ : T.Level (f.levels k)) := by
  obtain ⟨y,hy,hyx⟩ := (f.projection i).exists_sourceLevel_ancestor hjk hx
  obtain ⟨a,ha⟩ := f.projection_node_in_range j i y hy
  refine ⟨a,?_⟩
  have he : O.enum (f.levels j) ((f.block j).map.image a) =
      (⟨i,⟨y,hy.2⟩⟩ : T.Level (f.levels j)) :=
    (congrArg (O.enum (f.levels j)) ha).trans ((O.enum (f.levels j)).apply_symm_apply _)
  rw [he]
  exact ⟨rfl,hyx⟩

/-- Any partial endpoint map landing in one level of the projection
is compatible with all earlier crossed ambient maps. -/
theorem endpointMap_respectsBlock_of_projection (f : O.FullScheme B) {s h : Nat}
    (F : O.EndpointMap s h) (j k : Nat) (hjk : j ≤ k) (ht : s+h = f.levels k)
    (hF : ∀ a z, F.endpoint a = some z →
      (O.enum (s+h) z).2.1 ∈ (f.projection (O.enum (s+h) z).1).carrier) :
    F.RespectsBlock (f.block j) := by
  intro a z hz
  have hmem := hF a z hz
  rcases he : O.enum (s+h) z with ⟨i,⟨x,hx⟩⟩
  rw [he] at hmem
  have hx' : x ∈ (f.projection i).sourceLevel k := ⟨hmem,hx.trans ht⟩
  obtain ⟨b,hb⟩ := f.projection_ancestor_in_range j k hjk i x hx'
  refine ⟨b,?_⟩
  -- Transfer only the absolute level index, keeping the component
  -- and actual underlying endpoint unchanged.
  exact ⟨hb.1,hb.2⟩

end FullScheme
end OrderedForest
end BoringMilliken
