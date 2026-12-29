import BoringMilliken.AbsoluteFullMap

/-! # Relative completion of partially prescribed endpoints

Choose full boring basic maps on the omitted levels, preserving all
prescribed paths. Alternate these maps with the existing ambient
blocks. The induction ensures that every new endpoint descends from
the range of every crossed ambient map, including on the newly
completed part of the domain. -/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace EndpointMap

/-- All prescribed endpoints descend from the range of a given block.
The unprescribed nodes impose no conditions. -/
def RespectsBlock {s h : Nat} (F : O.EndpointMap s h) (g : O.ExtensionBlock B) : Prop :=
  ∀ x z, F.endpoint x = some z → ∃ y : Fin (O.width g.source),
    T.Ancestor (O.enum g.finish (g.map.image y)) (O.enum (s+h) z)

/-- Compatibility at the endpoint forces the ambient block to be
traversed on the unique ancestor route. -/
theorem respectsBlock_traverse {s h : Nat} {F : O.EndpointMap s h}
    {g : O.ExtensionBlock B} (hr : F.RespectsBlock g)
    {x : Fin (O.width s)} {z : Fin (O.width (s+h))} (hz : F.endpoint x = some z)
    (y : Fin (O.width g.source))
    (hy : T.Ancestor (O.enum g.source y) (O.enum (s+h) z)) :
    T.Ancestor (O.enum g.finish (g.map.image y)) (O.enum (s+h) z) := by
  obtain ⟨w,hw⟩ := hr x z hz
  have he := (O.enum g.source).injective
    (T.ancestor_unique _ _ _ (T.ancestor_trans (g.map.image_descends w) hw) hy)
  exact he ▸ hw

end EndpointMap

namespace AbsoluteFullMap
variable {s h : Nat} (G : O.AbsoluteFullMap B s (s+h))

/-- Recover the familiar gap-indexed map on its absolute endpoint. -/
def asMap : O.FullExtensionMap B s h := by
  cases G with
  | mk k hk G =>
    have he : k = h := by omega
    subst k
    exact G

theorem asMap_image (x : Fin (O.width s)) :
    G.asMap.image x = G.image x := by
  cases G with
  | mk k hk G =>
    have he : k = h := by omega
    subst k
    rfl

theorem asMap_respects (f : O.ExtensionBlock B) (hf : G.Respects f) :
    (⟨s,h,G.asMap⟩ : O.ExtensionBlock B).Respects f := by
  intro x
  obtain ⟨y,hy⟩ := hf x
  exact ⟨y,by change T.Ancestor _ (O.enum (s+h) (G.asMap.image x)); rw [G.asMap_image]; exact hy⟩

end AbsoluteFullMap

private theorem castLevel_ancestor_left {s t u : Nat} (e : s = t)
    (x : Fin (O.width s)) (z : Fin (O.width u)) :
    T.Ancestor (O.enum t (O.castLevel e x)) (O.enum u z) ↔
      T.Ancestor (O.enum s x) (O.enum u z) := by
  subst t
  rfl

private theorem castLevel_ancestor_right {s t u : Nat} (e : t = u)
    (x : Fin (O.width s)) (z : Fin (O.width t)) :
    T.Ancestor (O.enum s x) (O.enum u (O.castLevel e z)) ↔
      T.Ancestor (O.enum s x) (O.enum t z) := by
  subst u
  rfl

namespace FullScheme

/-- Relative safe completion on a whole nonempty interval of ambient
blocks, with no restriction on the size of the prescribed domain.
Each prefix of the construction preserves the prescribed routes. -/
theorem relativeCompletion (f : O.FullScheme B) (a b : Nat) (hab : a ≤ b)
    {h : Nat} (F : O.EndpointMap (f.block a).source h) (hf : F.Boring B)
    (hend : (f.block a).source+h = f.levels b)
    (hr : ∀ j, a ≤ j → j ≤ b → F.RespectsBlock (f.block j)) :
    ∃ G : O.FullExtensionMap B (f.block a).source h,
      (∀ x z, F.endpoint x = some z → G.image x = z) ∧
      ∀ j, a ≤ j → j ≤ b →
        (⟨(f.block a).source,h,G⟩ : O.ExtensionBlock B).Respects (f.block j) := by
  let s := (f.block a).source
  have hprefix (j : Nat) (haj : a ≤ j) (hjb : j ≤ b) :
      ∃ G : O.AbsoluteFullMap B s (f.levels j),
        (∀ i, a ≤ i → i ≤ j → G.Respects (f.block i)) ∧
        ∀ x z, F.endpoint x = some z →
          T.Ancestor (O.enum (f.levels j) (G.image x)) (O.enum (s+h) z) := by
    induction j,haj using Nat.le_induction with
    | base =>
      let G := AbsoluteFullMap.ofBlock (f.block a)
      refine ⟨G, ?_, ?_⟩
      · intro i hai hia x
        have hi : i = a := by omega
        subst i
        exact ⟨x,T.ancestor_refl _⟩
      · intro x z hz
        exact EndpointMap.respectsBlock_traverse (hr a le_rfl hjb) hz x (F.descends x z hz)
    | succ j haj ih =>
      have hj : j < b := by omega
      obtain ⟨G,hG,hmatch⟩ := ih hj.le
      have hs : s ≤ f.levels j := (f.source_strict.monotone haj).trans (f.source_le_finish j)
      have ht : f.levels j < s+h := by
        change f.levels j < (f.block a).source+h
        rw [hend]
        exact f.levels_strict hj
      obtain ⟨q,hq⟩ := F.exists_basicChoice_preserving_endpoints hf (f.levels j) hs ht
      let C : O.AbsoluteFullMap B (f.levels j+1) (f.levels (j+1)) :=
        (AbsoluteFullMap.ofBlock (f.block (j+1))).reindexSource (f.consecutive j).symm
      have hC (w : Fin (O.width (f.levels j+1))) :
          C.image w = (f.block (j+1)).map.image (O.castLevel (f.consecutive j).symm w) :=
        (AbsoluteFullMap.reindexSource_image (AbsoluteFullMap.ofBlock (f.block (j+1)))
          (f.consecutive j).symm w).trans (AbsoluteFullMap.ofBlock_image _ _)
      let K : O.AbsoluteFullMap B s (f.levels (j+1)) := (G.compose (AbsoluteFullMap.ofBasic q)).compose C
      refine ⟨K, ?_, ?_⟩
      · intro i hai hij
        by_cases hi : i ≤ j
        · exact (G.compose (AbsoluteFullMap.ofBasic q)).respects_compose C _
            (G.respects_compose (AbsoluteFullMap.ofBasic q) _ (hG i hai hi))
        · have he : i = j+1 := by omega
          subst i
          intro x
          let y := O.castLevel (f.consecutive j).symm ((G.compose (AbsoluteFullMap.ofBasic q)).image x)
          refine ⟨y,?_⟩
          change T.Ancestor (O.enum (f.levels (j+1)) ((f.block (j+1)).map.image y))
            (O.enum (f.levels (j+1)) (K.image x))
          have hK : K.image x = (f.block (j+1)).map.image y := by
            change ((G.compose (AbsoluteFullMap.ofBasic q)).compose C).image x = _
            rw [AbsoluteFullMap.compose_image]
            change C.image ((G.compose (AbsoluteFullMap.ofBasic q)).image x) = _
            exact hC _
          rw [hK]
          exact T.ancestor_refl _
      · intro x z hz
        have he : O.ancestorIndex B (f.levels j) (s+h) ht.le z = G.image x :=
          O.ancestorIndex_unique B _ _ _ _ _ (hmatch x z hz)
        have hqpath : q.image (G.image x) =
            O.ancestorIndex B (f.levels j+1) (s+h) (by omega) z := by
          exact (congrArg q.image he).symm.trans (hq x z hz)
        have hy : T.Ancestor (O.enum (f.block (j+1)).source
            (O.castLevel (f.consecutive j).symm (q.image (G.image x)))) (O.enum (s+h) z) := by
          apply (castLevel_ancestor_left (f.consecutive j).symm _ _).2
          rw [hqpath]
          exact O.ancestorIndex_spec B _ _ _ _
        have hh := EndpointMap.respectsBlock_traverse (hr (j+1) (by omega) hjb) hz _ hy
        change T.Ancestor (O.enum (f.levels (j+1)) (K.image x)) (O.enum (s+h) z)
        change T.Ancestor (O.enum (f.levels (j+1)) (((G.compose (AbsoluteFullMap.ofBasic q)).compose C).image x)) _
        rw [AbsoluteFullMap.compose_image,AbsoluteFullMap.compose_image,AbsoluteFullMap.ofBasic_image]
        change T.Ancestor (O.enum (f.levels (j+1)) (C.image (q.image (G.image x)))) _
        exact (congrArg (O.enum (f.levels (j+1))) (hC (q.image (G.image x)))).symm ▸ hh
  obtain ⟨G,hG,hmatch⟩ := hprefix b hab le_rfl
  let K := G.reindexTarget hend.symm
  refine ⟨K.asMap,?_,?_⟩
  · intro x z hz
    rw [AbsoluteFullMap.asMap_image]
    have hK : T.Ancestor (O.enum (s+h) (K.image x)) (O.enum (s+h) z) := by
      change T.Ancestor (O.enum (s+h) ((G.reindexTarget hend.symm).image x)) _
      rw [AbsoluteFullMap.reindexTarget_image]
      exact (castLevel_ancestor_left hend.symm _ _).2 (hmatch x z hz)
    exact (O.enum (s+h)).injective (T.ancestor_unique _ _ _ hK (T.ancestor_refl _))
  · intro j haj hjb
    apply K.asMap_respects
    intro x
    obtain ⟨y,hy⟩ := hG j haj hjb x
    refine ⟨y,?_⟩
    change T.Ancestor _ (O.enum (s+h) ((G.reindexTarget hend.symm).image x))
    rw [AbsoluteFullMap.reindexTarget_image]
    exact (castLevel_ancestor_right hend.symm _ _).2 hy

end FullScheme
end OrderedForest
end BoringMilliken
