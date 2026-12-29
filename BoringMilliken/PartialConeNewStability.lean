import BoringMilliken.PartialConeCoverage

/-! # Newly stabilized tuples

The reverse coverage of the vector is applied to every extension in the
actual protected strong product, not just the extensions used to define
the vector.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 2500000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

private theorem apply_heq {α β β' : Type} (hb : β = β') {f : α → β} {g : α → β'}
    (h : HEq f g) (x : α) : HEq (f x) (g x) := by
  cases hb
  cases h
  rfl

private theorem ancestor_transport {s t s' t' : Nat} (hs : s = s') (ht : t = t')
    (p : Fin (O.width s)) (q : Fin (O.width t))
    (p' : Fin (O.width s')) (q' : Fin (O.width t'))
    (hp : HEq p p') (hq : HEq q q') :
    T.Ancestor (O.enum s p) (O.enum t q) ↔ T.Ancestor (O.enum s' p') (O.enum t' q') := by
  cases hs
  cases ht
  cases hp
  cases hq
  rfl

private theorem carrier_transport (G : ∀ i, StrongSubtree (T i))
    {s t : Nat} (h : s = t) (p : Fin (O.width s)) (q : Fin (O.width t)) (hp : HEq p q) :
    (O.enum s p).2.1 ∈ (G (O.enum s p).1).carrier ↔
      (O.enum t q).2.1 ∈ (G (O.enum t q).1).carrier := by
  cases h
  cases hp
  rfl

private theorem component_transport {s t : Nat} (h : s = t)
    (p : Fin (O.width s)) (q : Fin (O.width t)) (hp : HEq p q) :
    (O.enum s p).1 = (O.enum t q).1 := by
  cases h
  cases hp
  rfl

private theorem default_transport {E E' : LevelEvolution} (h : E = E')
    (p : Fin (E.width 0)) (q : Fin (E'.width 0)) (hp : HEq p q)
    (k : Nat) : HEq (E.defaultPath p k) (E'.defaultPath q k) := by
  cases h
  cases hp
  rfl

private theorem default_offset {E : LevelEvolution} (p : Fin (E.width 0))
    {s t : Nat} (h : s = t) :
    HEq (E.defaultPath p s) (E.defaultPath p t) := by
  cases h
  rfl

/-- Each boring extension in the actual refinement with a distinguished
default path is covered by the original vector at the corresponding
selected cone level. -/
theorem partialConeRefinement_selected_vector_coverage
    (orig : O.BoringProductTuple B n)
    (hbase : ∀ j, (orig.1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (k : Nat) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    let E := O.strongEvolution B G levs hG hlevs
    let roots := O.strongRootToAmbient G levs hG B hlevs
    let x := O.boringProductRootEquiv B n orig
    let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x
    ∀ y : E.BoringRootTuple (n + k),
      RootTuple.Extends E (O.strongEvolutionParentEdges B G levs hG hlevs) xS.1 y.1 →
      y.1 (roots.symm (O.rootIndexEquiv.symm c)) =
        (E.tail n).defaultPath (xS.1 (roots.symm (O.rootIndexEquiv.symm c))) k →
      ∃ v : M.ordered.BoringProductTuple M.boringSystem (levels k),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) ∧
        RootTuple.castBoringLevel (ProtectedInitialLevels.levels_tail n levels k)
          (O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring (n + k) y) =
        RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
          x (O.partialConeRootIndices c n base) (x.1 (O.rootIndexEquiv.symm c))
          (O.partialCone_lex_first_left B c n base orig hfirst) (levels k)
          (M.boringProductEquiv (levels k) v) := by
  let H := O.toLevelEvolution B
  let D := O.shiftedEdges B n
  let free := O.partialConeRootIndices c n base
  let F := D.rootSetFreeCones free
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let DE := O.strongEvolutionParentEdges B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let x := O.boringProductRootEquiv B n orig
  let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x
  let a := O.rootIndexEquiv.symm c
  let aS := roots.symm a
  let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
  let h0 : levs n = n + levels 0 := by simpa using ProtectedInitialLevels.levels_tail n levels 0
  let hk : levs (n + k) = n + levels k := ProtectedInitialLevels.levels_tail n levels k
  dsimp only
  intro y hxy hdefault
  let yA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring (n + k) y
  let z := RootTuple.castBoringLevel hk yA
  let htup := O.boringConeRefinementTuple_ambient B n F M S levels hs hl hS x.1
  have hxpoint (b : Fin (H.width 0)) :
      HEq ((O.selectedSublevel G levs n).index (xS.1 (roots.symm b))) (P.node (x.1 b) (levels 0)) :=
    apply_heq (congrArg (fun l => Fin (O.width l)) h0) htup b
  have hypoint (b : Fin (H.width 0)) :
      HEq ((O.selectedSublevel G levs (n + k)).index (y.1 (roots.symm b))) (z.1 b) :=
    (RootTuple.castLevel_apply_heq hk yA.1 b).symm
  have hprefix : RootTuple.Extends H (O.parentEdges B) x.1 z.1 := by
    obtain ⟨Q, hQ, _⟩ := y.2
    intro b
    let r := roots.symm b
    have hstart : Q.node r n = xS.1 r := by
      have hh := DE.root_segment Q r n k
      rw [hQ r, hxy r] at hh
      exact hh.symm
    have ha := O.strongEvolution_path_ancestor B G levs hG hlevs Q r n (n + k) (by omega)
    rw [hstart, hQ r] at ha
    have ha' := (O.ancestor_transport h0 hk _ _ _ _ (hxpoint b) (hypoint b)).1 ha
    have hr := D.root_node P (x.1 b) (levels 0)
    have hanc := O.shifted_root_ancestor B n (levels 0) (P.node (x.1 b) (levels 0))
    rw [hr] at hanc
    exact O.shifted_root_eq_of_ancestor B n (levels k) (x.1 b) (z.1 b)
      (T.ancestor_trans hanc ha')
  have hselected : ∀ b, (O.enum (n + levels k) (z.1 b)).2.1 ∈
        (G (O.enum (n + levels k) (z.1 b)).1).carrier := by
    intro b
    let p := (O.selectedSublevel G levs (n + k)).index (y.1 (roots.symm b))
    have hm : p ∈ O.selectedNodes G levs (n + k) :=
      (OrderedSublevel.mem_range_ofFinset (O.selectedNodes G levs (n + k)) p).1 ⟨_, rfl⟩
    exact (O.carrier_transport G hk p (z.1 b) (hypoint b)).1
      ((O.selectedNodes_mem G levs (n + k) p).1 hm)
  have hleft : ∀ r : Fin (F.width 0), x.1 a < (F.index 0).index r := by
    intro r
    exact O.partialCone_lex_first_left B c n base orig hfirst _ (D.rootSetIndex_root free 0 r)
  have hp := O.boringConeRefinementRootPaths_left_default_original B n F M S levels hs hl hS (x.1 a) hleft
  have hrootcomp : (O.enum (levs n) ((O.selectedSublevel G levs n).index (xS.1 aS))).1 = c := by
    have he := O.component_transport h0 _ _ (hxpoint a)
    have hr := D.root_node P (x.1 a) (levels 0)
    have ha := O.shifted_root_ancestor B n (levels 0) (P.node (x.1 a) (levels 0))
    rw [hr] at ha
    exact he.trans (ha.1.symm.trans (O.boringProductRootEquiv_component_label B n orig c))
  have hd := O.partialConeRefinement_all_default_paths B c n base S levels hs hl hS hfirst n
    (xS.1 aS) hrootcomp k
  have hy : HEq (z.1 a)
      ((H.tail (levs n)).defaultPath ((O.selectedSublevel G levs n).index (xS.1 aS))
        (strongOffset levs n k)) := by
    have he := (hypoint a).symm
    change HEq (z.1 a) ((O.selectedSublevel G levs (n + k)).index (y.1 aS)) at he
    rw [hdefault] at he
    exact he.trans hd
  let off := strongOffset levs n k
  have hsys : (H.tail n).tail (levels 0) = H.tail (levs n) :=
    (H.tail_tail n (levels 0)).trans (congrArg H.tail h0.symm)
  have hstart : HEq ((H.tail n).defaultPath (x.1 a) (levels 0))
      ((O.selectedSublevel G levs n).index (xS.1 aS)) :=
    (heq_of_eq hp.symm).trans (hxpoint a).symm
  have hseg := default_transport hsys _ _ hstart off
  have hadd := (H.tail n).defaultPath_add (x.1 a) (levels 0) off
  have hoff : levels 0 + off = levels k := by
    have h := strongOffset_level levs hlevs n k
    change levs n + off = levs (n + k) at h
    rw [h0, hk] at h
    omega
  have hzdefault : z.1 a = (H.tail n).defaultPath (x.1 a) (levels k) :=
    eq_of_heq (hy.trans (hseg.symm.trans ((heq_of_eq hadd.symm).trans (default_offset _ hoff))))
  exact O.partialConeRefinement_ambient_vector_coverage B c n base S levels hs hl hS orig hbase hfirst
    k z hprefix hzdefault hselected

/-- The root image of one aligned prefix is stable in the refined product. -/
def PartialConeNewStability {κ : Type u}
    (orig : O.BoringProductTuple B n)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ) : Prop :=
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS
    (O.boringProductRootEquiv B n orig)
  E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
    (roots.symm (O.rootIndexEquiv.symm c))
    (O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring
      (O.productColourToRoots B colour)) n xS

/-- Homogeneity of one vector coordinate makes that newly processed tuple
stable, with no prior ambient stability assumption. -/
theorem partialConeRefinement_stable_of_vector {κ : Type u}
    (orig : O.BoringProductTuple B n)
    (hbase : ∀ j, (orig.1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ) (value : κ)
    (hcol : let M := O.partialConeModel B c n base
      ∀ k (v : M.ordered.BoringProductTuple M.boringSystem (levels k)),
        (∀ j, (v.1 j).1 ∈ (S j).carrier) →
        let x := O.boringProductRootEquiv B n orig
        let z := RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
          x (O.partialConeRootIndices c n base) (x.1 (O.rootIndexEquiv.symm c))
          (O.partialCone_lex_first_left B c n base orig hfirst) (levels k)
          (M.boringProductEquiv (levels k) v)
        colour (n + levels k) ((O.boringProductRootEquiv B (n + levels k)).symm z) = value) :
    O.PartialConeNewStability B c n base S levels hs hl hS orig colour := by
  let H := O.toLevelEvolution B
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let DE := O.strongEvolutionParentEdges B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let aS := roots.symm (O.rootIndexEquiv.symm c)
  let x := O.boringProductRootEquiv B n orig
  let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x
  let χ := O.productColourToRoots B colour
  let χS := O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring χ
  have hc : ∀ k (y : E.BoringRootTuple (n + k)),
      RootTuple.Extends E DE xS.1 y.1 →
      y.1 aS = (E.tail n).defaultPath (xS.1 aS) k →
      χS (n + k) y = value := by
    intro k y hxy hdef
    obtain ⟨v, hv, hcoverage⟩ :=
      O.partialConeRefinement_selected_vector_coverage B c n base S levels hs hl hS orig hbase hfirst k y hxy hdef
    let yA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring (n + k) y
    have hcast := RootTuple.colour_cast H χ (ProtectedInitialLevels.levels_tail n levels k) yA
    change χ (n + levels k) (RootTuple.castBoringLevel (ProtectedInitialLevels.levels_tail n levels k) yA) =
      χS (n + k) y at hcast
    rw [hcoverage] at hcast
    exact hcast.symm.trans (hcol k v hv)
  have hc0 : χS n xS = value :=
    hc 0 xS (fun _ => rfl) (by rfl)
  intro k y hxy hdef
  exact (hc k y hxy hdef).trans hc0.symm

omit S levels hs hl hS in
/-- One complete aligned-prefix stage of stabilization. It preserves all
prior stability requirements and makes every processed tuple stable in
the very same protected boring strong product. -/
theorem partialCone_aligned_vector_stabilizes {ι : Type u} {κ : Type v}
    [Fintype ι] [Fintype κ]
    (bases : ι → O.BoringProductTuple B n)
    (hbase : ∀ i j, ((bases i).1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (colour : (k : Nat) → O.BoringProductTuple B k → κ)
    (hstrong : ProductStrongStatement d (ι → κ)) :
    ∃ (levels : Nat → Nat) (hl : StrictMono levels)
      (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
      (hs : ∀ i, (S i).levels = levels)
      (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
        (O.partialConeModel B c n base).boringSystem S levels hs hl),
      let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
      let M := O.partialConeModel B c n base
      let G := O.boringConeRefinement B n F M S levels hs hl hS
      let hg := O.boringConeRefinement_levels B n F M S levels hs hl hS
      O.BoringStrongProduct B G (ProtectedInitialLevels.levels n levels) hg
        (ProtectedInitialLevels.levels_strictMono n levels hl) ∧
      (∀ i, r n (G i) = r n (identityStrongSubtree (T i))) ∧
      O.PartialConePriorStability B c n base S levels hs hl hS (O.productColourToRoots B colour) ∧
      ∀ i, O.PartialConeNewStability B c n base S levels hs hl hS (bases i) colour := by
  obtain ⟨levels, hl, S, hs, hS, value, hcol, hbor, hprefix, hprior⟩ :=
    O.partialCone_aligned_vector_preserving_stability B c n base bases hbase hfirst colour hstrong
  refine ⟨levels, hl, S, hs, hS, hbor, hprefix, hprior, ?_⟩
  intro i
  exact O.partialConeRefinement_stable_of_vector B c n base S levels hs hl hS (bases i)
    (hbase i) hfirst colour (value i) (fun k v hv => hcol k v hv i)

end OrderedForest
end BoringMilliken
