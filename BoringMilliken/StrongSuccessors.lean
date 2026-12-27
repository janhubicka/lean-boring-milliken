import BoringMilliken.StrongBoundary
import BoringMilliken.SafetyTransport

/-! # Actual selected successors and induced ordered safety

A synchronized family of Milliken strong subtrees has exactly one selected
descendant above each ambient immediate child. This file constructs the
resulting bijection, verifies that it preserves the given local child order,
and transports ordered safety to the actual selected descendants. Assuming
the subtree's boundary endpoint map is boring, the transported predicate is
equivalent to the boringness of the long paths between the selected levels.
The full infinite refinement and projection constructions remain separate.
-/


namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- Endpoint maps preserve the relative order of their domains. -/
theorem EndpointMap.endpoint_order {s h : Nat} (F : O.EndpointMap s h) (B : O.BoringSystem)
    (a b : Fin (O.width s)) (z w : Fin (O.width (s + h)))
    (hz : F.endpoint a = some z) (hw : F.endpoint b = some w) (hab : a < b) : z < w := by
  have hp := (F.paths B).node_order hab h
  rw [F.paths_agree B a z hz, F.paths_agree B b w hw] at hp
  change z < w at hp
  exact hp

/-- Above the same immediate child, the next selected strong-subtree level
contains at most one node. -/
theorem selected_descendant_unique
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n t : Nat) (ht : t = levels (n + 1))
    (p : T.Level (levels n)) (hp : p.2.1 ∈ (S p.1).carrier) (v : T.ChildAt p)
    (q r : T.Level t) (hq : T.Ancestor (T.nextNode p v) q)
    (hr : T.Ancestor (T.nextNode p v) r)
    (hqs : q.2.1 ∈ (S q.1).carrier) (hrs : r.2.1 ∈ (S r.1).carrier) : q = r := by
  rcases p with ⟨i, ⟨p, hpLevel⟩⟩
  rcases q with ⟨j, ⟨q, hqLevel⟩⟩
  rcases r with ⟨k, ⟨r, hrLevel⟩⟩
  rcases hq with ⟨hij, hqle⟩
  rcases hr with ⟨hik, hrle⟩
  cases hij
  cases hik
  have hpLevel' : (T i).level p = (S i).levels n := hpLevel.trans (congrFun (hs i) n).symm
  have hqLevel' : (T i).level q = (S i).levels (n + 1) :=
    (hqLevel.trans ht).trans (congrFun (hs i) (n + 1)).symm
  have hrLevel' : (T i).level r = (S i).levels (n + 1) :=
    (hrLevel.trans ht).trans (congrFun (hs i) (n + 1)).symm
  obtain ⟨z, _, hu⟩ := (S i).successor_unique n p hp hpLevel' v.1 v.2
  have he : q = r := (hu q ⟨hqs, hqLevel', hqle⟩).trans (hu r ⟨hrs, hrLevel', hrle⟩).symm
  subst r
  rfl

/-- The boundary map selects the unique selected descendant of its input. -/
theorem strongBoundaryMap_unique (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (y : Fin (O.width (levels n + 1))) (z w : Fin (O.width ((levels n + 1) + h)))
    (hz : (O.strongBoundaryMap B S levels hs n h hh).endpoint y = some z)
    (hw : T.Ancestor (O.enum (levels n + 1) y) (O.enum ((levels n + 1) + h) w))
    (hws : (O.enum ((levels n + 1) + h) w).2.1 ∈
      (S (O.enum ((levels n + 1) + h) w).1).carrier) : w = z := by
  have ha : (O.strongBoundaryMap B S levels hs n h hh).active y := by
    intro hn
    rw [hz] at hn
    cases hn
  have hy := (O.strongBoundaryMap_active B S levels hs n h hh y).1 ha
  obtain ⟨i, v, rfl⟩ := hy
  have htarget := O.target_node B (levels n) ((O.selectedSublevel S levels n).index i) v
  change O.enum (levels n + 1)
    (((O.toLevelEvolution B).tail (levels n)).target 0
      ((O.selectedSublevel S levels n).index i) v) =
        T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v at htarget
  apply (O.enum _).injective
  apply selected_descendant_unique S levels hs n _ hh
    (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
    (O.selectedSublevel_mem S levels n i) v
  · rw [← htarget]
    exact hw
  · rw [← htarget]
    exact (O.strongBoundaryMap B S levels hs n h hh).descends _ z hz
  · exact hws
  · exact O.strongBoundaryMap_selected B S levels hs n h hh _ z hz

theorem strongBoundaryMap_has_value (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    ∃ z, (O.strongBoundaryMap B S levels hs n h hh).endpoint
      (((O.toLevelEvolution B).tail (levels n)).target 0
        ((O.selectedSublevel S levels n).index i) v) = some z := by
  let y := ((O.toLevelEvolution B).tail (levels n)).target 0
    ((O.selectedSublevel S levels n).index i) v
  have ha := (O.strongBoundaryMap_active B S levels hs n h hh y).2 ⟨i, v, rfl⟩
  cases he : (O.strongBoundaryMap B S levels hs n h hh).endpoint y with
  | none => exact False.elim (ha he)
  | some z => exact ⟨z, rfl⟩

/-- The index of the actual selected successor above an ambient child. -/
noncomputable def strongChildIndex (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    Fin (O.width ((levels n + 1) + h)) :=
  Classical.choose (O.strongBoundaryMap_has_value B S levels hs n h hh i v)

theorem strongChildIndex_spec (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    (O.strongBoundaryMap B S levels hs n h hh).endpoint
      (((O.toLevelEvolution B).tail (levels n)).target 0
        ((O.selectedSublevel S levels n).index i) v) =
      some (O.strongChildIndex B S levels hs n h hh i v) :=
  Classical.choose_spec (O.strongBoundaryMap_has_value B S levels hs n h hh i v)

theorem strongChildIndex_selected (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    (O.enum ((levels n + 1) + h) (O.strongChildIndex B S levels hs n h hh i v)).2.1 ∈
      (S (O.enum ((levels n + 1) + h) (O.strongChildIndex B S levels hs n h hh i v)).1).carrier :=
  O.strongBoundaryMap_selected B S levels hs n h hh _ _ (O.strongChildIndex_spec B S levels hs n h hh i v)

theorem strongChildIndex_extends (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    T.Ancestor (T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v)
      (O.enum ((levels n + 1) + h) (O.strongChildIndex B S levels hs n h hh i v)) := by
  have htarget := O.target_node B (levels n) ((O.selectedSublevel S levels n).index i) v
  change O.enum (levels n + 1)
    (((O.toLevelEvolution B).tail (levels n)).target 0
      ((O.selectedSublevel S levels n).index i) v) =
        T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v at htarget
  rw [← htarget]
  exact (O.strongBoundaryMap B S levels hs n h hh).descends _ _
    (O.strongChildIndex_spec B S levels hs n h hh i v)

theorem strongChildIndex_unique (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i))
    (w : Fin (O.width ((levels n + 1) + h)))
    (hw : T.Ancestor (T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v)
      (O.enum ((levels n + 1) + h) w))
    (hws : (O.enum ((levels n + 1) + h) w).2.1 ∈
      (S (O.enum ((levels n + 1) + h) w).1).carrier) :
    w = O.strongChildIndex B S levels hs n h hh i v := by
  have htarget := O.target_node B (levels n) ((O.selectedSublevel S levels n).index i) v
  change O.enum (levels n + 1)
    (((O.toLevelEvolution B).tail (levels n)).target 0
      ((O.selectedSublevel S levels n).index i) v) =
        T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v at htarget
  apply O.strongBoundaryMap_unique B S levels hs n h hh _ _ w
    (O.strongChildIndex_spec B S levels hs n h hh i v)
  · rw [htarget]
    exact hw
  · exact hws

/-- The selected successor is geometric and does not depend on the supplied
boring-successor operation. -/
theorem strongChildIndex_independent (B C : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    O.strongChildIndex B S levels hs n h hh i v = O.strongChildIndex C S levels hs n h hh i v :=
  O.strongChildIndex_unique C S levels hs n h hh i v _
    (O.strongChildIndex_extends B S levels hs n h hh i v)
    (O.strongChildIndex_selected B S levels hs n h hh i v)

theorem strongChildIndex_injective (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card) :
    Function.Injective (O.strongChildIndex B S levels hs n h hh i) := by
  intro a b hab
  have ha := O.strongChildIndex_extends B S levels hs n h hh i a
  have hb := O.strongChildIndex_extends B S levels hs n h hh i b
  rw [← hab] at hb
  have hn := T.ancestor_unique _ _ _ ha hb
  apply O.target_child_injective B (levels n) ((O.selectedSublevel S levels n).index i) a b
  apply (O.enum (levels n + 1)).injective
  rw [O.target_node B, O.target_node B]
  exact hn

/-- Every selected descendant above the source is reached by an ambient
child. -/
theorem strongChildIndex_surjective (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (z : Fin (O.width ((levels n + 1) + h)))
    (hz : T.Ancestor (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
      (O.enum ((levels n + 1) + h) z))
    (hzs : (O.enum ((levels n + 1) + h) z).2.1 ∈
      (S (O.enum ((levels n + 1) + h) z).1).carrier) :
    ∃ v : O.Child (levels n) ((O.selectedSublevel S levels n).index i),
      O.strongChildIndex B S levels hs n h hh i v = z := by
  let e := O.selectedSublevel S levels n
  let y := (O.shiftedEdges B (levels n + 1)).root h z
  let parent := (O.parentEdges B).parent (levels n) y
  have hy : T.Ancestor (O.enum (levels n + 1) y) (O.enum ((levels n + 1) + h) z) :=
    O.shifted_root_ancestor B (levels n + 1) h z
  have hpy : T.Ancestor (O.enum (levels n) parent) (O.enum (levels n + 1) y) := by
    exact O.shifted_parent_ancestor B (levels n) 0 y
  have hp : parent = e.index i := by
    apply (O.enum (levels n)).injective
    exact T.ancestor_unique _ _ _ (T.ancestor_trans hpy hy) hz
  let v : O.Child (levels n) (e.index i) := hp ▸ (O.parentEdges B).child (levels n) y
  have htarget : ((O.toLevelEvolution B).tail (levels n)).target 0 (e.index i) v = y := by
    have hpair : (⟨e.index i, v⟩ : Σ x : Fin (O.width (levels n)), O.Child (levels n) x) =
        ⟨parent, (O.parentEdges B).child (levels n) y⟩ := by
      apply Sigma.ext hp.symm
      exact eqRec_heq hp _
    change O.stageEquiv (levels n) ⟨e.index i, v⟩ = y
    rw [hpair]
    exact (O.parentEdges B).target_eq (levels n) y
  refine ⟨v, ?_⟩
  symm
  apply O.strongChildIndex_unique B S levels hs n h hh i v z _ hzs
  have hforest := O.target_node B (levels n) (e.index i) v
  change O.enum (levels n + 1)
    (((O.toLevelEvolution B).tail (levels n)).target 0 (e.index i) v) =
      T.nextNode (O.enum (levels n) (e.index i)) v at hforest
  rw [← hforest, htarget]
  exact hy

/-- The actual selected descendants of a source node on the next common
strong-subtree level. -/
abbrev StrongChildren (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (n h : Nat) (i : Fin (O.selectedNodes S levels n).card) :=
  {z : Fin (O.width ((levels n + 1) + h)) //
    T.Ancestor (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
      (O.enum ((levels n + 1) + h) z) ∧
    (O.enum ((levels n + 1) + h) z).2.1 ∈
      (S (O.enum ((levels n + 1) + h) z).1).carrier}

noncomputable def strongChildNode (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    O.StrongChildren S levels n h i :=
  ⟨O.strongChildIndex B S levels hs n h hh i v,
    T.ancestor_trans (T.ancestor_next _ v) (O.strongChildIndex_extends B S levels hs n h hh i v),
    O.strongChildIndex_selected B S levels hs n h hh i v⟩

theorem strongChildNode_bijective (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card) :
    Function.Bijective (O.strongChildNode B S levels hs n h hh i) := by
  constructor
  · intro a b hab
    apply O.strongChildIndex_injective B S levels hs n h hh i
    exact congrArg Subtype.val hab
  · rintro ⟨z, hz, hzs⟩
    obtain ⟨v, hv⟩ := O.strongChildIndex_surjective B S levels hs n h hh i z hz hzs
    exact ⟨v, Subtype.ext hv⟩

/-- The strong-subtree successor correspondence as an equivalence. -/
noncomputable def strongChildEquiv (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card) :
    O.Child (levels n) ((O.selectedSublevel S levels n).index i) ≃
      O.StrongChildren S levels n h i :=
  Equiv.ofBijective (O.strongChildNode B S levels hs n h hh i)
    (O.strongChildNode_bijective B S levels hs n h hh i)

theorem strongChildIndex_order (orders : T.LocalChildOrders)
    (B : (T.ordered orders).BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin ((T.ordered orders).selectedNodes S levels n).card)
    (a b : (T.ordered orders).Child (levels n)
      (((T.ordered orders).selectedSublevel S levels n).index i))
    (hab : @LT.lt _ (orders ((T.ordered orders).enum (levels n)
      (((T.ordered orders).selectedSublevel S levels n).index i))).toLT a b) :
    (T.ordered orders).strongChildIndex B S levels hs n h hh i a <
      (T.ordered orders).strongChildIndex B S levels hs n h hh i b := by
  let O := T.ordered orders
  let e := O.selectedSublevel S levels n
  let E := (O.toLevelEvolution B).tail (levels n)
  have hab' : E.target 0 (e.index i) a < E.target 0 (e.index i) b := by
    change (O.enum (levels n + 1)).symm (T.nextNode (O.enum (levels n) (e.index i)) a) <
      (O.enum (levels n + 1)).symm (T.nextNode (O.enum (levels n) (e.index i)) b)
    exact T.ordered_child_order orders (levels n) (e.index i) a b hab
  exact EndpointMap.endpoint_order O (O.strongBoundaryMap B S levels hs n h hh) B _ _ _ _
    (O.strongChildIndex_spec B S levels hs n h hh i a)
    (O.strongChildIndex_spec B S levels hs n h hh i b) hab'

/-- With the inherited lexicographic order, the strong-subtree successor
correspondence is an order isomorphism. -/
noncomputable def strongChildOrderIso (orders : T.LocalChildOrders)
    (B : (T.ordered orders).BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin ((T.ordered orders).selectedNodes S levels n).card) :
    letI : LinearOrder ((T.ordered orders).Child (levels n)
      (((T.ordered orders).selectedSublevel S levels n).index i)) :=
        orders ((T.ordered orders).enum (levels n) (((T.ordered orders).selectedSublevel S levels n).index i))
    letI : LE ((T.ordered orders).Child (levels n)
      (((T.ordered orders).selectedSublevel S levels n).index i)) :=
        (orders ((T.ordered orders).enum (levels n) (((T.ordered orders).selectedSublevel S levels n).index i))).toLE
    (T.ordered orders).Child (levels n) (((T.ordered orders).selectedSublevel S levels n).index i) ≃o
      (T.ordered orders).StrongChildren S levels n h i := by
  let O := T.ordered orders
  letI : LinearOrder (O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :=
    orders (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
  letI : Preorder (O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :=
    (orders (O.enum (levels n) ((O.selectedSublevel S levels n).index i))).toPreorder
  letI : LE (O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :=
    (orders (O.enum (levels n) ((O.selectedSublevel S levels n).index i))).toLE
  letI : LT (O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :=
    (orders (O.enum (levels n) ((O.selectedSublevel S levels n).index i))).toLT
  let f := O.strongChildEquiv B S levels hs n h hh i
  have hmono : StrictMono f := by
    intro a b hab
    change O.strongChildIndex B S levels hs n h hh i a < O.strongChildIndex B S levels hs n h hh i b
    exact strongChildIndex_order orders B S levels hs n h hh i a b hab
  exact { toEquiv := f, map_rel_iff' := hmono.le_iff_le }

end OrderedForest
end BoringMilliken


namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T)

noncomputable def strongChildPullback (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (f : Prescription (fun i => O.StrongChildren S levels n h i)) :
    Prescription (fun i => O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :=
  Prescription.mapChildren (fun i => (O.strongChildEquiv B S levels hs n h hh i).symm) f

/-- Ordered safety on the actual selected descendants, obtained by
transporting the first-edge system across the successor correspondence. -/
noncomputable def strongChildSafety (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1)) :
    OrderedSafety (fun i => O.StrongChildren S levels n h i) :=
  (((O.toLevelEvolution B).tail (levels n)).gapSafety (O.selectedSublevel S levels n)).transport
    (fun i => O.strongChildEquiv B S levels hs n h hh i)

theorem strongChildSafety_boring_iff (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (f : Prescription (fun i => O.StrongChildren S levels n h i)) :
    (O.strongChildSafety B S levels hs n h hh).boring f ↔
      (((O.toLevelEvolution B).tail (levels n)).safety 0).boring
        ((O.strongChildPullback B S levels hs n h hh f).liftSublevel
          (O.selectedSublevel S levels n)) := by
  exact ((O.toLevelEvolution B).tail (levels n)).gapSafety_boring _ _

/-- The grafted long path ends at the prescribed actual selected successor. -/
theorem strongGraft_endpoint (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (R : (((O.toLevelEvolution B).tail (levels n)).afterFirst).PathFamily)
    (hpaths : ∀ (i : Fin (O.selectedNodes S levels n).card)
      (v : ((O.toLevelEvolution B).tail (levels n)).child 0
        ((O.selectedSublevel S levels n).index i)) (k : Nat), k ≤ h →
      HEq (R.node (((O.toLevelEvolution B).tail (levels n)).target 0
        ((O.selectedSublevel S levels n).index i) v) k)
        (((O.strongBoundaryMap B S levels hs n h hh).paths B).node
          (((O.toLevelEvolution B).tail (levels n)).target 0
            ((O.selectedSublevel S levels n).index i) v) k))
    (f : Prescription (fun i => O.StrongChildren S levels n h i))
    (i : Fin (O.selectedNodes S levels n).card) (z : O.StrongChildren S levels n h i)
    (hf : f i = some z) :
    let E := (O.toLevelEvolution B).tail (levels n)
    let e := O.selectedSublevel S levels n
    let a := (O.strongChildPullback B S levels hs n h hh f).liftSublevel e
    let c := fun x => (E.safety 0).completedChild a x
    HEq ((E.graft c R).node (e.index i) (h + 1)) z.1 := by
  let E := (O.toLevelEvolution B).tail (levels n)
  let e := O.selectedSublevel S levels n
  let F := O.strongBoundaryMap B S levels hs n h hh
  let g := O.strongChildPullback B S levels hs n h hh f
  let a := g.liftSublevel e
  let c := fun x => (E.safety 0).completedChild a x
  let v := (O.strongChildEquiv B S levels hs n h hh i).symm z
  have hg : g i = some v := by simp [g, strongChildPullback, Prescription.mapChildren, hf, v]
  have ha : a (e.index i) = some v := by simpa [a] using hg
  have hc : c (e.index i) = v := (E.safety 0).completedChild_agrees a (e.index i) v ha
  have hindex : O.strongChildIndex B S levels hs n h hh i v = z.1 := by
    have he := (O.strongChildEquiv B S levels hs n h hh i).apply_symm_apply z
    exact congrArg Subtype.val he
  have hF : F.endpoint (E.target 0 (e.index i) v) = some z.1 := by
    have ht := O.strongChildIndex_spec B S levels hs n h hh i v
    simpa [F, E, e, hindex] using ht
  have hr := hpaths i v h (Nat.le_refl h)
  have hend := F.paths_agree B _ z.1 hF
  change HEq (R.node (E.target 0 (e.index i) (c (e.index i))) h) z.1
  rw [hc]
  exact HEq.trans hr (heq_of_eq hend)

/-- A boring boundary gap induces ordered safety on actual selected
successors. The witnessing long maps are boring exactly for the transported
prescriptions and have precisely their prescribed selected endpoints. -/
theorem strongChildSafety_gap_exists (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (hboring : (O.strongBoundaryMap B S levels hs n h hh).Boring B) :
    let E := (O.toLevelEvolution B).tail (levels n)
    let e := O.selectedSublevel S levels n
    ∃ R : E.afterFirst.PathFamily, R.Boring (fun _ => True) h ∧
      (∀ f : Prescription (fun i => O.StrongChildren S levels n h i),
        let a := (O.strongChildPullback B S levels hs n h hh f).liftSublevel e
        let c := fun x => (E.safety 0).completedChild a x
        ((E.graft c R).Boring (fun x => a x ≠ none) (h + 1) ↔
          (O.strongChildSafety B S levels hs n h hh).boring f) ∧
        (∀ i z, f i = some z → HEq ((E.graft c R).node (e.index i) (h + 1)) z.1)) := by
  obtain ⟨R, hR, hpaths, hequiv⟩ := O.strongSubtree_gap_exists B S levels hs n h hh hboring
  refine ⟨R, hR, ?_⟩
  intro f
  constructor
  · exact hequiv (O.strongChildPullback B S levels hs n h hh f)
  · intro i z hf
    exact O.strongGraft_endpoint B S levels hs n h hh R hpaths f i z hf

end OrderedForest
end BoringMilliken
