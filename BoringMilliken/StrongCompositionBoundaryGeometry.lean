import BoringMilliken.StrongProductComposition
import BoringMilliken.SelectedForestSafety
import BoringMilliken.StrongBoundaryComposition

/-! # Geometry of composed strong boundaries -/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
  (hs : ∀ i, (S i).levels = L) (hL : StrictMono L)

local notation "A" => O.selectedStrongOrdered B S L hs hL
local notation "D" => O.selectedStrongBoringSystem B S L hs hL
local notation "E" => O.strongEvolution B S L hs hL

/-- At every selected level, composite-carrier membership agrees exactly
with membership in the second strong tree in the actual selected forest. -/
theorem composeStrong_mem_iff
    (Q : ∀ i, StrongSubtree ((T.selectedStrongForest S) i)) (m : Nat)
    (a : Fin ((A).width m)) :
    let p := O.enum (L m) ((O.selectedSublevel S L m).index a)
    let q := (A).enum m a
    p.2.1 ∈ (StrongComposition.compose (S p.1) (Q p.1)).carrier ↔
      q.2.1 ∈ (Q q.1).carrier := by
  dsimp only
  rw [← O.selectedStrongEnum_ambient S L hs m a]
  change ((T.selectedStrongLevelEquiv S L hs m ((A).enum m a)).1).2.1 ∈
    (StrongComposition.compose (S ((T.selectedStrongLevelEquiv S L hs m ((A).enum m a)).1).1)
      (Q ((T.selectedStrongLevelEquiv S L hs m ((A).enum m a)).1).1)).carrier ↔ _
  generalize he : (A).enum m a = z
  rcases z with ⟨i, x⟩
  change StrongComposition.value (S i) x.1 ∈
    (StrongComposition.compose (S i) (Q i)).carrier ↔ x.1 ∈ (Q i).carrier
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (StrongComposition.value_injective (S i) hyx) ▸ hy
  · intro hx
    exact ⟨x.1, hx, rfl⟩

/-- Read a path family of the actual selected forest using the original
selected evolution's edge labels. -/
noncomputable def selectedStrongUnlabelPaths (s : Nat)
    (P : (((A).toLevelEvolution D).tail s).PathFamily) : ((E).tail s).PathFamily := by
  let C := fun k i => (A).Child k i
  let e := fun k i => O.selectedForestChildEquiv B S L hs hL k i
  have he : ((A).toLevelEvolution D).tail s =
      ((E).tail s).relabel (fun k i => C (s + k) i) (fun k i => e (s + k) i) :=
    congrArg (fun G : LevelEvolution => G.tail s)
      (O.selectedStrongEvolution_eq_relabel B S L hs hL)
  let P' : (((E).tail s).relabel (fun k i => C (s + k) i)
    (fun k i => e (s + k) i)).PathFamily := he ▸ P
  exact P'.unlabel ((E).tail s) _ _

/-- Relabelling does not move any node of the path family. -/
theorem selectedStrongUnlabelPaths_node (s : Nat)
    (P : (((A).toLevelEvolution D).tail s).PathFamily)
    (a : Fin (((E).tail s).width 0)) (k : Nat) :
    (O.selectedStrongUnlabelPaths B S L hs hL s P).node a k = P.node a k := by
  let C := fun k i => (A).Child k i
  let e := fun k i => O.selectedForestChildEquiv B S L hs hL k i
  have he : ((A).toLevelEvolution D).tail s =
      ((E).tail s).relabel (fun k i => C (s + k) i) (fun k i => e (s + k) i) :=
    congrArg (fun G : LevelEvolution => G.tail s)
      (O.selectedStrongEvolution_eq_relabel B S L hs hL)
  let P' : (((E).tail s).relabel (fun k i => C (s + k) i)
    (fun k i => e (s + k) i)).PathFamily := he ▸ P
  change P'.node a k = P.node a k
  exact eq_of_heq (transport_path_node he.symm P a a HEq.rfl k)

/-- Full joint boringness is invariant under the child relabelling. -/
theorem selectedStrongUnlabelPaths_boring (s : Nat)
    (P : (((A).toLevelEvolution D).tail s).PathFamily)
    (h : Nat) (hP : P.Boring (fun _ => True) h) :
    (O.selectedStrongUnlabelPaths B S L hs hL s P).Boring (fun _ => True) h := by
  let C := fun k i => (A).Child k i
  let e := fun k i => O.selectedForestChildEquiv B S L hs hL k i
  have he : ((A).toLevelEvolution D).tail s =
      ((E).tail s).relabel (fun k i => C (s + k) i) (fun k i => e (s + k) i) :=
    congrArg (fun G : LevelEvolution => G.tail s)
      (O.selectedStrongEvolution_eq_relabel B S L hs hL)
  let P' : (((E).tail s).relabel (fun k i => C (s + k) i)
    (fun k i => e (s + k) i)).PathFamily := he ▸ P
  exact (P'.unlabel_boring_iff ((E).tail s) _ _ _ h).2
    (transport_path_boring_full he.symm P h hP)


private theorem target_cast_actual {U : Forest d} (F : OrderedForest U)
    (G : F.BoringSystem) (m : Nat) (a b : Fin (F.width m))
    (he : a = b) (v : F.Child m b) :
    (F.toLevelEvolution G).target m a (he.symm ▸ v) =
      (F.toLevelEvolution G).target m b v := by
  cases he
  rfl

/-- Two successive boring strong products have jointly boring boundaries
in their actual geometric composite. No density or homogeneous-set
hypothesis is used. -/
theorem composeStrong_boundary_boring
    (Q : ∀ i, StrongSubtree ((T.selectedStrongForest S) i))
    (K : Nat → Nat) (hQlevels : ∀ i, (Q i).levels = K)
    (hK : StrictMono K)
    (hS : ∀ m,
      (O.strongBoundaryMap B S L hs m (strongGap L m) (strongGap_eq L hL m)).Boring B)
    (hQ : ∀ m,
      ((A).strongBoundaryMap D Q K hQlevels m (strongGap K m) (strongGap_eq K hK m)).Boring D)
    (n : Nat) :
    let C := fun i => StrongComposition.compose (S i) (Q i)
    let hc : ∀ i, (C i).levels = L ∘ K := by
      intro i
      change (S i).levels ∘ (Q i).levels = L ∘ K
      rw [hs i, hQlevels i]
    (O.strongBoundaryMap B C (L ∘ K) hc n (strongGap (L ∘ K) n)
      (strongGap_eq (L ∘ K) (hL.comp hK) n)).Boring B := by
  let C := fun i => StrongComposition.compose (S i) (Q i)
  let hc : ∀ i, (C i).levels = L ∘ K := by
    intro i
    change (S i).levels ∘ (Q i).levels = L ∘ K
    rw [hs i, hQlevels i]
  let m := K n
  let k := strongGap K n
  let M := (A).strongBoundaryMap D Q K hQlevels n k (strongGap_eq K hK n)
  let P := ((A).toLevelEvolution D).tail (m + 1) |>.completedPaths ((M.paths D).induced M.active)
  let P' := O.selectedStrongUnlabelPaths B S L hs hL (m + 1) P
  have hp := O.selectedStrongUnlabelPaths_boring B S L hs hL (m + 1) P k (M.complete_boring D (hQ n))
  apply O.strongBoundaryMap_boring_of_composed_paths B S C L hs hL hS K hK hc n P' hp
  · intro j
    let a := (O.selectedSublevel C (L ∘ K) n).index j
    have hm := O.selectedSublevel_mem C (L ∘ K) n j
    have ha : a ∈ O.selectedNodes S L m := (O.selectedNodes_mem S L m a).2
      (StrongComposition.compose_subset (S (O.enum (L m) a).1)
        (Q (O.enum (L m) a).1) hm)
    exact (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S L m) a).2 ha
  · intro i v hi
    have hmem := (O.selectedNodes_mem C (L ∘ K) n _).1 hi
    have hqi := (O.composeStrong_mem_iff B S L hs hL Q m i).1 hmem
    have hin : i ∈ (A).selectedNodes Q K n := ((A).selectedNodes_mem Q K n i).2 hqi
    obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset ((A).selectedNodes Q K n) i).2 hin
    let b := (E).target m i v
    let w := O.selectedForestChildEquiv B S L hs hL m i v
    have ht : ((A).toLevelEvolution D).target m i w = b := by
      rw [O.selectedStrongOrdered_target B S L hs hL m i w]
      simp only [w, Equiv.symm_apply_apply, b]
      rfl
    have hb : (A).strongBoundary D Q K n b := by
      change ((A).selectedSublevel Q K n).index j = i at hj
      let w' : (A).Child m (((A).selectedSublevel Q K n).index j) := hj.symm ▸ w
      refine ⟨j, w', ?_⟩
      change ((A).toLevelEvolution D).target m (((A).selectedSublevel Q K n).index j) w' = b
      exact (target_cast_actual (A) D m _ _ hj w).trans ht
    have ha := ((A).strongBoundaryMap_active D Q K hQlevels n k (strongGap_eq K hK n) b).2 hb
    have hsome : ∃ z, M.endpoint b = some z := by
      cases hz : M.endpoint b with
      | none => exact (ha hz).elim
      | some z => exact ⟨z, rfl⟩
    obtain ⟨z, hz⟩ := hsome
    have hnode : P.node b k = z := M.complete_agrees D b z hz
    have hnode' : P'.node b k = z :=
      (O.selectedStrongUnlabelPaths_node B S L hs hL (m + 1) P b k).trans hnode
    have hzmem := (A).strongBoundaryMap_selected D Q K hQlevels n k (strongGap_eq K hK n) b z hz
    change (O.enum (L (m + 1 + k)) ((O.selectedSublevel S L (m + 1 + k)).index
      (P'.node b k))).2.1 ∈ _
    rw [hnode']
    exact (O.composeStrong_mem_iff B S L hs hL Q (m + 1 + k) z).2 hzmem

end OrderedForest
end BoringMilliken
