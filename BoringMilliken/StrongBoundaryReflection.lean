import BoringMilliken.StrongTailReflection
import BoringMilliken.StrongVectorFactor

/-! # Exact reflection of boring strong products -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (L : Nat → Nat)
  (hs : ∀ i, (S i).levels = L) (hL : StrictMono L)
local notation "A" => O.selectedStrongOrdered B S L hs hL
local notation "D" => O.selectedStrongBoringSystem B S L hs hL
local notation "E" => O.strongEvolution B S L hs hL
local notation "G" => O.toLevelEvolution B

private theorem path_transport_cancel {F J : LevelEvolution}
    (he : F = J) (P : F.PathFamily) :
    (he.symm ▸ (he ▸ P : J.PathFamily) : F.PathFamily) = P := by
  cases he
  rfl

/-- Boringness of an arbitrary active prescription is unchanged by
reading its paths in the original child labels. -/
theorem selectedStrongUnlabelPaths_boring_iff (s : Nat)
    (P : (((A).toLevelEvolution D).tail s).PathFamily)
    (active : Fin (((E).tail s).width 0) → Prop) (h : Nat) :
    (O.selectedStrongUnlabelPaths B S L hs hL s P).Boring active h ↔ P.Boring active h := by
  let C := fun k i => (A).Child k i
  let e := fun k i => O.selectedForestChildEquiv B S L hs hL k i
  have he : ((A).toLevelEvolution D).tail s =
      ((E).tail s).relabel (fun k i => C (s+k) i) (fun k i => e (s+k) i) :=
    congrArg (fun F : LevelEvolution => F.tail s)
      (O.selectedStrongEvolution_eq_relabel B S L hs hL)
  let P' : (((E).tail s).relabel (fun k i => C (s+k) i)
    (fun k i => e (s+k) i)).PathFamily := he ▸ P
  change (P'.unlabel ((E).tail s) _ _).Boring active h ↔ P.Boring active h
  rw [P'.unlabel_boring_iff ((E).tail s) _ _ active h]
  constructor
  · intro hp
    have H := transport_path_boring he P' active active HEq.rfl h hp
    have hh : he.symm ▸ P' = P := path_transport_cancel he P
    rwa [hh] at H
  · exact transport_path_boring he.symm P active active HEq.rfl h

private theorem target_cast_child' (m : Nat) (a b : Fin (O.width m))
    (he : a = b) (v : O.Child m b) :
    (G).target m a (he.symm ▸ v) = (G).target m b v := by
  cases he
  rfl

private theorem castLevel_heq' {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq (O.castLevel he z) z := by
  cases he
  rfl

private theorem ancestor_cast_right' {p s t : Nat} (he : s = t)
    (x : T.Level p) (z : Fin (O.width s)) :
    T.Ancestor x (O.enum t (O.castLevel he z)) ↔ T.Ancestor x (O.enum s z) := by
  cases he
  rfl

private theorem carrier_cast' (C : ∀ i, StrongSubtree (T i))
    {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    (O.enum t (O.castLevel he z)).2.1 ∈ (C (O.enum t (O.castLevel he z)).1).carrier ↔
      (O.enum s z).2.1 ∈ (C (O.enum s z).1).carrier := by
  cases he
  rfl

/-- A boring ambient boundary of a composite forces the inner boundary
to be boring in the actual induced ordered forest. -/
theorem composeStrong_boundary_boring_reflect
    (Q : ∀ i, StrongSubtree ((T.selectedStrongForest S) i))
    (K : Nat → Nat) (hQlevels : ∀ i, (Q i).levels = K)
    (hK : StrictMono K) (n : Nat)
    (hC :
      let C := fun i => StrongComposition.compose (S i) (Q i)
      let hc : ∀ i, (C i).levels = L ∘ K := by
        intro i
        change (S i).levels ∘ (Q i).levels = L ∘ K
        rw [hs i,hQlevels i]
      (O.strongBoundaryMap B C (L ∘ K) hc n (strongGap (L ∘ K) n)
        (strongGap_eq (L ∘ K) (hL.comp hK) n)).Boring B) :
    ((A).strongBoundaryMap D Q K hQlevels n (strongGap K n)
      (strongGap_eq K hK n)).Boring D := by
  let C := fun i => StrongComposition.compose (S i) (Q i)
  have hc : ∀ i, (C i).levels = L ∘ K := by
    intro i
    change (S i).levels ∘ (Q i).levels = L ∘ K
    rw [hs i,hQlevels i]
  let m := K n
  let s := m+1
  let t := L m+1
  let h := strongGap K n
  let H := strongGap (L ∘ K) n
  let M := (A).strongBoundaryMap D Q K hQlevels n h (strongGap_eq K hK n)
  let R := O.strongBoundaryMap B C (L ∘ K) hc n H (strongGap_eq (L ∘ K) (hL.comp hK) n)
  let P := O.selectedStrongUnlabelPaths B S L hs hL s (M.paths D)
  have hstart : t ≤ L s := hL (Nat.lt_succ_self m)
  have hend : t+H = L (s+h) :=
    (strongGap_eq (L ∘ K) (hL.comp hK) n).trans (congrArg L (strongGap_eq K hK n)).symm
  change (M.paths D).Boring M.active h
  apply (O.selectedStrongUnlabelPaths_boring_iff B S L hs hL s (M.paths D) M.active h).1
  apply O.strongEvolution_tail_boring_of_endpoints B S L hs hL s t h H P (R.paths B)
    M.active R.active hstart hend _ hC
  intro a ha
  have ha' := ((A).strongBoundaryMap_active D Q K hQlevels n h (strongGap_eq K hK n) a).1 ha
  obtain ⟨j,w,haw⟩ := ha'
  let i := ((A).selectedSublevel Q K n).index j
  let v := (O.selectedForestChildEquiv B S L hs hL m i).symm w
  have hpa : (E).target m i v = a := by
    rw [← haw]
    exact (O.selectedStrongOrdered_target B S L hs hL m i w).symm
  let p := (O.selectedSublevel S L m).index i
  let b := (G).target (L m) p v
  have hp : p ∈ O.selectedNodes C (L ∘ K) n := by
    apply (O.selectedNodes_mem C (L ∘ K) n p).2
    exact (O.composeStrong_mem_iff B S L hs hL Q m i).2
      ((A).selectedSublevel_mem Q K n j)
  obtain ⟨j',hj'⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes C (L ∘ K) n) p).2 hp
  change (O.selectedSublevel C (L ∘ K) n).index j' = p at hj'
  let v' : O.Child (L m) ((O.selectedSublevel C (L ∘ K) n).index j') := hj'.symm ▸ v
  have hb : R.active b := by
    apply (O.strongBoundaryMap_active B C (L ∘ K) hc n H
      (strongGap_eq (L ∘ K) (hL.comp hK) n) b).2
    exact ⟨j',v',O.target_cast_child' B (L m) _ _ hj' v⟩
  refine ⟨b,hb,?_⟩
  obtain ⟨z,hz⟩ : ∃ z, M.endpoint a = some z := by
    cases he : M.endpoint a with
    | none => exact (ha he).elim
    | some z => exact ⟨z,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, R.endpoint b = some u := by
    cases he : R.endpoint b with
    | none => exact (hb he).elim
    | some u => exact ⟨u,rfl⟩
  have hpz : P.node a h = z := (O.selectedStrongUnlabelPaths_node B S L hs hL s (M.paths D) a h).trans
    (M.paths_agree D a z hz)
  let x := (O.selectedSublevel S L (s+h)).index z
  have hxmem : (O.enum (L (s+h)) x).2.1 ∈ (C (O.enum (L (s+h)) x).1).carrier :=
    (O.composeStrong_mem_iff B S L hs hL Q (s+h) z).2
      ((A).strongBoundaryMap_selected D Q K hQlevels n h (strongGap_eq K hK n) a z hz)
  have hchild := O.strongEvolution_child_ancestor B S L hs hL m i v
  rw [hpa,← O.target_node B (L m) p v] at hchild
  have hpath := O.strongEvolution_tail_path_ancestor B S L hs hL s P a (Nat.zero_le h)
  rw [P.start a,hpz] at hpath
  have hanc : T.Ancestor (O.enum t b) (O.enum (L (s+h)) x) :=
    T.ancestor_trans hchild hpath
  let y := O.castLevel hend.symm x
  have hy : y = u := O.strongBoundaryMap_unique B C (L ∘ K) hc n H
    (strongGap_eq (L ∘ K) (hL.comp hK) n) b u y hu
    ((O.ancestor_cast_right' hend.symm _ _).2 hanc)
    ((O.carrier_cast' C hend.symm x).2 hxmem)
  rw [hpz,R.paths_agree B b u hu]
  exact (O.castLevel_heq' hend.symm x).symm.trans (heq_of_eq hy)

end OrderedForest
end BoringMilliken
