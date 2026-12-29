import BoringMilliken.PosetSchemeProjection
import BoringMilliken.RelativeStrongEquivalence

/-! # Exact monotone safety on a selected binary forest

The same binary comparison relation controls every partial prescription
on the selected forest. Off-carrier nodes are unassigned, and the child
label is the free bit, not any of the later bits in a skipped gap.
-/
namespace BoringMilliken.PosetWords
open BinaryNode OrderedForest Milliken.GeneralTree LevelEvolution
namespace BinaryScheme
variable (f : BinaryScheme)

local notation "O" => binaryOrdered
local notation "B" => concreteBinaryModel.boringSystem
local notation "E" => binaryOrdered.strongEvolution B f.projection f.levels
  f.projection_levels f.levels_strict
local notation "A" => binaryOrdered.selectedStrongOrdered B f.projection f.levels
  f.projection_levels f.levels_strict
local notation "D" => binaryOrdered.selectedStrongBoringSystem B f.projection f.levels
  f.projection_levels f.levels_strict
local notation "I" => binaryOrdered.selectedSublevel f.projection f.levels

private theorem selected_source_exists (n : Nat) (i : Fin ((E).width n)) :
    ∃ x : BinaryNode n, f.nodeImage n x = concreteBinaryModel.node (f.levels n) ((I n).index i) := by
  let z := (O).enum (f.levels n) ((I n).index i)
  have hz : z.2.1 ∈ (f.projection z.1).sourceLevel n :=
    ⟨(O).selectedSublevel_mem f.projection f.levels n i,
      z.2.2.trans (congrFun (f.projection_levels z.1) n).symm⟩
  obtain ⟨x,hx,he⟩ := f.nodeImage_surjective n z.1 z.2.1 hz
  refine ⟨x,?_⟩
  apply (vectorLevel (f.levels n)).injective
  change vectorLevel (f.levels n) (f.nodeImage n x) = z
  apply Sigma.ext
  · exact (f.nodeImage_tree n x).trans hx
  · have hh : (vectorLevel (f.levels n) (f.nodeImage n x)).2.1 = z.2.1 := he
    rcases z with ⟨j,y⟩
    have htree : (f.nodeImage n x).tree = j := (f.nodeImage_tree n x).trans hx
    -- both coordinates use the identical word tree and level subtype
    change HEq (vectorLevel (f.levels n) (f.nodeImage n x)).2 y
    exact heq_of_eq (Subtype.ext hh)

/-- Recover the unique source binary vector from any selected level index. -/
noncomputable def selectedSource (n : Nat) (i : Fin ((E).width n)) : BinaryNode n :=
  Classical.choose (f.selected_source_exists n i)

theorem selectedSource_image (n : Nat) (i : Fin ((E).width n)) :
    f.nodeImage n (f.selectedSource n i) = concreteBinaryModel.node (f.levels n) ((I n).index i) :=
  Classical.choose_spec (f.selected_source_exists n i)

theorem selectedSource_bijective (n : Nat) : Function.Bijective (f.selectedSource n) := by
  constructor
  · intro i j h
    apply (I n).injective
    apply (concreteBinaryModel.node (f.levels n)).injective
    rw [← f.selectedSource_image n i,← f.selectedSource_image n j,h]
  · intro x
    let a := (concreteBinaryModel.node (f.levels n)).symm (f.nodeImage n x)
    have ha : a ∈ (O).selectedNodes f.projection f.levels n := by
      apply ((O).selectedNodes_mem f.projection f.levels n a).2
      have he : (O).enum (f.levels n) a = vectorLevel (f.levels n) (f.nodeImage n x) := by
        change vectorLevel (f.levels n) (concreteBinaryModel.node (f.levels n) a) = _
        rw [show concreteBinaryModel.node (f.levels n) a = f.nodeImage n x from Equiv.apply_symm_apply _ _]
      rw [he]
      change (f.nodeImage n x).asWord ∈ (f.projection (f.nodeImage n x).tree).carrier
      rw [f.nodeImage_tree]
      exact (f.nodeImage_mem n x).1
    obtain ⟨i,hi⟩ := (OrderedSublevel.mem_range_ofFinset ((O).selectedNodes f.projection f.levels n) a).2 ha
    change Fin ((E).width n) at i
    refine ⟨i, f.nodeImage_injective n ?_⟩
    change (I n).index i = a at hi
    rw [f.selectedSource_image,hi]
    exact Equiv.apply_symm_apply _ _

/-- Componentwise comparisons of selected nodes are exactly the original
source comparisons. -/
theorem selectedSource_star_iff (n : Nat) (i j : Fin ((E).width n)) :
    StarLE (concreteBinaryModel.node (f.levels n) ((I n).index i))
      (concreteBinaryModel.node (f.levels n) ((I n).index j)) ↔
    StarLE (f.selectedSource n i) (f.selectedSource n j) := by
  rw [← f.selectedSource_image n i,← f.selectedSource_image n j,f.nodeImage_star_iff]

/-- Every partial selected prescription is boring iff its free bits are
monotone in the original binary comparison relation. -/
theorem selectedEvolution_boring_iff (n : Nat) (p : Prescription ((E).child n)) :
    ((E).safety n).boring p ↔
      ∀ i j a b, StarLE (f.selectedSource n i) (f.selectedSource n j) →
        p i = some a → p j = some b →
          concreteBinaryModel.childBit (f.levels n) ((I n).index i) a ≤
          concreteBinaryModel.childBit (f.levels n) ((I n).index j) b := by
  rw [(O).strongEvolution_boring_iff B f.projection f.levels f.projection_levels f.levels_strict,
    concreteBinaryModel.boringSystem_iff]
  change Prescription (fun i => (O).Child (f.levels n) ((I n).index i)) at p
  constructor
  · intro h i j a b hij ha hb
    exact h _ _ a b ((f.selectedSource_star_iff n i j).2 hij)
      ((Prescription.liftSublevel_selected (I n) p i).trans ha)
      ((Prescription.liftSublevel_selected (I n) p j).trans hb)
  · intro h i j a b hij ha hb
    by_cases hi : ∃ k, (I n).index k = i
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ k, (I n).index k = j
      · obtain ⟨j,rfl⟩ := hj
        exact h i j a b ((f.selectedSource_star_iff n i j).1 hij)
          ((Prescription.liftSublevel_selected (I n) p i).symm.trans ha)
          ((Prescription.liftSublevel_selected (I n) p j).symm.trans hb)
      · rw [Prescription.liftSublevel_unselected _ _ _ (not_exists.mp hj)] at hb
        cases hb
    · rw [Prescription.liftSublevel_unselected _ _ _ (not_exists.mp hi)] at ha
      cases ha

/-- Actual selected-forest child labels read as the original free bits. -/
noncomputable def selectedChildBit (n : Nat) (i : Fin ((A).width n)) :
    (A).Child n i ≃ Bit :=
  (binaryOrdered.selectedForestChildEquiv B f.projection f.levels f.projection_levels
    f.levels_strict n i).symm.trans (concreteBinaryModel.childBit (f.levels n) ((I n).index i))

private theorem selectedSource_enum (n : Nat) (i : Fin ((E).width n)) :
    (O).enum (f.levels n) ((I n).index i) =
      vectorLevel (f.levels n) (f.nodeImage n (f.selectedSource n i)) := by
  change vectorLevel (f.levels n) (concreteBinaryModel.node (f.levels n) ((I n).index i)) = _
  rw [f.selectedSource_image]

/-- The selected successor labelled by a bit really is the image of the
source binary successor with that same bit. -/
theorem selectedSource_target (n : Nat) (i : Fin ((E).width n)) (a : (E).child n i) :
    f.selectedSource (n+1) ((E).target n i a) =
      (f.selectedSource n i).append (concreteBinaryModel.childBit (f.levels n) ((I n).index i) a) := by
  let x := f.selectedSource n i
  let b := concreteBinaryModel.childBit (f.levels n) ((I n).index i) a
  obtain ⟨j,hj⟩ := (f.selectedSource_bijective (n+1)).2 (x.append b)
  let p := (O).enum (f.levels n) ((I n).index i)
  let q := (O).enum (f.levels (n+1)) ((I (n+1)).index ((E).target n i a))
  let r := (O).enum (f.levels (n+1)) ((I (n+1)).index j)
  have hp : p = vectorLevel (f.levels n) (f.nodeImage n x) := f.selectedSource_enum n i
  have hr : r = vectorLevel (f.levels (n+1)) (f.nodeImage (n+1) (x.append b)) :=
    (f.selectedSource_enum (n+1) j).trans (congrArg (fun y => vectorLevel _ (f.nodeImage _ y)) hj)
  have hbit : a.1 = p.2.1.append b := levelChildBit_append p a
  have hanc : binaryForest.Ancestor (binaryForest.nextNode p a) r := by
    have ht : p.1 = r.1 := by
      rw [hp,hr]
      change (f.nodeImage n x).tree = (f.nodeImage (n+1) (x.append b)).tree
      rw [f.nodeImage_tree,f.nodeImage_tree]
      rfl
    refine ⟨ht,?_⟩
    have hle : a.1 ≤ r.2.1 := by
      rw [hbit,hp,hr]
      exact f.nodeImage_append_above x b
    change (ht ▸ a.1) ≤ r.2.1
    have htr {u v : Fin 2} (h : u = v) (z : binaryForest u) : (h ▸ z : binaryForest v) = z := by
      cases h
      rfl
    rw [htr ht a.1]
    exact hle
  have hq := (O).strongEvolution_child_ancestor B f.projection f.levels
    f.projection_levels f.levels_strict n i a
  have he : q = r := selected_descendant_unique f.projection f.levels f.projection_levels
    n (f.levels (n+1)) rfl p
    ((O).selectedSublevel_mem f.projection f.levels n i) a q r hq hanc
    ((O).selectedSublevel_mem f.projection f.levels (n+1) ((E).target n i a))
    ((O).selectedSublevel_mem f.projection f.levels (n+1) j)
  have hi : (E).target n i a = j := (I (n+1)).injective
    (((O).enum (f.levels (n+1))).injective he)
  rw [hi]
  exact hj

/-- The actual selected-forest edges are relabelled by the source
binary append operation, including the free bit. -/
theorem selectedForest_target (n : Nat) (i : Fin ((A).width n)) (a : (A).Child n i) :
    f.selectedSource (n+1) (((A).toLevelEvolution D).target n i a) =
      (f.selectedSource n i).append (f.selectedChildBit n i a) := by
  rw [(O).selectedStrongOrdered_target B f.projection f.levels f.projection_levels f.levels_strict]
  exact f.selectedSource_target n i _

/-- The actual induced boring-extension predicate, not just its tuple
restriction, is precisely monotonicity on the source binary vectors. -/
theorem selectedForest_boring_iff (n : Nat) (p : (A).BasicMap n) :
    (D n).boring p ↔
      ∀ i j a b, StarLE (f.selectedSource n i) (f.selectedSource n j) →
        p i = some a → p j = some b → f.selectedChildBit n i a ≤ f.selectedChildBit n j b := by
  change ((E).safety n).boring (Prescription.mapChildren
    (fun i => (binaryOrdered.selectedForestChildEquiv B f.projection f.levels f.projection_levels
      f.levels_strict n i).symm) p) ↔ _
  rw [f.selectedEvolution_boring_iff]
  constructor
  · intro h i j a b hij ha hb
    exact h i j _ _ hij (by simp [Prescription.mapChildren,ha])
      (by simp [Prescription.mapChildren,hb])
  · intro h i j a b hij ha hb
    cases hp : p i with
    | none => simp [Prescription.mapChildren,hp] at ha
    | some a' =>
      cases hq : p j with
      | none => simp [Prescription.mapChildren,hq] at hb
      | some b' =>
        simp only [Prescription.mapChildren,hp,hq,Option.map_some,Option.some.injEq] at ha hb
        rw [← ha,← hb]
        exact h i j a' b' hij hp hq

/-- The bijection between the actual selected level and the original
binary level, indexed in the original binary model. -/
noncomputable def selectedIndexEquiv (n : Nat) :
    Fin ((A).width n) ≃ Fin ((O).width n) :=
  (Equiv.ofBijective (f.selectedSource n) (f.selectedSource_bijective n)).trans
    (concreteBinaryModel.node n).symm

theorem selectedIndexEquiv_node (n : Nat) (i : Fin ((A).width n)) :
    concreteBinaryModel.node n (f.selectedIndexEquiv n i) = f.selectedSource n i :=
  Equiv.apply_symm_apply _ _

/-- Child-label correspondence to the original binary ordered forest. -/
noncomputable def selectedChildToSource (n : Nat) (i : Fin ((A).width n)) :
    (A).Child n i ≃ (O).Child n (f.selectedIndexEquiv n i) :=
  (f.selectedChildBit n i).trans (concreteBinaryModel.childBit n (f.selectedIndexEquiv n i)).symm

/-- The selected and source actual edge maps commute under these
bijections. -/
theorem selectedIndexEquiv_target (n : Nat) (i : Fin ((A).width n)) (a : (A).Child n i) :
    f.selectedIndexEquiv (n+1) (((A).toLevelEvolution D).target n i a) =
      ((O).toLevelEvolution B).target n (f.selectedIndexEquiv n i) (f.selectedChildToSource n i a) := by
  apply (concreteBinaryModel.node (n+1)).injective
  calc
    _ = f.selectedSource (n+1) (((A).toLevelEvolution D).target n i a) :=
      f.selectedIndexEquiv_node (n+1) _
    _ = (f.selectedSource n i).append (f.selectedChildBit n i a) :=
      f.selectedForest_target n i a
    _ = (concreteBinaryModel.node n (f.selectedIndexEquiv n i)).append
        (concreteBinaryModel.childBit n (f.selectedIndexEquiv n i) (f.selectedChildToSource n i a)) := by
      rw [f.selectedIndexEquiv_node]
      exact congrArg ((f.selectedSource n i).append) (Equiv.apply_symm_apply _ _).symm
    _ = _ := (concreteBinaryModel.append_eq n (f.selectedIndexEquiv n i) (f.selectedChildToSource n i a)).symm


/-- Exactly the same assignments in the source binary forest and in the
selected forest, including every possible partial domain. -/
noncomputable def selectedPrescriptionEquiv (n : Nat) : (A).BasicMap n ≃ (O).BasicMap n :=
  (f.selectedIndexEquiv n).piCongr (fun i => (f.selectedChildToSource n i).optionCongr)

theorem selectedPrescriptionEquiv_apply (n : Nat) (p : (A).BasicMap n) (i : Fin ((A).width n)) :
    f.selectedPrescriptionEquiv n p (f.selectedIndexEquiv n i) =
      (p i).map (f.selectedChildToSource n i) :=
  Equiv.piCongr_apply_apply _ _ p i

theorem selectedChildToSource_bit (n : Nat) (i : Fin ((A).width n)) (a : (A).Child n i) :
    concreteBinaryModel.childBit n (f.selectedIndexEquiv n i) (f.selectedChildToSource n i a) =
      f.selectedChildBit n i a := Equiv.apply_symm_apply _ _

/-- The source and induced systems agree on *all* corresponding basic
prescriptions, not only on complete maps or on root tuples. -/
theorem selectedPrescriptionEquiv_boring_iff (n : Nat) (p : (A).BasicMap n) :
    (B n).boring (f.selectedPrescriptionEquiv n p) ↔ (D n).boring p := by
  rw [concreteBinaryModel.boringSystem_iff,f.selectedForest_boring_iff]
  constructor
  · intro h i j a b hij ha hb
    change Fin ((A).width n) at i j
    have H := h (f.selectedIndexEquiv n i) (f.selectedIndexEquiv n j)
      (f.selectedChildToSource n i a) (f.selectedChildToSource n j b)
      (by rw [f.selectedIndexEquiv_node,f.selectedIndexEquiv_node]; exact hij)
      (by rw [f.selectedPrescriptionEquiv_apply,ha]; rfl)
      (by rw [f.selectedPrescriptionEquiv_apply,hb]; rfl)
    rw [f.selectedChildToSource_bit,f.selectedChildToSource_bit] at H
    exact H
  · intro h i j a b hij ha hb
    obtain ⟨i,rfl⟩ := (f.selectedIndexEquiv n).surjective i
    obtain ⟨j,rfl⟩ := (f.selectedIndexEquiv n).surjective j
    obtain ⟨a,rfl⟩ := (f.selectedChildToSource n i).surjective a
    obtain ⟨b,rfl⟩ := (f.selectedChildToSource n j).surjective b
    rw [f.selectedPrescriptionEquiv_apply] at ha hb
    have ha' : p i = some a := by
      cases he : p i with
      | none => rw [he] at ha; cases ha
      | some a' =>
        rw [he,Option.map_some,Option.some.injEq] at ha
        exact congrArg some ((f.selectedChildToSource n i).injective ha)
    have hb' : p j = some b := by
      cases he : p j with
      | none => rw [he] at hb; cases hb
      | some b' =>
        rw [he,Option.map_some,Option.some.injEq] at hb
        exact congrArg some ((f.selectedChildToSource n j).injective hb)
    rw [f.selectedChildToSource_bit,f.selectedChildToSource_bit]
    apply h i j a b _ ha' hb'
    rwa [f.selectedIndexEquiv_node,f.selectedIndexEquiv_node] at hij

end BinaryScheme
end BoringMilliken.PosetWords
