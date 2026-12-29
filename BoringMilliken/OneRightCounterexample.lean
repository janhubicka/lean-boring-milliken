import BoringMilliken.Examples
import BoringMilliken.RegularWordTree
import BoringMilliken.IntrinsicFiniteBoring
import BoringMilliken.DensityForestWalk
import BoringMilliken.BoringNodeColours

/-! # The coupled-system density counterexample on a single binary tree -/
namespace BoringMilliken.Examples
open OrderedForest LevelEvolution Milliken.GeneralTree

abbrev rightTree := WordNode.ambientTree Bool
abbrev rightForest := singletonForest rightTree

/-- Child labels are the actual appended bits. -/
noncomputable def rightChildEquiv {n : Nat} (x : rightForest.Level n) :
    rightForest.ChildAt x ≃ Bool :=
  (WordNode.childEquiv x.2.1).symm

@[instance_reducible] noncomputable def rightChildOrders : rightForest.LocalChildOrders :=
  fun x => LinearOrder.lift' (rightChildEquiv x) (rightChildEquiv x).injective

noncomputable def rightOrdered : OrderedForest rightForest :=
  rightForest.ordered rightChildOrders

noncomputable def rightSystem : rightOrdered.BoringSystem :=
  fun n => (oneRight (rightOrdered.width n)).transport
    (fun x => (rightChildEquiv (rightOrdered.enum n x)).symm)

/-- Exactly the nonempty words ending in the bit 1. -/
def Red (x : rightTree) : Prop := x.word.getLast? = some true

instance (x : rightTree) : Decidable (Red x) :=
  inferInstanceAs (Decidable (x.word.getLast? = some true))

theorem red_append_iff (x : rightTree) (b : Bool) : Red (x.append b) ↔ b = true := by
  simp [Red,WordNode.append]

theorem rightChildEquiv_append {n : Nat} (x : rightForest.Level n)
    (a : rightForest.ChildAt x) : a.1 = x.2.1.append (rightChildEquiv x a) :=
  (congrArg Subtype.val ((WordNode.childEquiv x.2.1).apply_symm_apply a)).symm

/-- The actual ordered system allows at most one right-going prescription. -/
theorem rightSystem_no_two_rights (n : Nat) (f : rightOrdered.BasicMap n)
    (hf : (rightSystem n).boring f)
    {x y : Fin (rightOrdered.width n)} (hxy : x ≠ y)
    (a : rightOrdered.Child n x) (b : rightOrdered.Child n y)
    (ha : f x = some a) (hb : f y = some b)
    (hra : rightChildEquiv (rightOrdered.enum n x) a = true)
    (hrb : rightChildEquiv (rightOrdered.enum n y) b = true) : False := by
  apply no_two_rights _ hf hxy
  · simp [Prescription.mapChildren,ha,hra]
  · simp [Prescription.mapChildren,hb,hrb]

/-- Every single-source path is boring; in particular every node of the
singleton binary tree is a boring node. -/
theorem right_single_path_boring {s : Nat}
    (P : ((rightOrdered.toLevelEvolution rightSystem).tail s).PathFamily)
    (active : Fin (rightOrdered.width s) → Prop)
    (hone : ∀ a b, active a → active b → a = b) (h : Nat) :
    P.Boring active h := by
  intro k hk
  change (rightSystem (s+k)).boring (P.induced active k)
  intro x y hx hy
  have hx' : P.induced active k x ≠ none := by
    intro he
    simp only [Prescription.mapChildren,he] at hx
    cases hx
  have hy' : P.induced active k y ≠ none := by
    intro he
    simp only [Prescription.mapChildren,he] at hy
    cases hy
  obtain ⟨a,ha,hax⟩ := (P.induced_domain active k x).1 hx'
  obtain ⟨b,hb,hby⟩ := (P.induced_domain active k y).1 hy'
  exact hax.symm.trans ((congrArg (fun c => P.node c k) (hone a b ha hb)).trans hby)

theorem right_every_node_boring (x : rightTree) : rightOrdered.NodeBoring rightSystem x := by
  apply (rightOrdered.nodeBoring_iff_endpoint rightSystem x).2
  apply right_single_path_boring
  intro a b ha hb
  have hw : rightOrdered.width 0 = 1 := rfl
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- A positive-length full boring gap has at most one red endpoint, because
the final basic map cannot contain two right-going edges. -/
theorem right_fullMap_at_most_one_red {s h : Nat} (hh : 0 < h)
    (F : rightOrdered.FullExtensionMap rightSystem s h)
    {a b : Fin (rightOrdered.width s)} (hab : a ≠ b)
    (hra : Red (rightOrdered.enum (s+h) (F.image a)).2.1)
    (hrb : Red (rightOrdered.enum (s+h) (F.image b)).2.1) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  let P := F.map.paths rightSystem
  have hbore := F.paths_boring k (Nat.lt_succ_self k)
  have he (c : Fin (rightOrdered.width s))
      (hc : Red (rightOrdered.enum (s+(k+1)) (F.image c)).2.1) :
      rightChildEquiv (rightOrdered.enum (s+k) (P.node c k)) (P.child c k) = true := by
    have H := rightOrdered.target_node rightSystem (s+k) (P.node c k) (P.child c k)
    have hstep := P.step c k
    change P.node c (k+1) = ((rightOrdered.toLevelEvolution rightSystem).target (s+k)
      (P.node c k) (P.child c k)) at hstep
    change Red (rightOrdered.enum (s+(k+1)) (P.node c (k+1))).2.1 at hc
    change Red (rightOrdered.enum (s+k+1) (P.node c (k+1))).2.1 at hc
    rw [hstep,H] at hc
    change Red (P.child c k).1 at hc
    have hap := rightChildEquiv_append (rightOrdered.enum (s+k) (P.node c k)) (P.child c k)
    exact (red_append_iff _ _).1 ((congrArg Red hap).mp hc)
  exact rightSystem_no_two_rights (s+k) _ hbore
    (fun h => hab (P.node_injective k h)) (P.child a k) (P.child b k)
    (P.induced_selected _ a trivial k) (P.induced_selected _ b trivial k)
    (he a hra) (he b hrb)

private theorem zero_gap_red {s h : Nat} (hh : h = 0)
    (Q : rightOrdered.FullExtensionMap rightSystem s h) (a : Fin (rightOrdered.width s)) :
    Red (rightOrdered.enum (s+h) (Q.image a)).2.1 ↔ Red (rightOrdered.enum s a).2.1 := by
  subst h
  have he : Q.image a = a := (Q.map.paths rightSystem).start a
  exact iff_of_eq (congrArg (fun z => Red (rightOrdered.enum s z).2.1) he)

/-- A red second selected level is impossible even if the first selected
level and the later continuation are unconstrained. This covers the
actual finite height-two boring approximation. -/
theorem right_no_red_second_level (S : StrongVectorSubtree rightForest)
    (hS : rightOrdered.FinitePrefixBoring rightSystem S 2) :
    ¬ ∀ z ∈ (S.coordinate 0).sourceLevel 1, Red z := by
  intro hred
  let L := S.levels
  let H := strongGap L 0
  let x := (S.coordinate 0).root
  have hx : x ∈ (S.coordinate 0).sourceLevel 0 :=
    ⟨(S.coordinate 0).root_mem,(S.coordinate 0).root_level⟩
  let F := rightOrdered.strongBoundaryMap rightSystem S.coordinate L S.synchronized 0 H
    (strongGap_eq L S.levels_strictMono 0)
  have hF : F.Boring rightSystem := hS.2 0 (by decide)
  let Q := FullExtensionMap.ofPartial F hF
  let P := Q.map.paths rightSystem
  have hxy (b : Bool) : rightTree.level (x.append b) = L 0 + 1 :=
    (rightTree.level_covBy (WordNode.covBy_append x b)).trans
      (congrArg (·+1) (hx.2.trans (congrFun (S.synchronized 0) 0)))
  let a (b : Bool) : Fin (rightOrdered.width (L 0+1)) :=
    (rightOrdered.enum (L 0+1)).symm ⟨0,⟨x.append b,hxy b⟩⟩
  have ha (b : Bool) : Red (rightOrdered.enum ((L 0+1)+H) (Q.image (a b))).2.1 := by
    have hm := FullScheme.boundary_next_mem_of_agrees S.coordinate L S.synchronized
      S.levels_strictMono 0 Q
      (fun a z hz => FullExtensionMap.ofPartial_agrees F hF a z hz)
      0 x hx (x.append b) (WordNode.covBy_append x b)
    have hr := hred _ hm
    obtain ⟨hz,_,he⟩ := rightOrdered.forestPathNode_spec rightSystem (L 0+1) H P
      0 (x.append b) (hxy b)
    change rightOrdered.enum ((L 0+1)+H) (Q.image (a b)) = _ at he
    rw [he]
    exact hr
  have aword (b : Bool) : (rightOrdered.enum (L 0+1) (a b)).2.1 = x.append b :=
    congrArg (fun q : rightForest.Level (L 0+1) => q.2.1)
      ((rightOrdered.enum (L 0+1)).apply_symm_apply ⟨0,⟨x.append b,hxy b⟩⟩)
  by_cases hH : H = 0
  · have hq := (zero_gap_red hH Q (a false)).1 (ha false)
    exact Bool.false_ne_true ((red_append_iff _ _).1 ((congrArg Red (aword false)).mp hq))
  · apply right_fullMap_at_most_one_red (Nat.pos_of_ne_zero hH) Q (a := a false) (b := a true)
    · intro he
      have he' := congrArg (fun z => (rightOrdered.enum (L 0+1) z).2.1) he
      exact Bool.false_ne_true (WordNode.append_injective x
        ((aword false).symm.trans (he'.trans (aword true))))
    · exact ha false
    · exact ha true

open Density
open scoped BigOperators

/-- Each actual parent fibre has exactly the two appended bits. -/
noncomputable def rightFibreEquiv (n : Nat) (x : NodeLevel rightTree n) :
    {y : NodeLevel rightTree (n+1) // treeParent rightTree n y = x} ≃ Bool :=
  (treeChildEquiv rightTree n x).trans (WordNode.childEquiv x.1).symm

theorem right_children_card (n : Nat) (x : NodeLevel rightTree n) :
    (children (treeParent rightTree) n x).card = 2 := by
  classical
  rw [← Fintype.card_bool, ← Fintype.card_congr (rightFibreEquiv n x)]
  exact (Fintype.card_of_subtype _ (by intro y; simp [children])).symm

theorem rightFibre_red (n : Nat) (x : NodeLevel rightTree n)
    (y : {y : NodeLevel rightTree (n+1) // treeParent rightTree n y = x}) :
    Red y.1.1 ↔ rightFibreEquiv n x y = true := by
  have he := (congrArg Subtype.val ((WordNode.childEquiv x.1).apply_symm_apply
    (treeChildEquiv rightTree n x y))).symm
  change y.1.1 = x.1.append (rightFibreEquiv n x y) at he
  rw [he,red_append_iff]

/-- Red has exactly half of the total mass on every positive level, for
the actual uniform-successor walk used in the density theorems. -/
theorem right_red_density (n : Nat) :
    (∑ y : NodeLevel rightTree (n+1), if Red y.1 then treeWeight rightTree (n+1) y else 0) =
      (1/2 : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (treeParent rightTree n)]
  have he (x : NodeLevel rightTree n) :
      ∑ y ∈ children (treeParent rightTree) n x,
        (if Red y.1 then treeWeight rightTree (n+1) y else 0) =
        treeWeight rightTree n x / 2 := by
    rw [Finset.sum_subtype (p := fun y => treeParent rightTree n y = x)
      _ (by intro y; simp [children])]
    have hc (y : {y : NodeLevel rightTree (n+1) // treeParent rightTree n y = x}) :
        (if Red y.1.1 then treeWeight rightTree (n+1) y.1 else 0) =
          if rightFibreEquiv n x y = true then treeWeight rightTree n x / 2 else 0 := by
      by_cases hr : Red y.1.1
      · rw [ite_eq_left hr,ite_eq_left ((rightFibre_red n x y).1 hr)]
        unfold treeWeight
        simp only [walkWeight,y.2,right_children_card]
        norm_num
      · rw [ite_eq_right hr,ite_eq_right (fun h => hr ((rightFibre_red n x y).2 h))]
    simp_rw [hc]
    rw [Fintype.sum_equiv (rightFibreEquiv n x) _
      (fun b => if b = true then treeWeight rightTree n x / 2 else 0) (by intro; rfl)]
    simp
  calc
    _ = ∑ x : NodeLevel rightTree n, treeWeight rightTree n x / 2 := by
      apply Finset.sum_congr rfl
      intro x _
      refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (he x)
      ext y
      simp [children]
    _ = _ := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      unfold treeWeight
      rw [walkWeight_total _ (treeParent_surjective rightTree) _ (by simp),one_mul]

/-- A concrete one-dimensional boring system with a red event of density
one half at every positive level, but with no red second frontier of a
height-two boring strong subtree. Every ambient node is boring. -/
theorem right_density_counterexample :
    (∀ x : rightTree, rightOrdered.NodeBoring rightSystem x) ∧
    (∀ n : Nat, (∑ y : NodeLevel rightTree (n+1),
      if Red y.1 then treeWeight rightTree (n+1) y else 0) = (1/2 : ℝ)) ∧
    (∀ S : StrongVectorSubtree rightForest,
      rightOrdered.FinitePrefixBoring rightSystem S 2 →
        ¬ ∀ z ∈ (S.coordinate 0).sourceLevel 1, Red z) :=
  ⟨right_every_node_boring,right_red_density,right_no_red_second_level⟩

end BoringMilliken.Examples
