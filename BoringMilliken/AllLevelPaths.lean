import BoringMilliken.AllLevelCompletion
import BoringMilliken.ActivePathCompletion

/-! # Original ambient paths from the all-cone forest

The realization of all cones above a level carries exactly the original
tail evolution. Paths and boring root tuples can therefore be read back in
the original forest without moving any of their intermediate nodes.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Read a path family in the all-cone forest in the original ambient tail. -/
noncomputable def allLevelUnlabelPaths (n s : Nat)
    (P : (((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).tail s).PathFamily) :
    ((O.toLevelEvolution B).tail (n + s)).PathFamily := by
  let A := O.allLevelConeModel B n
  let E := O.toLevelEvolution B
  let h := (congrArg (fun G : LevelEvolution => G.tail s) (O.fullTailSelection_evolution B n)).trans
    (E.tail_tail n s)
  exact h ▸ A.unlabelActualPaths s P

/-- Reading a cone path in the ambient tail preserves every node index. -/
theorem allLevelUnlabelPaths_node (n s : Nat)
    (P : (((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).tail s).PathFamily)
    (a : Fin (O.width (n + s))) (k : Nat) :
    HEq ((O.allLevelUnlabelPaths B n s P).node a k) (P.node a k) := by
  let A := O.allLevelConeModel B n
  let E := O.toLevelEvolution B
  let h := (congrArg (fun G : LevelEvolution => G.tail s) (O.fullTailSelection_evolution B n)).trans
    (E.tail_tail n s)
  have he := transport_path_node h.symm (A.unlabelActualPaths s P) a a HEq.rfl k
  exact he.trans (heq_of_eq (A.unlabelActualPaths_node s P a k))

/-- Joint boringness of all paths is unchanged by returning to the ambient
tail. -/
theorem allLevelUnlabelPaths_boring (n s : Nat)
    (P : (((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).tail s).PathFamily)
    (h : Nat) (hP : P.Boring (fun _ => True) h) :
    (O.allLevelUnlabelPaths B n s P).Boring (fun _ => True) h := by
  let A := O.allLevelConeModel B n
  let E := O.toLevelEvolution B
  let he := (congrArg (fun G : LevelEvolution => G.tail s) (O.fullTailSelection_evolution B n)).trans
    (E.tail_tail n s)
  have hfree := (A.unlabelActualPaths_boring_iff s P (fun _ => True) h).2 hP
  exact transport_path_boring_full he.symm (A.unlabelActualPaths s P) h hfree

/-- Read a boring root tuple of the all-cone forest as an original boring
tuple above level `n`. -/
noncomputable def allLevelUnlabelRootTuple (n h : Nat)
    (x : ((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).BoringRootTuple h) :
    ((O.toLevelEvolution B).tail n).BoringRootTuple h := by
  let P := Classical.choose x.2
  let H := (O.allLevelConeModel B n).ordered.toLevelEvolution (O.allLevelConeModel B n).boringSystem
  let P₀ : (H.tail 0).PathFamily := H.tail_zero.symm ▸ P
  let Q := O.allLevelUnlabelPaths B n 0 P₀
  refine ⟨fun a => Q.node a h, Q, (fun _ => rfl), ?_⟩
  exact O.allLevelUnlabelPaths_boring B n 0 P₀ h
    (transport_path_boring_full H.tail_zero P h (Classical.choose_spec x.2).2)

/-- Each original endpoint of the chosen root tuple is retained. -/
theorem allLevelUnlabelRootTuple_node (n h : Nat)
    (x : ((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).BoringRootTuple h)
    (a : Fin (O.width n)) :
    HEq ((O.allLevelUnlabelRootTuple B n h x).1 a) (x.1 a) := by
  let P := Classical.choose x.2
  let H := (O.allLevelConeModel B n).ordered.toLevelEvolution (O.allLevelConeModel B n).boringSystem
  let P₀ : (H.tail 0).PathFamily := H.tail_zero.symm ▸ P
  have he := O.allLevelUnlabelPaths_node B n 0 P₀ a h
  have he₀ := transport_path_node H.tail_zero P a a HEq.rfl h
  exact he.trans (he₀.trans (heq_of_eq ((Classical.choose_spec x.2).1 a)))

end OrderedForest
end BoringMilliken
