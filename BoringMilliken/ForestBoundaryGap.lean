import BoringMilliken.ForestEndpoints
import BoringMilliken.BoundaryGap

/-! # Filling a boundary defined by actual forest endpoints

Convert an endpoint-defined map on the ambient level immediately after a
selected source level to the continuation used by the abstract gap theorem.
If the map covers every immediate child of the selected nodes and is boring,
the resulting full continuation preserves all of its boundary paths. This
result still requires a strong subtree's boundary map and its boringness.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Rebase actual endpoint paths at the first level after the source. -/
noncomputable def boundaryPaths {s h : Nat} (F : O.EndpointMap (s + 1) h) :
    (((O.toLevelEvolution B).tail s).afterFirst).PathFamily :=
  ((O.toLevelEvolution B).tail_afterFirst s).symm ▸ F.paths B

theorem boundaryPaths_boring {s h : Nat} (F : O.EndpointMap (s + 1) h)
    (hf : F.Boring B) : (O.boundaryPaths B F).Boring F.active h := by
  exact LevelEvolution.transport_path_boring ((O.toLevelEvolution B).tail_afterFirst s)
    (F.paths B) F.active F.active HEq.rfl h hf

/-- The reindexing does not move any actual path node. -/
theorem boundaryPaths_node {s h : Nat} (F : O.EndpointMap (s + 1) h)
    (a : Fin (O.width (s + 1))) (k : Nat) :
    HEq ((O.boundaryPaths B F).node a k) ((F.paths B).node a k) := by
  exact LevelEvolution.transport_path_node ((O.toLevelEvolution B).tail_afterFirst s)
    (F.paths B) a a HEq.rfl k

/-- An actual boring endpoint map on all the selected nodes' immediate
children supplies the gap continuation. Every boundary path is preserved,
and the induced ordered system has exactly the boring continued maps. -/
theorem endpoint_gap_exists {s h m : Nat}
    (e : OrderedSublevel m (O.width s)) (F : O.EndpointMap (s + 1) h)
    (hf : F.Boring B)
    (hcover : ∀ (i : Fin m)
      (v : ((O.toLevelEvolution B).tail s).child 0 (e.index i)),
        F.active (((O.toLevelEvolution B).tail s).target 0 (e.index i) v)) :
    let E := (O.toLevelEvolution B).tail s
    ∃ R : E.afterFirst.PathFamily,
      R.Boring (fun _ => True) h ∧
      (∀ (i : Fin m) (v : E.child 0 (e.index i)) k, k ≤ h →
        HEq (R.node (E.target 0 (e.index i) v) k)
          ((F.paths B).node (E.target 0 (e.index i) v) k)) ∧
      (∀ f : Prescription (fun i => E.child 0 (e.index i)),
        let ambient := f.liftSublevel e
        let c := fun a => (E.safety 0).completedChild ambient a
        (E.graft c R).Boring (fun a => ambient a ≠ none) (h + 1) ↔
          (E.gapSafety e).boring f) := by
  let E := (O.toLevelEvolution B).tail s
  let Q := O.boundaryPaths B F
  have hq : Q.Boring (E.firstBoundary e) h := by
    apply Q.boring_restrict F.active (E.firstBoundary e) h (O.boundaryPaths_boring B F hf)
    rintro y ⟨i, v, rfl⟩
    exact hcover i v
  obtain ⟨R, hR, hpaths, hequiv⟩ := E.induced_gap_exists e Q h hq
  refine ⟨R, hR, ?_, hequiv⟩
  intro i v k hk
  exact HEq.trans (heq_of_eq (hpaths i v k hk)) (O.boundaryPaths_node B F _ k)

end OrderedForest
end BoringMilliken
