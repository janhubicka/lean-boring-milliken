import BoringMilliken.PosetBinaryModel
import BoringMilliken.FullExtensionMap

/-! # Long boring maps in the binary forest

Each selected path appends bits. Monotonicity of the induced prescription
preserves and reflects the componentwise order throughout the entire gap.
The statements apply directly to the library's actual endpoint maps, not
to an assumed independent system of extensions.
-/

namespace BoringMilliken.PosetWords

open BinaryNode
open OrderedForest

namespace BinaryForestModel

variable {T : Forest 2} {E : OrderedForest T} (M : BinaryForestModel E)
  {s : Nat} (P : ((E.toLevelEvolution M.boringSystem).tail s).PathFamily)

/-- Read the actual binary vector at a point of a traced path. -/
def pathNode (a : Fin (E.width s)) (k : Nat) : BinaryNode (s+k) :=
  M.node (s+k) (P.node a k)

@[simp] theorem pathNode_zero (a : Fin (E.width s)) :
    M.pathNode P a 0 = M.node s a := by
  exact congrArg (M.node s) (P.start a)

theorem pathNode_step (a : Fin (E.width s)) (k : Nat) :
    M.pathNode P a (k+1) =
      (M.pathNode P a k).append (M.childBit (s+k) (P.node a k) (P.child a k)) := by
  exact (congrArg (M.node (s+k+1)) (P.step a k)).trans (M.append_eq _ _ _)

/-- Boring paths preserve and reflect all the componentwise comparisons
between originally prescribed nodes, even for coupled systems. -/
theorem path_star_iff (active : Fin (E.width s) → Prop) {h : Nat}
    (hf : P.Boring active h) {a b : Fin (E.width s)} (ha : active a) (hb : active b)
    (k : Nat) (hk : k ≤ h) :
    StarLE (M.pathNode P a k) (M.pathNode P b k) ↔
      StarLE (M.node s a) (M.node s b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M.pathNode_step P a k, M.pathNode_step P b k, append_star_iff]
    have hmono : StarLE (M.pathNode P a k) (M.pathNode P b k) →
        M.childBit (s+k) (P.node a k) (P.child a k) ≤
          M.childBit (s+k) (P.node b k) (P.child b k) := by
      intro hx
      exact (M.boringSystem_iff (P.induced active k)).1 (hf k (by omega))
        _ _ _ _ hx (P.induced_selected active a ha k) (P.induced_selected active b hb k)
    exact (show _ ↔ StarLE (M.pathNode P a k) (M.pathNode P b k) from
      ⟨And.left, fun hx => ⟨hx, hmono hx⟩⟩).trans (ih (by omega))

theorem path_tree (a : Fin (E.width s)) (k : Nat) :
    (M.pathNode P a k).tree = (M.node s a).tree := by
  induction k with
  | zero => simp
  | succ k ih => rw [M.pathNode_step]; exact ih

theorem path_prefix (a : Fin (E.width s)) (k : Nat) :
    List.ofFn (M.node s a).bits <+: List.ofFn (M.pathNode P a k).bits := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M.pathNode_step]
    change _ <+: List.ofFn (Fin.snoc (M.pathNode P a k).bits
      (M.childBit (s+k) (P.node a k) (P.child a k)))
    rw [List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact ih.trans (List.prefix_append _ _)

/-- The full endpoint map as an actual map between binary vectors. -/
noncomputable def vectorMap {h : Nat} (F : E.FullExtensionMap M.boringSystem s h)
    (x : BinaryNode s) : BinaryNode (s+h) :=
  M.node (s+h) (F.image ((M.node s).symm x))

theorem vectorMap_star_iff {h : Nat} (F : E.FullExtensionMap M.boringSystem s h)
    (x y : BinaryNode s) :
    StarLE (M.vectorMap F x) (M.vectorMap F y) ↔ StarLE x y := by
  let a := (M.node s).symm x
  let b := (M.node s).symm y
  have he := M.path_star_iff (F.map.paths M.boringSystem) (fun _ => True) F.paths_boring
    (a := a) (b := b) trivial trivial h le_rfl
  change StarLE (M.vectorMap F x) (M.vectorMap F y) ↔
    StarLE (M.node s a) (M.node s b) at he
  simpa only [a, b, Equiv.apply_symm_apply] using he

theorem vectorMap_tree {h : Nat} (F : E.FullExtensionMap M.boringSystem s h)
    (x : BinaryNode s) : (M.vectorMap F x).tree = x.tree := by
  have he := M.path_tree (F.map.paths M.boringSystem) ((M.node s).symm x) h
  change (M.vectorMap F x).tree = (M.node s ((M.node s).symm x)).tree at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem vectorMap_prefix {h : Nat} (F : E.FullExtensionMap M.boringSystem s h)
    (x : BinaryNode s) :
    List.ofFn x.bits <+: List.ofFn (M.vectorMap F x).bits := by
  have he := M.path_prefix (F.map.paths M.boringSystem) ((M.node s).symm x) h
  change List.ofFn (M.node s ((M.node s).symm x)).bits <+:
    List.ofFn (M.vectorMap F x).bits at he
  rw [Equiv.apply_symm_apply] at he
  exact he

end BinaryForestModel
end BoringMilliken.PosetWords
