import BoringMilliken.PosetEnvelopeSchedule

/-! # Exact binary routes through compressed envelopes -/
namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

namespace BinaryNode

/-- An infinite labelled binary route, restricted to a finite source level. -/
def route (i : Fin 2) (u : Nat → Bit) (n : Nat) : BinaryNode n :=
  ⟨i, fun j => u j.val⟩

theorem route_succ (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    route i u (n+1) = (route i u n).append (u n) := by
  apply congrArg (BinaryNode.mk i)
  funext j
  refine Fin.lastCases ?_ (fun h => ?_) j <;> simp [route]

def readBit {n : Nat} (x : BinaryNode n) (j : Nat) : Bit :=
  (List.ofFn x.bits).getD j 0

theorem readBit_eq {n : Nat} (x : BinaryNode n) (j : Fin n) :
    x.readBit j.val = x.bits j := by
  simp [readBit,List.getD,j.isLt]

theorem readBit_of_prefix {n m : Nat} (x : BinaryNode n) (y : BinaryNode m)
    (h : x.asWord ≤ y.asWord) (j : Nat) (hj : j < n) :
    x.readBit j = y.readBit j := by
  change List.ofFn x.bits <+: List.ofFn y.bits at h
  have hh : j < (List.ofFn x.bits).length := by simpa using hj
  obtain ⟨s,hs⟩ := h
  unfold readBit
  rw [← hs]
  simp only [List.getD,List.getElem?_append_left hh]

end BinaryNode

namespace BinaryScheme

variable (f : BinaryScheme)

noncomputable def routeNode (i : Fin 2) (u : Nat → Bit) (n : Nat) : BinaryNode (f.levels n) :=
  f.nodeImage n (BinaryNode.route i u n)

noncomputable def routeIndex (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    Fin (binaryOrdered.width (f.levels n)) := (BinaryNode.enum _).symm (f.routeNode i u n)

theorem routeNode_tree (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    (f.routeNode i u n).tree = i := f.nodeImage_tree n _

theorem routeNode_step_prefix (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    (f.routeNode i u n).asWord.append (u n) ≤ (f.routeNode i u (n+1)).asWord := by
  simp only [routeNode]
  rw [route_succ]
  exact f.nodeImage_append_above _ _

theorem routeNode_prefix (i : Fin 2) (u : Nat → Bit) {a b : Nat} (h : a ≤ b) :
    (f.routeNode i u a).asWord ≤ (f.routeNode i u b).asWord := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact ih.trans ((WordNode.covBy_append _ (u b)).le.trans (f.routeNode_step_prefix i u b))

/-- The selected coordinates recover each bit of the source route. -/
theorem routeNode_readBit (i : Fin 2) (u : Nat → Bit) {j n : Nat} (h : j < n) :
    (f.routeNode i u n).readBit (f.levels j) = u j := by
  let x := (f.routeNode i u j).append (u j)
  have hp : x.asWord ≤ (f.routeNode i u n).asWord := by
    rw [asWord_append]
    exact (f.routeNode_step_prefix i u j).trans (f.routeNode_prefix i u (by omega))
  rw [← readBit_of_prefix x (f.routeNode i u n) hp (f.levels j) (by omega)]
  change x.readBit (Fin.last (f.levels j)).val = u j
  rw [readBit_eq]
  simp [x,append]

theorem routeIndex_enum (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    binaryOrdered.enum (f.levels n) (f.routeIndex i u n) = vectorLevel _ (f.routeNode i u n) := by
  change ((BinaryNode.enum _).trans (vectorLevel _)) ((BinaryNode.enum _).symm _) = _
  simp

/-- Each original route is on the projected tree, so each node is in
the original full block's range. -/
theorem routeIndex_in_range (i : Fin 2) (u : Nat → Bit) (n : Nat) :
    ∃ a : Fin (binaryOrdered.width (f.block n).source),
      (f.block n).map.image a = f.routeIndex i u n := by
  have hm := f.nodeImage_mem n (BinaryNode.route i u n)
  change (f.routeNode i u n).asWord ∈ (f.projection i).sourceLevel n at hm
  obtain ⟨a,ha⟩ := f.projection_node_in_range n i _ hm
  refine ⟨a,ha.trans ?_⟩
  apply (binaryOrdered.enum (f.levels n)).injective
  rw [Equiv.apply_symm_apply,f.routeIndex_enum]
  refine Sigma.ext (f.routeNode_tree i u n).symm ?_
  apply heq_of_eq
  rfl

theorem routeIndex_ancestor (i : Fin 2) (u : Nat → Bit) {a b : Nat} (h : a ≤ b) :
    binaryForest.Ancestor (binaryOrdered.enum (f.levels a) (f.routeIndex i u a))
      (binaryOrdered.enum (f.levels b) (f.routeIndex i u b)) := by
  rw [f.routeIndex_enum,f.routeIndex_enum]
  have ht := (f.routeNode_tree i u a).trans (f.routeNode_tree i u b).symm
  refine ⟨ht,?_⟩
  have hcast {p q : Fin 2} (he : p = q) (w : binaryForest p) :
      (he ▸ w : binaryForest q) = w := by
    cases he
    rfl
  change (ht ▸ (f.routeNode i u a).asWord : binaryForest (f.routeNode i u b).tree) ≤
    (f.routeNode i u b).asWord
  exact (hcast ht (f.routeNode i u a).asWord).symm ▸ f.routeNode_prefix i u h

/-- The endpoint of an absolute original boundary map is the binary
vector used by the recursive scheme embedding. -/
theorem boundaryAbsolute_vector (j : Nat) (x : BinaryNode (f.levels j+1)) :
    BinaryNode.enum _ ((f.boundaryAbsolute j).image ((BinaryNode.enum _).symm x)) =
      castNode (strongGap_eq f.levels f.levels_strict j)
        (concreteBinaryModel.vectorMap (f.boundaryMap j) x) := by
  let a : Fin (binaryOrdered.width (f.levels j+1)) := (BinaryNode.enum _).symm x
  have hstart := f.boundaryAbsolute_image j a
  change BinaryNode.enum _ ((f.boundaryAbsolute j).image a) = _
  rw [hstart]
  have h := (f.block (j+1)).asMap_image_toRange (f.levels j+1) (strongGap f.levels j)
    (f.consecutive j) (strongGap_eq f.levels f.levels_strict j).symm a
  change (f.block (j+1)).map.image
    (binaryOrdered.castLevel (f.consecutive j).symm a) =
    binaryOrdered.castLevel (strongGap_eq f.levels f.levels_strict j)
      ((f.boundaryMap j).image a) at h
  rw [h]
  have hc {s t : Nat} (he : s = t) (v : Fin (binaryOrdered.width s)) :
      BinaryNode.enum t (binaryOrdered.castLevel he v) =
        castNode he (BinaryNode.enum s v) := by
    subst t
    rfl
  rw [hc]
  rfl

/-- If a common basic choice appends the source bit on an original
route, subsequent passage through the original full boundary map is
exactly its next selected route node. -/
theorem routeIndex_step (i : Fin 2) (u : Nat → Bit) (j : Nat)
    (q : binaryOrdered.BasicChoice concreteBinaryModel.boringSystem (f.levels j))
    (hq : BinaryNode.enum _ (q.image (f.routeIndex i u j)) =
      (f.routeNode i u j).append (u j)) :
    (f.boundaryAbsolute j).image (q.image (f.routeIndex i u j)) =
      f.routeIndex i u (j+1) := by
  apply (BinaryNode.enum (f.levels (j+1))).injective
  have hi : q.image (f.routeIndex i u j) =
    (BinaryNode.enum (f.levels j+1)).symm ((f.routeNode i u j).append (u j)) :=
      (BinaryNode.enum _).injective (hq.trans ((BinaryNode.enum _).apply_symm_apply _).symm)
  rw [hi, f.boundaryAbsolute_vector]
  change _ = BinaryNode.enum _ ((BinaryNode.enum _).symm (f.routeNode i u (j+1)))
  rw [Equiv.apply_symm_apply]
  simp only [routeNode]
  rw [route_succ,f.nodeImage_append]

/-- The selected endpoints of a finite ternary word are the terminal
nodes of its two binary routes. -/
theorem image_route_endpoints (w : Word) :
    (⟨(f.image w).map lower⟩ : WordNode Bit) =
        (f.routeNode 0 (fun j => lower (letter w j)) w.length).asWord ∧
    (⟨(f.image w).map upper⟩ : WordNode Bit) =
        (f.routeNode 1 (fun j => upper (letter w j)) w.length).asWord := by
  have hh := f.wordImage_endpoints w
  change (⟨(f.image w).map lower⟩ : WordNode Bit) =
      (f.nodeImage w.length (lowerNode w.get)).asWord ∧
      (⟨(f.image w).map upper⟩ : WordNode Bit) =
      (f.nodeImage w.length (upperNode w.get)).asWord at hh
  have hl : lowerNode w.get = BinaryNode.route 0 (fun j => lower (letter w j)) w.length := by
    apply congrArg (BinaryNode.mk 0)
    funext j
    simp [letter,List.getD,j.isLt]
  have hu : upperNode w.get = BinaryNode.route 1 (fun j => upper (letter w j)) w.length := by
    apply congrArg (BinaryNode.mk 1)
    funext j
    simp [letter,List.getD,j.isLt]
  rw [hl,hu] at hh
  exact hh

end BinaryScheme
end BoringMilliken.PosetWords
