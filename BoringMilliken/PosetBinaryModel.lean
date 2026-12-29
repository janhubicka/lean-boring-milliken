import BoringMilliken.PosetBinary
import BoringMilliken.RegularWordTree
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The concrete ordered binary forest

Enumerate the two roots in order and at each level enumerate both
children of each node consecutively, in bit order. Construct the
`BinaryForestModel` required by the monotone boring system, with the
actual Mathlib rooted trees of finite binary words.
-/

namespace BoringMilliken.PosetWords

namespace BinaryNode

def splitEquiv (n : Nat) : BinaryNode n × Bit ≃ BinaryNode (n+1) where
  toFun p := p.1.append p.2
  invFun x := (⟨x.tree, Fin.init x.bits⟩, x.bits (Fin.last n))
  left_inv := by
    rintro ⟨⟨t, x⟩, b⟩
    simp [append, Fin.init_snoc]
  right_inv := by
    rintro ⟨t, x⟩
    simp [append, Fin.snoc_init_self]

def width : Nat → Nat
  | 0 => 2
  | n+1 => width n * 2

def enum : (n : Nat) → Fin (width n) ≃ BinaryNode n
  | 0 => {
      toFun := fun t => ⟨t, Fin.elim0⟩
      invFun := fun x => x.tree
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨t, b⟩
        have he : (Fin.elim0 : Fin 0 → Bit) = b := funext (fun i => Fin.elim0 i)
        exact congrArg (BinaryNode.mk t) he }
  | n+1 => finProdFinEquiv.symm.trans ((Equiv.prodCongr (enum n) (Equiv.refl Bit)).trans (splitEquiv n))

theorem rank_append {n : Nat} (x : BinaryNode n) (b : Bit) :
    ((enum (n+1)).symm (x.append b)).val =
      2 * ((enum n).symm x).val + b.val := by
  change (finProdFinEquiv (((Equiv.prodCongr (enum n) (Equiv.refl Bit)).symm)
    ((splitEquiv n).symm (x.append b)))).val = _
  rw [show (splitEquiv n).symm (x.append b) = (x,b) from
    (splitEquiv n).symm_apply_apply (x,b)]
  change b.val + 2 * ((enum n).symm x).val = _
  omega

/-- Deleting the last bit from a strict lex comparison either retains a
strict comparison, or yields equality and an inequality of the last bits. -/
theorem lex_append_cases {n : Nat} (x y : BinaryNode n) (a b : Bit)
    (h : LexLess (x.append a) (y.append b)) :
    LexLess x y ∨ (x = y ∧ a < b) := by
  rcases h with ht | ⟨ht, j, hj, hprev⟩
  · exact Or.inl (Or.inl ht)
  · refine Fin.lastCases ?_ (fun i => ?_) j hj hprev
    · intro hj hp
      right
      have hb : x.bits = y.bits := by
        funext k
        have h := hp k.castSucc (by simp)
        simpa [append] using h
      have he : x = y := by
        cases x; cases y
        exact congrArg₂ BinaryNode.mk ht hb
      exact ⟨he, by simpa [append] using hj⟩
    · intro hj hp
      left
      right
      refine ⟨ht, i, ?_, ?_⟩
      · simpa [append] using hj
      · intro k hk
        have h := hp k.castSucc (by simpa using hk)
        simpa [append] using h

/-- The recursive numeric enumeration agrees with the stated lex order. -/
theorem lex_rank_lt {n : Nat} (x y : BinaryNode n) (h : LexLess x y) :
    (enum n).symm x < (enum n).symm y := by
  induction n with
  | zero =>
    rcases h with ht | ⟨_, j, _, _⟩
    · exact ht
    · exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨⟨x', a⟩, rfl⟩ := (splitEquiv n).surjective x
    obtain ⟨⟨y', b⟩, rfl⟩ := (splitEquiv n).surjective y
    change LexLess (x'.append a) (y'.append b) at h
    change ((enum (n+1)).symm (x'.append a)).val <
      ((enum (n+1)).symm (y'.append b)).val
    rw [rank_append, rank_append]
    rcases lex_append_cases x' y' a b h with hl | ⟨he, hab⟩
    · have hlt : ((enum n).symm x').val < ((enum n).symm y').val := ih _ _ hl
      have ha := a.isLt
      omega
    · subst y'
      change a.val < b.val at hab
      omega

end BinaryNode

open BinaryNode

/-- The two disjoint copies of the regular binary ambient tree. -/
abbrev binaryForest : Forest 2 := fun _ => WordNode.ambientTree Bit

/-- Turn the binary vector at a specified level into the actual forest node. -/
def vectorLevel (n : Nat) : BinaryNode n ≃ binaryForest.Level n where
  toFun x := ⟨x.tree, ⟨⟨List.ofFn x.bits⟩, by
    rw [WordNode.ambient_level]
    simp⟩⟩
  invFun x := ⟨x.1, fun j =>
    x.2.1.word.get (Fin.cast (by
      have h := x.2.2
      change (WordNode.ambientTree Bit).level x.2.1 = n at h
      exact h.symm.trans (WordNode.ambient_level (α := Bit) x.2.1)) j)⟩
  left_inv := by
    rintro ⟨i, b⟩
    change BinaryNode.mk i (fun j => (List.ofFn b).get (Fin.cast _ j)) = BinaryNode.mk i b
    apply congrArg (BinaryNode.mk i)
    funext j
    simp [List.get_ofFn]
  right_inv := by
    rintro ⟨i, ⟨⟨w⟩, hw⟩⟩
    have hl : w.length = n := by
      exact (WordNode.ambient_level (α := Bit) ⟨w⟩).symm.trans hw
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    change (⟨List.ofFn (fun j : Fin n => w.get (Fin.cast hl.symm j))⟩ : WordNode Bit) = ⟨w⟩
    apply congrArg WordNode.mk
    exact (List.ofFn_congr hl.symm (fun j => w.get (Fin.cast hl.symm j))).trans (by
      simp only [Fin.cast_cast, Fin.cast_refl, id, List.ofFn_get])

/-- Every actual child is uniquely labelled by its appended bit. -/
noncomputable def levelChildBit {n : Nat} (x : binaryForest.Level n) :
    binaryForest.ChildAt x ≃ Bit :=
  (WordNode.childEquiv x.2.1).symm

theorem levelChildBit_append {n : Nat} (x : binaryForest.Level n) (a : binaryForest.ChildAt x) :
    a.1 = x.2.1.append (levelChildBit x a) := by
  exact (congrArg Subtype.val ((WordNode.childEquiv x.2.1).apply_symm_apply a)).symm

/-- Appending a labelled child is exactly vector append, not just an
abstract match between level cardinalities. -/
theorem vectorLevel_append {n : Nat} (x : BinaryNode n) (b : Bit) :
    vectorLevel (n+1) (x.append b) =
      binaryForest.nextNode (vectorLevel n x) ((levelChildBit (vectorLevel n x)).symm b) := by
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  apply Subtype.ext
  change (⟨List.ofFn (Fin.snoc x.bits b)⟩ : WordNode Bit) = ⟨List.ofFn x.bits ++ [b]⟩
  apply congrArg WordNode.mk
  rw [List.ofFn_succ_last]
  simp

/-- The actual ordered forest: the index is the binary lexicographic rank. -/
noncomputable def binaryOrdered : OrderedForest binaryForest where
  width := BinaryNode.width
  enum := fun n => (BinaryNode.enum n).trans (vectorLevel n)
  coherent := by
    intro n x y h a b
    let u := BinaryNode.enum n x
    let v := BinaryNode.enum n y
    let c := levelChildBit (vectorLevel n u) a
    let d := levelChildBit (vectorLevel n v) b
    have hu : binaryForest.nextNode (vectorLevel n u) a = vectorLevel (n+1) (u.append c) := by
      rw [vectorLevel_append]
      congr
      exact ((levelChildBit (vectorLevel n u)).symm_apply_apply a).symm
    have hv : binaryForest.nextNode (vectorLevel n v) b = vectorLevel (n+1) (v.append d) := by
      rw [vectorLevel_append]
      congr
      exact ((levelChildBit (vectorLevel n v)).symm_apply_apply b).symm
    change ((BinaryNode.enum (n+1)).trans (vectorLevel (n+1))).symm
      (binaryForest.nextNode (vectorLevel n u) a) <
      ((BinaryNode.enum (n+1)).trans (vectorLevel (n+1))).symm
      (binaryForest.nextNode (vectorLevel n v) b)
    rw [hu, hv]
    simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    change ((BinaryNode.enum (n+1)).symm (u.append c)).val <
      ((BinaryNode.enum (n+1)).symm (v.append d)).val
    rw [rank_append, rank_append]
    simp only [u, v, Equiv.symm_apply_apply]
    have hc := c.isLt
    change x.val < y.val at h
    omega

/-- The binary forest model is now realized, with no supplied-model
hypothesis. This instantiates the actual monotone boring extension system. -/
noncomputable def concreteBinaryModel : BinaryForestModel binaryOrdered where
  node := BinaryNode.enum
  childBit := fun n x => levelChildBit (binaryOrdered.enum n x)
  lex := by
    intro n x y h
    have hh := lex_rank_lt (BinaryNode.enum n x) (BinaryNode.enum n y) h
    have hx := (BinaryNode.enum n).symm_apply_apply x
    have hy := (BinaryNode.enum n).symm_apply_apply y
    rw [hx, hy] at hh
    exact hh
  append_eq := by
    intro n x b
    let u := BinaryNode.enum n x
    let c := levelChildBit (vectorLevel n u) b
    change BinaryNode.enum (n+1)
      (((BinaryNode.enum (n+1)).trans (vectorLevel (n+1))).symm
        (binaryForest.nextNode (vectorLevel n u) b)) = u.append c
    have hu : binaryForest.nextNode (vectorLevel n u) b = vectorLevel (n+1) (u.append c) := by
      rw [vectorLevel_append]
      congr
      exact ((levelChildBit (vectorLevel n u)).symm_apply_apply b).symm
    rw [hu]
    simp

noncomputable def concreteBoringSystem : binaryOrdered.BoringSystem :=
  concreteBinaryModel.boringSystem

end BoringMilliken.PosetWords
