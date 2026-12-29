import BoringMilliken.PosetEndpointCriterion

/-! # Realization of comparison-preserving binary tree embeddings
A synchronized family of binary node maps with the correct free splits
and componentwise comparisons can be realized by an actual boring
scheme. The completion off the prescribed carrier is immaterial.
-/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

local notation "O" => binaryOrdered
local notation "B" => concreteBinaryModel.boringSystem
local notation "M" => concreteBinaryModel

namespace BinaryNode

/-- Prefix-comparable binary words in the same component give actual
ancestry in the concrete binary forest. -/
theorem vectorLevel_ancestor {s t : Nat} {x : BinaryNode s} {y : BinaryNode t}
    (ht : x.tree = y.tree) (hp : x.asWord ≤ y.asWord) :
    binaryForest.Ancestor (vectorLevel s x) (vectorLevel t y) := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at ht
  subst j
  exact ⟨rfl,hp⟩

theorem heq_of_asWord_tree {s t : Nat} {x : BinaryNode s} {y : BinaryNode t}
    (ht : x.tree = y.tree) (hw : x.asWord = y.asWord) : HEq x y := by
  have he : s = t := (asWord_length x).symm.trans
    ((congrArg (fun z : WordNode Bit => z.word.length) hw).trans (asWord_length y))
  cases he
  exact heq_of_eq (asWord_injective_with_tree ht hw)

end BinaryNode

namespace BinaryForestModel

/-- Complete a partial binary extension specified by its indexed source
and target vectors. Joint safety follows from endpoint monotonicity. -/
noncomputable def vectorPartialMap {X : Type} {s h : Nat}
    (u : X → BinaryNode s) (v : X → BinaryNode (s+h)) (_hu : Function.Injective u)
    (ht : ∀ x, (u x).tree = (v x).tree)
    (hp : ∀ x, (u x).asWord ≤ (v x).asWord) : (O).EndpointMap s h := by
  classical
  refine ⟨fun a => if he : ∃ x, u x = (M).node s a then
    some (((M).node (s+h)).symm (v (Classical.choose he))) else none,?_⟩
  intro a z ha
  split at ha
  · rename_i he
    have hz := Option.some.inj ha
    subst z
    have hsrc := Classical.choose_spec he
    change binaryForest.Ancestor (vectorLevel s ((M).node s a))
      (vectorLevel (s+h) ((M).node (s+h) (((M).node (s+h)).symm (v (Classical.choose he)))))
    rw [Equiv.apply_symm_apply]
    exact (congrArg (fun w => binaryForest.Ancestor (vectorLevel s w) (vectorLevel (s+h) (v (Classical.choose he)))) hsrc).mp (vectorLevel_ancestor (ht _) (hp _))
  · cases ha

theorem vectorPartialMap_endpoint {X : Type} {s h : Nat}
    (u : X → BinaryNode s) (v : X → BinaryNode (s+h)) (hu : Function.Injective u)
    (ht : ∀ x, (u x).tree = (v x).tree)
    (hp : ∀ x, (u x).asWord ≤ (v x).asWord) (x : X) :
    (vectorPartialMap u v hu ht hp).endpoint (((M).node s).symm (u x)) =
      some (((M).node (s+h)).symm (v x)) := by
  classical
  unfold vectorPartialMap
  dsimp only
  split
  · rename_i he
    have hfx := Classical.choose_spec he
    have heq : Classical.choose he = x := hu (hfx.trans (Equiv.apply_symm_apply _ _))
    rw [heq]
  · rename_i he
    exact (he ⟨x,(Equiv.apply_symm_apply _ _).symm⟩).elim

theorem vectorPartialMap_boring {X : Type} {s h : Nat}
    (u : X → BinaryNode s) (v : X → BinaryNode (s+h)) (hu : Function.Injective u)
    (ht : ∀ x, (u x).tree = (v x).tree)
    (hp : ∀ x, (u x).asWord ≤ (v x).asWord)
    (hm : ∀ x y, StarLE (u x) (u y) → StarLE (v x) (v y)) :
    (vectorPartialMap u v hu ht hp).Boring B := by
  apply ((M).endpointMap_boring_iff _).2
  intro a b x y ha hb hab
  classical
  unfold vectorPartialMap at ha hb
  dsimp only at ha hb
  split at ha
  · rename_i hex
    split at hb
    · rename_i hey
      have hx := Option.some.inj ha
      have hy := Option.some.inj hb
      subst x; subst y
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      apply hm
      rwa [Classical.choose_spec hex,Classical.choose_spec hey]
    · cases hb
  · cases ha

noncomputable def vectorCompletion {X : Type} {s h : Nat}
    (u : X → BinaryNode s) (v : X → BinaryNode (s+h)) (hu : Function.Injective u)
    (ht : ∀ x, (u x).tree = (v x).tree)
    (hp : ∀ x, (u x).asWord ≤ (v x).asWord)
    (hm : ∀ x y, StarLE (u x) (u y) → StarLE (v x) (v y)) :
    (O).FullExtensionMap B s h :=
  FullExtensionMap.ofPartial (vectorPartialMap u v hu ht hp)
    (vectorPartialMap_boring u v hu ht hp hm)

theorem vectorCompletion_agrees {X : Type} {s h : Nat}
    (u : X → BinaryNode s) (v : X → BinaryNode (s+h)) (hu : Function.Injective u)
    (ht : ∀ x, (u x).tree = (v x).tree)
    (hp : ∀ x, (u x).asWord ≤ (v x).asWord)
    (hm : ∀ x y, StarLE (u x) (u y) → StarLE (v x) (v y)) (x : X) :
    (M).vectorMap (vectorCompletion u v hu ht hp hm) (u x) = v x := by
  change (M).node (s+h) ((vectorCompletion u v hu ht hp hm).image (((M).node s).symm (u x))) = v x
  rw [vectorCompletion,FullExtensionMap.ofPartial_agrees _ _ _ _
    (vectorPartialMap_endpoint u v hu ht hp x)]
  exact Equiv.apply_symm_apply _ _

end BinaryForestModel

/-- The intrinsic data of a synchronized binary node embedding.
Every level comparison is preserved and reflected, and the next free
bit is reproduced before the following boring gap. -/
structure BinaryStrongEmbedding where
  levels : Nat → Nat
  strictLevels : StrictMono levels
  node : ∀ n, BinaryNode n → BinaryNode (levels n)
  node_tree : ∀ n x, (node n x).tree = x.tree
  node_star : ∀ n x y, StarLE (node n x) (node n y) ↔ StarLE x y
  split_prefix : ∀ n x b, (node n x).asWord.append b ≤ (node (n+1) (x.append b)).asWord

namespace BinaryStrongEmbedding
variable (J : BinaryStrongEmbedding)

/-- The data of any full boring scheme form an intrinsic binary embedding. -/
noncomputable def ofScheme (f : BinaryScheme) : BinaryStrongEmbedding :=
  ⟨f.levels,f.levels_strict,f.nodeImage,f.nodeImage_tree,f.nodeImage_star_iff,
    fun _ x b => f.nodeImage_append_above x b⟩

theorem node_injective (n : Nat) : Function.Injective (J.node n) := by
  intro x y he
  apply star_antisymm
  · apply (J.node_star n x y).1
    rw [he]; exact star_refl _
  · apply (J.node_star n y x).1
    rw [he]; exact star_refl _

noncomputable def rootMap : (O).FullExtensionMap B 0 (J.levels 0) :=
  BinaryForestModel.vectorCompletion (s := 0) (h := J.levels 0) id
    (fun x => castNode (Nat.zero_add _).symm (J.node 0 x))
    Function.injective_id
    (by intro x; rw [castNode_tree,J.node_tree]; rfl)
    (by intro x; rw [asWord_cast]; change List.ofFn x.bits <+: _
        have he : List.ofFn x.bits = [] := by apply List.length_eq_zero_iff.mp; simp
        rw [he]; exact List.nil_prefix)
    (by intro x y h; rw [castNode_star,J.node_star]; exact h)

theorem rootMap_agrees (x : BinaryNode 0) :
    ((M).vectorMap J.rootMap x).asWord = (J.node 0 x).asWord := by
  have he := BinaryForestModel.vectorCompletion_agrees (X := BinaryNode 0)
    (s := 0) (h := J.levels 0) id
    (fun x => castNode (Nat.zero_add _).symm (J.node 0 x)) Function.injective_id
    (by intro x; rw [castNode_tree,J.node_tree]; rfl)
    (by intro x; rw [asWord_cast]; change List.ofFn x.bits <+: _
        have he : List.ofFn x.bits = [] := by apply List.length_eq_zero_iff.mp; simp
        rw [he]; exact List.nil_prefix)
    (by intro x y h; rw [castNode_star,J.node_star]; exact h) x
  exact (congrArg asWord he).trans (asWord_cast _ _)

private def boundarySource (n : Nat) (p : BinaryNode n × Bit) : BinaryNode (J.levels n+1) :=
  (J.node n p.1).append p.2

private def boundaryTarget (n : Nat) (p : BinaryNode n × Bit) :
    BinaryNode ((J.levels n+1)+strongGap J.levels n) :=
  castNode (strongGap_eq J.levels J.strictLevels n).symm (J.node (n+1) (p.1.append p.2))

private theorem boundarySource_injective (n : Nat) : Function.Injective (J.boundarySource n) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  have H : (J.node n x,a) = (J.node n y,b) := (splitEquiv (J.levels n)).injective he
  exact Prod.ext (J.node_injective n (congrArg Prod.fst H)) (congrArg (fun p : BinaryNode (J.levels n) × Bit => p.2) H)

private theorem boundary_tree (n : Nat) (p : BinaryNode n × Bit) :
    (J.boundarySource n p).tree = (J.boundaryTarget n p).tree := by
  rw [boundaryTarget,castNode_tree,J.node_tree]
  exact J.node_tree n p.1

private theorem boundary_prefix (n : Nat) (p : BinaryNode n × Bit) :
    (J.boundarySource n p).asWord ≤ (J.boundaryTarget n p).asWord := by
  rw [boundaryTarget,asWord_cast,boundarySource,asWord_append]
  exact J.split_prefix n p.1 p.2

private theorem boundary_star (n : Nat) (p q : BinaryNode n × Bit)
    (h : StarLE (J.boundarySource n p) (J.boundarySource n q)) :
    StarLE (J.boundaryTarget n p) (J.boundaryTarget n q) := by
  rw [boundarySource,boundarySource,append_star_iff,J.node_star] at h
  rw [boundaryTarget,boundaryTarget,castNode_star,J.node_star,append_star_iff]
  exact h

noncomputable def boundaryMap (n : Nat) :
    (O).FullExtensionMap B (J.levels n+1) (strongGap J.levels n) :=
  BinaryForestModel.vectorCompletion (J.boundarySource n) (J.boundaryTarget n)
    (J.boundarySource_injective n) (J.boundary_tree n) (J.boundary_prefix n) (J.boundary_star n)

theorem boundaryMap_agrees (n : Nat) (x : BinaryNode n) (b : Bit) :
    ((M).vectorMap (J.boundaryMap n) ((J.node n x).append b)).asWord =
      (J.node (n+1) (x.append b)).asWord :=
  (congrArg asWord (BinaryForestModel.vectorCompletion_agrees (J.boundarySource n)
    (J.boundaryTarget n) (J.boundarySource_injective n) (J.boundary_tree n)
    (J.boundary_prefix n) (J.boundary_star n) (x,b))).trans (asWord_cast _ _)

/-- Realize the intrinsic embedding as an actual full boring scheme. -/
noncomputable def realize : BinaryScheme :=
  FullScheme.ofMaps J.levels J.strictLevels J.rootMap J.boundaryMap

theorem realize_levels : J.realize.levels = J.levels :=
  FullScheme.ofMaps_levels _ _ _ _

private theorem vectorMap_asWord_congr {s t h k : Nat} (es : s = t) (eh : h = k)
    {F : (O).FullExtensionMap B s h} {G : (O).FullExtensionMap B t k}
    (e : HEq F G) {x : BinaryNode s} {y : BinaryNode t} (ex : HEq x y) :
    ((M).vectorMap F x).asWord = ((M).vectorMap G y).asWord := by
  subst t; subst k
  cases e; cases ex
  rfl

/-- Realization does not modify any of the prescribed binary node images. -/
theorem realize_node_word (n : Nat) (x : BinaryNode n) :
    (J.realize.nodeImage n x).asWord = (J.node n x).asWord := by
  induction n with
  | zero =>
    rw [BinaryScheme.nodeImage,asWord_cast]
    exact (vectorMap_asWord_congr rfl (congrFun J.realize_levels 0)
      (FullScheme.ofMaps_rootMap_heq _ _ _ _) HEq.rfl).trans (J.rootMap_agrees x)
  | succ n ih =>
    obtain ⟨⟨y,b⟩,rfl⟩ := (splitEquiv n).surjective x
    change (J.realize.nodeImage (n+1) (y.append b)).asWord = (J.node (n+1) (y.append b)).asWord
    rw [BinaryScheme.nodeImage_append,asWord_cast]
    have he : HEq ((J.realize.nodeImage n y).append b) ((J.node n y).append b) := by
      apply heq_of_asWord_tree
      · exact (J.realize.nodeImage_tree n y).trans (J.node_tree n y).symm
      · rw [asWord_append,asWord_append,ih]
    exact (vectorMap_asWord_congr (congrArg (·+1) (congrFun J.realize_levels n))
      (congrArg (fun l => strongGap l n) J.realize_levels) (FullScheme.ofMaps_boundaryMap_heq _ _ _ _ n) he).trans
      (J.boundaryMap_agrees n y b)

end BinaryStrongEmbedding

end BoringMilliken.PosetWords
