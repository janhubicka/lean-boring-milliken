import BoringMilliken.ForestConeSelection
import BoringMilliken.AllLevelConeModel
import BoringMilliken.InducedIndependence

/-! # The actual forest of cones above an arbitrary selected finite root set -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))

/-- Every selected root indexes its own full ambient cone, even if several
roots belong to the same original coordinate tree. -/
noncomputable def rootSetConeForest : Forest X.card :=
  fun i => O.allLevelCones s ((OrderedSublevel.ofFinset X).index i)

/-- The selected cone forest embeds into the forest of all roots. -/
noncomputable def rootSetConeEmbed {k : ℕ} (x : (O.rootSetConeForest s X).Level k) :
    (O.allLevelCones s).Level k :=
  ⟨(OrderedSublevel.ofFinset X).index x.1,x.2⟩

theorem rootSetConeEmbed_injective (k : ℕ) :
    Function.Injective (O.rootSetConeEmbed s X (k := k)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i = j := (OrderedSublevel.ofFinset X).injective (congrArg Sigma.fst h)
  subst j
  have hh : x = y := eq_of_heq (Sigma.mk.inj h).2
  subst y
  rfl

theorem rootSetConeEmbed_ancestor_iff {k l : ℕ}
    (x : (O.rootSetConeForest s X).Level k) (y : (O.rootSetConeForest s X).Level l) :
    (O.allLevelCones s).Ancestor (O.rootSetConeEmbed s X x) (O.rootSetConeEmbed s X y) ↔
      (O.rootSetConeForest s X).Ancestor x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  constructor
  · rintro ⟨h,hh⟩
    have hij : i = j := (OrderedSublevel.ofFinset X).injective h
    subst j
    exact ⟨rfl,hh⟩
  · rintro ⟨h,hh⟩
    change i = j at h
    subst j
    exact ⟨rfl,hh⟩

/-- A full-cone node whose root is selected has a unique selected-cone
preimage. -/
theorem rootSetConeEmbed_exists {k : ℕ} (y : (O.allLevelCones s).Level k)
    (hy : y.1 ∈ X) : ∃ x, O.rootSetConeEmbed s X x = y := by
  rcases y with ⟨j,y⟩
  obtain ⟨i,hi⟩ := (OrderedSublevel.mem_range_ofFinset X j).2 hy
  let z : ∀ j' : Fin (O.width s), j' = j →
      {x : O.allLevelCones s j' // (O.allLevelCones s j').level x = k} :=
    fun j' h => h.symm ▸ y
  refine ⟨⟨i,z _ hi⟩,?_⟩
  change (⟨(OrderedSublevel.ofFinset X).index i,z _ hi⟩ :
    (O.allLevelCones s).Level k) = ⟨j,y⟩
  generalize he : (OrderedSublevel.ofFinset X).index i = j' at hi ⊢
  cases hi
  rfl

local notation "D" => O.shiftedEdges B s
set_option quotPrecheck false
local notation "F" => (O.shiftedEdges B s).rootSetFreeCones X

/-- The all-cone enumeration labels a node by its actual ancestor root. -/
theorem allLevelConeEnum_root (k : ℕ) (i : Fin (O.width (s+k))) :
    (O.allLevelConeEnum B s k i).1 = (D).root k i := by
  apply (O.enum s).injective
  apply T.ancestor_unique _ _ (O.enum (s+k) i)
  · have h := O.allLevelConeValue_ancestor s k (O.allLevelConeEnum B s k i)
    rwa [O.allLevelConeEnum_value B s k i] at h
  · exact O.shifted_root_ancestor B s k i

/-- The full cone index of a node in a selected cone belongs to the free
sublevel, by uniqueness of the ambient ancestor. -/
theorem rootSetConeEmbed_selected (k : ℕ) (x : (O.rootSetConeForest s X).Level k) :
    (O.allLevelConeEnum B s k).symm (O.rootSetConeEmbed s X x) ∈ (D).rootSetNodes X k := by
  apply ((D).mem_rootSetNodes X k _).2
  rw [← O.allLevelConeEnum_root B s k,Equiv.apply_symm_apply]
  exact (OrderedSublevel.mem_range_ofFinset X _).1 ⟨x.1,rfl⟩

/-- Read a selected-cone node as its original ordered free index. -/
noncomputable def rootSetConeIndex (k : ℕ) (x : (O.rootSetConeForest s X).Level k) :
    Fin ((F).width k) :=
  Classical.choose ((OrderedSublevel.mem_range_ofFinset ((D).rootSetNodes X k) _).2
    (O.rootSetConeEmbed_selected B s X k x))

theorem rootSetConeIndex_spec (k : ℕ) (x : (O.rootSetConeForest s X).Level k) :
    ((F).index k).index (O.rootSetConeIndex B s X k x) =
      (O.allLevelConeEnum B s k).symm (O.rootSetConeEmbed s X x) :=
  Classical.choose_spec ((OrderedSublevel.mem_range_ofFinset ((D).rootSetNodes X k) _).2
    (O.rootSetConeEmbed_selected B s X k x))

/-- The ordered free level and the actual selected cone level are
bijective. No one-root-per-component restriction is used. -/
noncomputable def rootSetConeEnum (k : ℕ) :
    Fin ((F).width k) ≃ (O.rootSetConeForest s X).Level k := by
  apply Equiv.symm
  apply Equiv.ofBijective (O.rootSetConeIndex B s X k)
  constructor
  · intro x y he
    apply O.rootSetConeEmbed_injective s X k
    apply (O.allLevelConeEnum B s k).symm.injective
    rw [← O.rootSetConeIndex_spec B s X k x,← O.rootSetConeIndex_spec B s X k y,he]
  · intro i
    let j := ((F).index k).index i
    let y := O.allLevelConeEnum B s k j
    have hy : y.1 ∈ X := (O.allLevelConeEnum_root B s k j).symm ▸
      (D).rootSetIndex_root X k i
    obtain ⟨x,hx⟩ := O.rootSetConeEmbed_exists s X y hy
    refine ⟨x,?_⟩
    apply ((F).index k).injective
    rw [O.rootSetConeIndex_spec B s X k x,hx]
    exact (O.allLevelConeEnum B s k).symm_apply_apply j

theorem rootSetConeEnum_embed (k : ℕ) (i : Fin ((F).width k)) :
    O.rootSetConeEmbed s X (O.rootSetConeEnum B s X k i) =
      O.allLevelConeEnum B s k (((F).index k).index i) := by
  apply (O.allLevelConeEnum B s k).symm.injective
  rw [← O.rootSetConeIndex_spec B s X k]
  have hi : O.rootSetConeIndex B s X k (O.rootSetConeEnum B s X k i) = i :=
    (O.rootSetConeEnum B s X k).symm_apply_apply i
  exact (congrArg ((F).index k).index hi).trans
    ((O.allLevelConeEnum B s k).symm_apply_apply (((F).index k).index i)).symm

theorem rootSetConeEnum_ambient (k : ℕ) (i : Fin ((F).width k)) :
    O.allLevelConeValue s k (O.rootSetConeEmbed s X (O.rootSetConeEnum B s X k i)) =
      O.enum (s+k) (((F).index k).index i) := by
  rw [O.rootSetConeEnum_embed B s X k i]
  exact O.allLevelConeEnum_value B s k (((F).index k).index i)

/-- Every actual free edge is ancestry in the selected cone forest. -/
theorem rootSetConeEnum_target_ancestor (k : ℕ) (i : Fin ((F).width k))
    (v : (F).unconditionedEvolution.child k i) :
    (O.rootSetConeForest s X).Ancestor (O.rootSetConeEnum B s X k i)
      (O.rootSetConeEnum B s X (k+1) ((F).unconditionedEvolution.target k i v)) := by
  apply (O.rootSetConeEmbed_ancestor_iff s X _ _).1
  apply (O.allLevelConeValue_ancestor_iff s _ _).2
  rw [O.rootSetConeEnum_ambient B s X k i,
    O.rootSetConeEnum_ambient B s X (k+1) ((F).unconditionedEvolution.target k i v)]
  have he := (F).target_index k i v
  change ((F).index (k+1)).index ((F).unconditionedEvolution.target k i v) =
    ((O.toLevelEvolution B).tail s).target k (((F).index k).index i) v at he
  rw [he]
  have hn := O.target_node B (s+k) (((F).index k).index i) v
  have hh : T.Ancestor (O.enum (s+k) (((F).index k).index i))
      (T.nextNode (O.enum (s+k) (((F).index k).index i)) v) := T.ancestor_next _ v
  exact hn.symm ▸ hh

/-- The actual arbitrary-root-set cone model for the existing completion
and protected graft machinery. -/
noncomputable def rootSetConeModel : (F).ForestModel X.card where
  forest := O.rootSetConeForest s X
  enum := O.rootSetConeEnum B s X
  target_ancestor := O.rootSetConeEnum_target_ancestor B s X
  target_injective := by
    intro k i a b hab
    apply O.target_child_injective B (s+k) (((F).index k).index i)
    exact ((F).target_index k i a).symm.trans
      ((congrArg ((F).index (k+1)).index hab).trans ((F).target_index k i b))

/-- Independence on the ambient forest passes to the arbitrary-root
selected cone forest, including multiple roots in the same original tree. -/
theorem rootSetConeModel_independent (hI : ∀ j, (B j).Independent) (k : ℕ) :
    ((O.rootSetConeModel B s X).boringSystem k).Independent := by
  apply OrderedSafety.independent_transport
  change ((B (s+k)).select ((F).index k)).Independent
  exact OrderedSafety.independent_select _ (hI _) _

end OrderedForest
end BoringMilliken
