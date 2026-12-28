import BoringMilliken.HomogeneousRestriction
import BoringMilliken.StrongLiftPaths

/-! # Scheduling homogeneous witnesses above a fixed base -/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution) (D : E.ParentEdges)

/-- The data carried by one homogeneous path-family witness. -/
structure HomogeneousWitness {κ : Type u} (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (t : Nat) (c : κ) where
  height : Nat
  paths : (E.tail (m + t)).PathFamily
  boring : paths.Boring (fun _ => True) height
  homogeneous : RootTuple.Homogeneous E D m t height base paths boring
    (colour ((m + t) + height)) c

/-- Choose the data of a homogeneous witness from its existence proof. -/
noncomputable def chooseHomogeneousWitness {κ : Type u}
    (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (t : Nat) (c : κ)
    (h : RootTuple.HasHomogeneous E D m base colour t c) :
    HomogeneousWitness E D m base colour t c := by
  apply Classical.choice
  obtain ⟨h, P, hP, hh⟩ := h
  exact ⟨⟨h, P, hP, hh⟩⟩

section Schedule
variable {κ : Type u} (m : Nat) (base : E.BoringRootTuple m)
  (colour : (n : Nat) → E.BoringRootTuple n → κ) (c : κ)
  (hdense : ∀ t, 0 < t → RootTuple.HasHomogeneous E D m base colour t c)

/-- Choose a witness at offset `k + 1`, which is always above the base. -/
noncomputable def denseWitness (k : Nat) : HomogeneousWitness E D m base colour (k + 1) c :=
  E.chooseHomogeneousWitness D m base colour (k + 1) c (hdense (k + 1) (by omega))

/-- The next source follows the preceding witness endpoint by one level. -/
noncomputable def denseOffset : Nat → Nat
  | 0 => 0
  | n + 1 => denseOffset n +
      (E.denseWitness D m base colour c hdense (denseOffset n)).height + 1

/-- The common selected level reached by the `n`th homogeneous witness. -/
noncomputable def denseSelectedLevel (n : Nat) : Nat :=
  (m + (E.denseOffset D m base colour c hdense n + 1)) +
    (E.denseWitness D m base colour c hdense (E.denseOffset D m base colour c hdense n)).height

theorem denseSelectedLevel_next_source (n : Nat) :
    m + (E.denseOffset D m base colour c hdense (n + 1) + 1) =
      E.denseSelectedLevel D m base colour c hdense n + 1 := by
  unfold denseSelectedLevel
  rw [denseOffset]
  omega

theorem denseSelectedLevel_strict : StrictMono (E.denseSelectedLevel D m base colour c hdense) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hs := E.denseSelectedLevel_next_source D m base colour c hdense n
  change E.denseSelectedLevel D m base colour c hdense n <
    (m + (E.denseOffset D m base colour c hdense (n + 1) + 1)) +
      (E.denseWitness D m base colour c hdense (E.denseOffset D m base colour c hdense (n + 1))).height
  omega

/-- The first homogeneous witness sends the default successor of the base
to a boring root tuple of the common selected colour. -/
noncomputable def denseFirstRoot :
    E.BoringRootTuple (E.denseSelectedLevel D m base colour c hdense 0) := by
  let w := E.denseWitness D m base colour c hdense 0
  let y := RootTuple.defaultImage E (h := 1) base
  exact RootTuple.image E y w.paths w.boring

theorem denseFirstRoot_colour :
    colour (E.denseSelectedLevel D m base colour c hdense 0)
      (E.denseFirstRoot D m base colour c hdense) = c := by
  let w := E.denseWitness D m base colour c hdense 0
  let y := RootTuple.defaultImage E (h := 1) base
  exact w.homogeneous y (RootTuple.image_extends E D base (E.tail m).defaultPathFamily
    ((E.tail m).defaultPathFamily_boring (fun _ => True) 1))

/-- A scheduled gap is exactly the length of the next witness. -/
theorem denseScheduledGap (n : Nat) :
    OrderedForest.strongGap (E.denseSelectedLevel D m base colour c hdense) n =
      (E.denseWitness D m base colour c hdense (E.denseOffset D m base colour c hdense (n + 1))).height := by
  let k := E.denseOffset D m base colour c hdense (n + 1)
  let w := E.denseWitness D m base colour c hdense k
  have hs := E.denseSelectedLevel_next_source D m base colour c hdense n
  have hn : E.denseSelectedLevel D m base colour c hdense (n + 1) = m + (k + 1) + w.height := rfl
  change E.denseSelectedLevel D m base colour c hdense (n + 1) -
    (E.denseSelectedLevel D m base colour c hdense n + 1) = w.height
  omega

/-- The next scheduled witness, transported to start immediately after
the preceding selected level. -/
noncomputable def denseScheduledPath (n : Nat) :
    (E.tail (E.denseSelectedLevel D m base colour c hdense n + 1)).PathFamily := by
  let k := E.denseOffset D m base colour c hdense (n + 1)
  let w := E.denseWitness D m base colour c hdense k
  have he : E.tail (E.denseSelectedLevel D m base colour c hdense n + 1) = E.tail (m + (k + 1)) :=
    congrArg E.tail (E.denseSelectedLevel_next_source D m base colour c hdense n).symm
  exact he.symm ▸ w.paths

theorem denseScheduledPath_boring (n : Nat) :
    (E.denseScheduledPath D m base colour c hdense n).Boring (fun _ => True)
      (OrderedForest.strongGap (E.denseSelectedLevel D m base colour c hdense) n) := by
  let k := E.denseOffset D m base colour c hdense (n + 1)
  let w := E.denseWitness D m base colour c hdense k
  have he : E.tail (E.denseSelectedLevel D m base colour c hdense n + 1) = E.tail (m + (k + 1)) :=
    congrArg E.tail (E.denseSelectedLevel_next_source D m base colour c hdense n).symm
  have hb : (E.denseScheduledPath D m base colour c hdense n).Boring (fun _ => True) w.height :=
    transport_path_boring_full he w.paths w.height w.boring
  have hg : OrderedForest.strongGap (E.denseSelectedLevel D m base colour c hdense) n = w.height :=
    E.denseScheduledGap D m base colour c hdense n
  rw [hg]
  exact hb

private theorem path_node_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {h k : Nat} (he : h = k) : HEq (P.node a h) (P.node a k) := by
  cases he
  rfl

/-- Each scheduled path retains the homogeneous colour above the original
base, with its source and target expressed in the selected-level schedule. -/
theorem denseScheduledPath_homogeneous (n : Nat)
    (y : E.BoringRootTuple (E.denseSelectedLevel D m base colour c hdense n + 1))
    (hy : RootTuple.Extends E D base.1
      (RootTuple.castBoringLevel
        (E.denseSelectedLevel_next_source D m base colour c hdense n).symm y).1) :
    colour (E.denseSelectedLevel D m base colour c hdense (n + 1))
      (RootTuple.castBoringLevel
        (OrderedForest.strongGap_eq (E.denseSelectedLevel D m base colour c hdense)
          (E.denseSelectedLevel_strict D m base colour c hdense) n)
        (RootTuple.image E y (E.denseScheduledPath D m base colour c hdense n)
          (E.denseScheduledPath_boring D m base colour c hdense n))) = c := by
  let L := E.denseSelectedLevel D m base colour c hdense
  let k := E.denseOffset D m base colour c hdense (n + 1)
  let w := E.denseWitness D m base colour c hdense k
  let R := E.denseScheduledPath D m base colour c hdense n
  let hR := E.denseScheduledPath_boring D m base colour c hdense n
  let gap := OrderedForest.strongGap L n
  let hh := OrderedForest.strongGap_eq L (E.denseSelectedLevel_strict D m base colour c hdense) n
  let hs : L n + 1 = m + (k + 1) := (E.denseSelectedLevel_next_source D m base colour c hdense n).symm
  let he : E.tail (L n + 1) = E.tail (m + (k + 1)) := congrArg E.tail hs
  let y' := RootTuple.castBoringLevel hs y
  have hc := w.homogeneous y' hy
  have hg : gap = w.height := E.denseScheduledGap D m base colour c hdense n
  have himage : RootTuple.castBoringLevel hh (RootTuple.image E y R hR) =
      RootTuple.image E y' w.paths w.boring := by
    apply Subtype.ext
    funext a
    apply eq_of_heq
    have hcast := RootTuple.castLevel_apply_heq hh (RootTuple.image E y R hR).1 a
    have hsource := (RootTuple.castLevel_apply_heq hs y.1 a).symm
    have htransport := transport_path_node he w.paths (y.1 a) (y'.1 a) hsource w.height
    exact hcast.trans ((path_node_heq R (y.1 a) hg).trans htransport)
  change colour (L (n + 1)) (RootTuple.image E y' w.paths w.boring) = c at hc
  change colour (L (n + 1)) (RootTuple.castBoringLevel hh (RootTuple.image E y R hR)) = c
  rw [himage]
  exact hc

end Schedule
end LevelEvolution
end BoringMilliken
