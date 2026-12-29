import BoringMilliken.AllLevelPaths
import BoringMilliken.AbsoluteFullMap

/-! # Transport of full boring maps to and from all level cones

The cone model uses exactly the ambient indices at every later level.
Transport preserves all endpoints and joint boringness, including the
dependent successor labels. -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FullExtensionMap

/-- Turn any full boring family of paths into the corresponding endpoint map. -/
noncomputable def ofPaths {s h : Nat} (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (hp : P.Boring (fun _ => True) h) : O.FullExtensionMap B s h := by
  let F : O.EndpointMap s h := {
    endpoint := fun a => some (P.node a h)
    descends := by
      intro a z hz
      have he : P.node a h = z := Option.some.inj hz
      subst z
      have ha := O.shifted_root_ancestor B s h (P.node a h)
      rw [(O.shiftedEdges B s).root_node P a h] at ha
      exact ha }
  refine ⟨F,fun a => by simp [EndpointMap.active,F],?_⟩
  apply (F.boring_iff_paths B P (by intro a z hz; exact Option.some.inj hz)).2
  exact P.boring_restrict (fun _ => True) F.active h hp (by intro a ha; trivial)

theorem ofPaths_image {s h : Nat} (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (hp : P.Boring (fun _ => True) h) (a : Fin (O.width s)) :
    (ofPaths P hp).image a = P.node a h :=
  (ofPaths P hp).map.paths_agree B a _ rfl

end FullExtensionMap

variable (O B)

/-- Read ambient tail paths in the actual all-cone forest. -/
noncomputable def allLevelLabelPaths (n s : Nat)
    (P : ((O.toLevelEvolution B).tail (n+s)).PathFamily) :
    (((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).tail s).PathFamily := by
  let A := O.allLevelConeModel B n
  let G := (O.fullTailSelection B n).unconditionedEvolution
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  let he := (congrArg (fun E : LevelEvolution => E.tail s)
    (O.fullTailSelection_evolution B n)).trans ((O.toLevelEvolution B).tail_tail n s)
  let Q : (G.tail s).PathFamily := he.symm ▸ P
  exact (congrArg (fun E : LevelEvolution => E.tail s) A.evolution_eq_relabel).symm ▸
    Q.relabelTail G D e s

/-- The forward transport retains each node index. -/
theorem allLevelLabelPaths_node (n s : Nat)
    (P : ((O.toLevelEvolution B).tail (n+s)).PathFamily)
    (a : Fin (O.width (n+s))) (k : Nat) :
    HEq ((O.allLevelLabelPaths B n s P).node a k) (P.node a k) := by
  let A := O.allLevelConeModel B n
  let G := (O.fullTailSelection B n).unconditionedEvolution
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  let he := (congrArg (fun E : LevelEvolution => E.tail s)
    (O.fullTailSelection_evolution B n)).trans ((O.toLevelEvolution B).tail_tail n s)
  let Q : (G.tail s).PathFamily := he.symm ▸ P
  have hh := transport_path_node (congrArg (fun E : LevelEvolution => E.tail s)
    A.evolution_eq_relabel) (Q.relabelTail G D e s) a a HEq.rfl k
  exact hh.trans (transport_path_node he P a a HEq.rfl k)

/-- Full joint boringness is preserved by the forward transport. -/
theorem allLevelLabelPaths_boring (n s : Nat)
    (P : ((O.toLevelEvolution B).tail (n+s)).PathFamily)
    (h : Nat) (hp : P.Boring (fun _ => True) h) :
    (O.allLevelLabelPaths B n s P).Boring (fun _ => True) h := by
  let A := O.allLevelConeModel B n
  let G := (O.fullTailSelection B n).unconditionedEvolution
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  let he := (congrArg (fun E : LevelEvolution => E.tail s)
    (O.fullTailSelection_evolution B n)).trans ((O.toLevelEvolution B).tail_tail n s)
  let Q : (G.tail s).PathFamily := he.symm ▸ P
  have hQ := transport_path_boring_full he P h hp
  have hR := (Q.relabelTail_boring_iff G D e s (fun _ => True) h).2 hQ
  exact transport_path_boring_full (congrArg (fun E : LevelEvolution => E.tail s)
    A.evolution_eq_relabel) (Q.relabelTail G D e s) h hR

/-- Rebase a full map on an absolute level to its relative cone level. -/
noncomputable def mapToCones (n s h : Nat) (F : O.FullExtensionMap B (n+s) h) :
    (O.allLevelConeModel B n).ordered.FullExtensionMap
      (O.allLevelConeModel B n).boringSystem s h :=
  FullExtensionMap.ofPaths (O.allLevelLabelPaths B n s (F.map.paths B))
    (O.allLevelLabelPaths_boring B n s (F.map.paths B) h F.paths_boring)

/-- Return a full map on the cone forest to its absolute level. -/
noncomputable def mapFromCones (n s h : Nat)
    (F : (O.allLevelConeModel B n).ordered.FullExtensionMap
      (O.allLevelConeModel B n).boringSystem s h) :
    O.FullExtensionMap B (n+s) h :=
  FullExtensionMap.ofPaths (O.allLevelUnlabelPaths B n s (F.map.paths _))
    (O.allLevelUnlabelPaths_boring B n s (F.map.paths _) h F.paths_boring)

theorem mapToCones_image (n s h : Nat) (F : O.FullExtensionMap B (n+s) h)
    (a : Fin (O.width (n+s))) :
    HEq ((O.mapToCones B n s h F).image a) (F.image a) := by
  have hh := FullExtensionMap.ofPaths_image (O.allLevelLabelPaths B n s (F.map.paths B))
    (O.allLevelLabelPaths_boring B n s (F.map.paths B) h F.paths_boring) a
  exact (heq_of_eq hh).trans (O.allLevelLabelPaths_node B n s (F.map.paths B) a h)

theorem mapFromCones_image (n s h : Nat)
    (F : (O.allLevelConeModel B n).ordered.FullExtensionMap
      (O.allLevelConeModel B n).boringSystem s h)
    (a : Fin (O.width (n+s))) :
    HEq ((O.mapFromCones B n s h F).image a) (F.image a) := by
  rw [mapFromCones,FullExtensionMap.ofPaths_image]
  exact O.allLevelUnlabelPaths_node B n s (F.map.paths _) a h

theorem mapFromCones_toCones (n s h : Nat) (F : O.FullExtensionMap B (n+s) h) :
    O.mapFromCones B n s h (O.mapToCones B n s h F) = F := by
  apply FullExtensionMap.ext_image
  funext a
  exact eq_of_heq ((O.mapFromCones_image B n s h _ a).trans (O.mapToCones_image B n s h F a))

theorem mapToCones_fromCones (n s h : Nat)
    (F : (O.allLevelConeModel B n).ordered.FullExtensionMap
      (O.allLevelConeModel B n).boringSystem s h) :
    O.mapToCones B n s h (O.mapFromCones B n s h F) = F := by
  apply FullExtensionMap.ext_image
  funext a
  exact eq_of_heq ((O.mapToCones_image B n s h _ a).trans (O.mapFromCones_image B n s h F a))

/-- The transport is a genuine equivalence on full boring maps. -/
noncomputable def coneFullMapEquiv (n s h : Nat) :
    O.FullExtensionMap B (n+s) h ≃
      (O.allLevelConeModel B n).ordered.FullExtensionMap
        (O.allLevelConeModel B n).boringSystem s h where
  toFun := O.mapToCones B n s h
  invFun := O.mapFromCones B n s h
  left_inv := O.mapFromCones_toCones B n s h
  right_inv := O.mapToCones_fromCones B n s h

end OrderedForest
end BoringMilliken
