import BoringMilliken.AllLevelCones
import BoringMilliken.FreeConeForest
import BoringMilliken.RelabelDefaultStability

/-! # The shifted evolution realized by all level cones

The original tail above level `n` is realized by the actual forest of all
cones there. Its level order and dependent successor labels are inherited
from the original forest, without assuming independent boring choices.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem safety_ext {m : Nat} {C : Fin m → Type} (A B : OrderedSafety C)
    (hbor : A.boring = B.boring) (hsafe : A.safe = B.safe) : A = B := by
  cases A
  cases B
  cases hbor
  cases hsafe
  rfl

private theorem defaultPath_heq {E₁ E₂ : LevelEvolution} (h : E₁ = E₂)
    (x : Fin (E₁.width 0)) (y : Fin (E₂.width 0)) (hxy : HEq x y) (k : Nat) :
    HEq (E₁.defaultPath x k) (E₂.defaultPath y k) := by
  cases h
  cases hxy
  rfl

/-- Select every node of the original evolution from level `n` onwards. -/
noncomputable def fullTailSelection (n : Nat) : ((O.toLevelEvolution B).tail n).FreeConeSelection where
  width k := O.width (n + k)
  index _ := ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩
  child_closed k i v := ⟨((O.toLevelEvolution B).tail n).target k i v, rfl⟩
  predecessor k j := ⟨(O.shiftedEdges B n).parent k j, (O.shiftedEdges B n).child k j,
    (O.shiftedEdges B n).target_eq k j⟩

/-- Enumerate the actual cone forest by the original later-level indices. -/
noncomputable def allLevelConeEnum (n k : Nat) :
    Fin (O.width (n + k)) ≃ (O.allLevelCones n).Level k :=
  (O.enum (n + k)).trans (O.allLevelConeEquiv B n k).symm

@[simp] theorem allLevelConeEnum_value (n k : Nat) (i : Fin (O.width (n + k))) :
    O.allLevelConeValue n k (O.allLevelConeEnum B n k i) = O.enum (n + k) i := by
  change (O.allLevelConeEquiv B n k) ((O.allLevelConeEquiv B n k).symm (O.enum (n + k) i)) = _
  exact (O.allLevelConeEquiv B n k).apply_symm_apply _

/-- Every original tail edge is an edge of the actual all-cone forest. -/
theorem allLevelConeEnum_target_ancestor (n k : Nat)
    (i : Fin ((O.fullTailSelection B n).width k))
    (v : (O.fullTailSelection B n).unconditionedEvolution.child k i) :
    (O.allLevelCones n).Ancestor (O.allLevelConeEnum B n k i)
      (O.allLevelConeEnum B n (k + 1)
        ((O.fullTailSelection B n).unconditionedEvolution.target k i v)) := by
  let F := O.fullTailSelection B n
  apply (O.allLevelConeValue_ancestor_iff n _ _).2
  rw [O.allLevelConeEnum_value B n k i]
  let z : Fin (O.width (n + (k + 1))) := F.unconditionedEvolution.target k i v
  have he : O.allLevelConeValue n (k + 1) (O.allLevelConeEnum B n (k + 1) z) =
      O.enum (n + (k + 1)) z := O.allLevelConeEnum_value B n (k + 1) z
  have ht := F.target_index k i v
  change F.unconditionedEvolution.target k i v =
    ((O.toLevelEvolution B).tail n).target k i v at ht
  have hn := O.target_node B (n + k) i v
  change O.enum (n + (k + 1)) (((O.toLevelEvolution B).tail n).target k i v) =
    T.nextNode (O.enum (n + k) i) v at hn
  have hanc : T.Ancestor (O.enum (n + k) i) (O.enum (n + (k + 1)) z) := by
    change T.Ancestor (O.enum (n + k) i)
      (O.enum (n + (k + 1)) (F.unconditionedEvolution.target k i v))
    rw [ht, hn]
    exact T.ancestor_next (O.enum (n + k) i) v
  exact he.symm ▸ hanc

/-- The entire original tail has an actual ordered-forest realization. -/
noncomputable def allLevelConeModel (n : Nat) :
    (O.fullTailSelection B n).ForestModel (O.width n) where
  forest := O.allLevelCones n
  enum := O.allLevelConeEnum B n
  target_ancestor := O.allLevelConeEnum_target_ancestor B n
  target_injective := by
    intro k i a b hab
    apply O.target_child_injective B (n + k) i
    let F := O.fullTailSelection B n
    have ha := F.target_index k i a
    have hb := F.target_index k i b
    change F.unconditionedEvolution.target k i a =
      ((O.toLevelEvolution B).tail n).target k i a at ha
    change F.unconditionedEvolution.target k i b =
      ((O.toLevelEvolution B).tail n).target k i b at hb
    exact ha.symm.trans (hab.trans hb)

/-- Selecting every tail node leaves the original boringness predicate
unchanged. -/
theorem fullTailSelection_boring_iff (n k : Nat)
    (f : Prescription (fun i : Fin ((O.fullTailSelection B n).width k) =>
      (O.fullTailSelection B n).unconditionedEvolution.child k i)) :
    ((O.fullTailSelection B n).unconditionedEvolution.safety k).boring f ↔
      (((O.toLevelEvolution B).tail n).safety k).boring f := by
  let F := O.fullTailSelection B n
  have hlift : f.liftSublevel (F.index k) = f := by
    funext i
    exact Prescription.liftSublevel_selected (F.index k) f i
  change (((O.toLevelEvolution B).tail n).safety k).boring
    (Prescription.empty.overlay (f.liftSublevel (F.index k))) ↔ _
  change (((O.toLevelEvolution B).tail n).safety k).boring
    (f.liftSublevel (F.index k)) ↔ _
  exact Iff.of_eq (congrArg (((O.toLevelEvolution B).tail n).safety k).boring hlift)

/-- Selecting every tail node also preserves the original safe-choice
operation, and hence the whole ordered safety structure. -/
theorem fullTailSelection_safety (n k : Nat) :
    (O.fullTailSelection B n).unconditionedEvolution.safety k =
      ((O.toLevelEvolution B).tail n).safety k := by
  let F := O.fullTailSelection B n
  let E := (O.toLevelEvolution B).tail n
  apply safety_ext
  · funext f
    exact propext (O.fullTailSelection_boring_iff B n k f)
  · funext i f
    have hlift : f.liftSublevel (F.index k) = f := by
      funext j
      exact Prescription.liftSublevel_selected (F.index k) f j
    change (E.safety k).safe i
      ((Prescription.empty.before i).overlay (f.liftSublevel (F.index k))) =
        (E.safety k).safe i f
    have hbefore : (Prescription.empty : Prescription (E.child k)).before i = Prescription.empty := by
      funext j
      simp [Prescription.before, Prescription.restrict, Prescription.empty]
    have he : (Prescription.empty.before i).overlay (f.liftSublevel (F.index k)) = f := by
      have h1 := congrArg (fun p : Prescription (E.child k) => p.overlay (f.liftSublevel (F.index k))) hbefore
      have h2 : (Prescription.empty : Prescription (E.child k)).overlay (f.liftSublevel (F.index k)) =
          f.liftSublevel (F.index k) := rfl
      exact h1.trans (h2.trans hlift)
    exact congrArg ((E.safety k).safe i) he

/-- The full selection recovers the original tail, including its given
ordered safe choices and not just the family of boring maps. -/
theorem fullTailSelection_evolution (n : Nat) :
    (O.fullTailSelection B n).unconditionedEvolution = (O.toLevelEvolution B).tail n := by
  let F := O.fullTailSelection B n
  let E := (O.toLevelEvolution B).tail n
  have ht : (fun k i v => F.unconditionedEvolution.target k i v) =
      (fun k i v => E.target k i v) := by
    funext k i v
    exact F.target_index k i v
  have hs : (fun k => F.unconditionedEvolution.safety k) = (fun k => E.safety k) := by
    funext k
    exact O.fullTailSelection_safety B n k
  change LevelEvolution.mk _ _ _ _ _ = LevelEvolution.mk _ _ _ _ _
  congr 1

/-- The realized all-cone forest has exactly the original tail's safety
predicate, after the canonical dependent relabelling of its children. -/
theorem allLevelConeModel_boring_iff (n k : Nat)
    (f : Prescription (fun i : Fin ((O.allLevelConeModel B n).ordered.width k) =>
      (O.allLevelConeModel B n).ordered.Child k i)) :
    ((O.allLevelConeModel B n).boringSystem k).boring f ↔
      (((O.toLevelEvolution B).tail n).safety k).boring
        (Prescription.mapChildren (fun i => ((O.allLevelConeModel B n).childEquiv k i).symm) f) := by
  change ((O.fullTailSelection B n).unconditionedEvolution.safety k).boring
      (Prescription.mapChildren (fun i => ((O.allLevelConeModel B n).childEquiv k i).symm) f) ↔ _
  exact O.fullTailSelection_boring_iff B n k _

/-- Default paths at every later level of the all-cone forest are the
original ambient tail defaults, at exactly the same node indices. -/
theorem allLevelConeModel_defaultPath (n s h : Nat) (x : Fin (O.width (n + s))) :
    (((O.allLevelConeModel B n).ordered.toLevelEvolution (O.allLevelConeModel B n).boringSystem).tail s).defaultPath x h =
      (((O.toLevelEvolution B).tail n).tail s).defaultPath x h := by
  let A := O.allLevelConeModel B n
  let G := (O.fullTailSelection B n).unconditionedEvolution
  let D := fun k i => A.ordered.Child k i
  let e := fun k i => A.childEquiv k i
  have ha := defaultPath_heq (congrArg (fun E : LevelEvolution => E.tail s) A.evolution_eq_relabel)
    x x HEq.rfl h
  have hb : ((G.relabel D e).tail s).defaultPath x h = (G.tail s).defaultPath x h :=
    (G.tail s).relabel_defaultPath (fun k i => D (s + k) i) (fun k i => e (s + k) i) x h
  have hc := defaultPath_heq (congrArg (fun E : LevelEvolution => E.tail s)
    (O.fullTailSelection_evolution B n)) x x HEq.rfl h
  exact eq_of_heq (ha.trans ((heq_of_eq hb).trans hc))

end OrderedForest
end BoringMilliken
