import BoringMilliken.ForestEndpoints

/-! # Reading ambient path families in each forest coordinate -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem pathNode_exists (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (i : Fin d) (x : T i) (hx : (T i).level x = s) :
    ∃ (z : T i) (hz : (T i).level z = s + h), x ≤ z ∧
      O.enum (s + h) (P.node ((O.enum s).symm ⟨i, ⟨x, hx⟩⟩) h) = ⟨i, ⟨z, hz⟩⟩ := by
  let a := (O.enum s).symm ⟨i, ⟨x, hx⟩⟩
  have hr := (O.shiftedEdges B s).root_node P a h
  have ha := O.shifted_root_ancestor B s h (P.node a h)
  rw [hr] at ha
  have he : O.enum s a = ⟨i, ⟨x, hx⟩⟩ := (O.enum s).apply_symm_apply _
  rw [he] at ha
  rcases hz : O.enum (s + h) (P.node a h) with ⟨j, ⟨z, hlevel⟩⟩
  rw [hz] at ha
  rcases ha with ⟨hij, hxz⟩
  cases hij
  exact ⟨z, hlevel, hxz, rfl⟩

/-- The actual endpoint in a fixed tree of a forest path family. -/
noncomputable def forestPathNode (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (i : Fin d) (x : T i) (hx : (T i).level x = s) : T i :=
  Classical.choose (O.pathNode_exists B s h P i x hx)

/-- The endpoint has the prescribed level, extends the source, and is
exactly the endpoint selected by the original indexed path. -/
theorem forestPathNode_spec (s h : Nat)
    (P : ((O.toLevelEvolution B).tail s).PathFamily)
    (i : Fin d) (x : T i) (hx : (T i).level x = s) :
    ∃ hz : (T i).level (O.forestPathNode B s h P i x hx) = s + h,
      x ≤ O.forestPathNode B s h P i x hx ∧
      O.enum (s + h) (P.node ((O.enum s).symm ⟨i, ⟨x, hx⟩⟩) h) =
        ⟨i, ⟨O.forestPathNode B s h P i x hx, hz⟩⟩ :=
  Classical.choose_spec (O.pathNode_exists B s h P i x hx)

end OrderedForest
end BoringMilliken
