import BoringMilliken.DefaultStrongTree

/-! # Default paths preserve boring nodes -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

private theorem enum_single_heq {s t : Nat} (he : s = t) (x : U)
    (hx : U.level x = s) (hy : U.level x = t) :
    HEq ((O.enum s).symm ⟨0, ⟨x, hx⟩⟩) ((O.enum t).symm ⟨0, ⟨x, hy⟩⟩) := by
  cases he
  rfl

private theorem singleton_product_index (x : U)
    (a : Fin (((O.toLevelEvolution B).tail 0).width 0)) :
    HEq (O.productToRoot B (h := U.level x) (singletonProduct U x) a)
      ((O.enum (U.level x)).symm ⟨0, ⟨x, rfl⟩⟩) := by
  have hi : O.rootIndexEquiv a = 0 := by
    apply Fin.ext
    have h := (O.rootIndexEquiv a).isLt
    omega
  change HEq ((O.enum (0 + U.level x)).symm
    ⟨O.rootIndexEquiv a, (singletonProduct U x) (O.rootIndexEquiv a)⟩)
    ((O.enum (U.level x)).symm ⟨0, ⟨x, rfl⟩⟩)
  rw [hi]
  exact O.enum_single_heq (Nat.zero_add (U.level x)) x (by simp) rfl

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (h : Nat) :
    HEq (E₁.defaultPath a h) (E₂.defaultPath b h) := by
  cases he
  cases hab
  rfl

private theorem path_node_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {m n : Nat} (he : m = n) : HEq (P.node a m) (P.node a n) := by
  cases he
  rfl

/-- Following original default successors from a boring ambient node keeps
it boring. No independence between nodes is assumed. -/
theorem defaultNode_boring (x : U) (h : Nat) (hx : O.NodeBoring B x) :
    O.NodeBoring B (O.defaultNode B (U.level x) x rfl h) := by
  let E := O.toLevelEvolution B
  let F := E.tail 0
  let n := U.level x
  let a := (O.enum n).symm ⟨0, ⟨x, rfl⟩⟩
  let z := O.defaultNode B n x rfl h
  let q := ((E.tail n).defaultPath a h)
  have hz : U.level z = n + h := O.defaultNode_level B n x rfl h
  obtain ⟨P, hPnode, hP⟩ := hx
  let Q := ((F.tail n).defaultPathFamily)
  have hQ : Q.Boring (fun _ => True) h := (F.tail n).defaultPathFamily_boring (fun _ => True) h
  obtain ⟨R, hR, hRend⟩ := F.compose_paths P n Q (fun _ => True) (fun _ => True) h hP hQ
  have hRfull : R.Boring (fun _ => True) (n + h) :=
    R.boring_restrict _ _ _ hR (by intro b hb; exact ⟨trivial, trivial⟩)
  have hRz : R.Boring (fun _ => True) (U.level z) := by rw [hz]; exact hRfull
  refine ⟨R, ?_, hRz⟩
  intro b
  have hstart : HEq (P.node b n) a := by
    exact (heq_of_eq (hPnode b)).trans (O.singleton_product_index B x b)
  have he : F.tail n = E.tail n := by
    exact (E.tail_tail 0 n).trans (congrArg E.tail (Nat.zero_add n))
  have hq : HEq (Q.node (P.node b n) h) q :=
    defaultPath_evolution_heq he (P.node b n) a hstart h
  have hend : HEq (R.node b (n + h)) q :=
    (heq_of_eq (hRend b ⟨trivial, trivial⟩)).trans hq
  have hidx : (O.enum (n + h)).symm ⟨0, ⟨z, hz⟩⟩ = q :=
    O.singletonEnum_inverse (n + h) q
  have htarget : HEq (O.productToRoot B (h := U.level z) (singletonProduct U z) b) q :=
    (O.singleton_product_index B z b).trans
      ((O.enum_single_heq hz z rfl hz).trans (heq_of_eq hidx))
  apply eq_of_heq
  exact (path_node_heq R b hz).trans (hend.trans htarget.symm)

end OrderedForest
end BoringMilliken
