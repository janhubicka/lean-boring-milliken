import BoringMilliken.PathComposition
import BoringMilliken.DefaultSuccessors

/-! # Processing finitely many nodes in order

A chosen boring path may be completed on the whole level while earlier
nodes follow their default paths. Iterating this in increasing order is the
finite priority argument used in the one-dimensional base case and, in a
more elaborate setting, in the dimension induction.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Safely complete a single prescribed path. All nodes to its left follow
their default paths, and its own path remains unchanged. -/
theorem complete_single_path (P : E.PathFamily) (a : Fin (E.width 0))
    (h : Nat) (hP : P.Boring (fun x => x = a) h) :
    ∃ Q : E.PathFamily, Q.Boring (fun _ => True) h ∧
      (∀ k ≤ h, Q.node a k = P.node a k) ∧
      (∀ b, b < a → ∀ k ≤ h, Q.node b k = E.defaultPath b k) := by
  let Q := E.completedPaths (P.induced (fun x => x = a))
  have hQ : Q.Boring (fun _ => True) h :=
    P.completed_selection_boring (fun x => x = a) (fun _ => True) h hP
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro k hk
    exact P.completion_agrees (fun x => x = a) a rfl h k hk
  · intro b hba k hk
    have hbefore : ∀ x, x = a → b < x := by intro x hx; simpa [hx] using hba
    induction k with
    | zero => rfl
    | succ k ih =>
        have hstep := P.completion_left (fun x => x = a) b hbefore h k (by omega)
        change Q.node b (k + 1) = _ at hstep
        have hprev : E.walk (P.induced (fun x => x = a)) b k = E.defaultPath b k := ih (by omega)
        rw [hstep, E.defaultPath_step, hprev]
        rfl

/-- Suppose that every selected initial node, after any full boring map,
can be sent to a good node along a boring path, and that default paths
preserve goodness. Then one full boring map makes all selected nodes good.
No independence between choices at different nodes is assumed. -/
theorem finite_priority (A : Fin (E.width 0) → Prop)
    (good : (k : Nat) → Fin (E.width k) → Prop)
    (hdefault : ∀ k (x : Fin (E.width k)), good k x → ∀ h,
      good (k + h) ((E.tail k).defaultPath x h))
    (hchoose : ∀ k (P : E.PathFamily), P.Boring (fun _ => True) k →
      ∀ a, A a → ∃ (h : Nat) (Q : (E.tail k).PathFamily),
        Q.Boring (fun x => x = P.node a k) h ∧
        good (k + h) (Q.node (P.node a k) h)) :
    ∃ (h : Nat) (P : E.PathFamily), P.Boring (fun _ => True) h ∧
      ∀ a, A a → good h (P.node a h) := by
  classical
  have stage : ∀ i, i ≤ E.width 0 → ∃ (h : Nat) (P : E.PathFamily),
      P.Boring (fun _ => True) h ∧
      ∀ a, A a → a.val < i → good h (P.node a h) := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨0, E.completedPaths E.emptyMaps, ?_, ?_⟩
        · intro k hk; omega
        · intro a ha hi; omega
    | succ i ih =>
        intro hibound
        obtain ⟨k, P, hP, hprev⟩ := ih (by omega)
        let a : Fin (E.width 0) := ⟨i, by omega⟩
        by_cases ha : A a
        · obtain ⟨h, Q, hQ, hgood⟩ := hchoose k P hP a ha
          obtain ⟨R, hR, hRa, hRbefore⟩ := (E.tail k).complete_single_path Q (P.node a k) h hQ
          obtain ⟨S, hS, hSend⟩ := E.compose_paths P k R (fun _ => True)
            (fun _ => True) h hP hR
          have hSfull : S.Boring (fun _ => True) (k + h) :=
            S.boring_restrict _ _ _ hS (by intro b hb; exact ⟨trivial, trivial⟩)
          refine ⟨k + h, S, hSfull, ?_⟩
          intro b hb hbindex
          have hend := hSend b ⟨trivial, trivial⟩
          by_cases hbi : b.val < i
          · have hba : b < a := by change b.val < i; exact hbi
            have horder := P.node_order hba k
            rw [hend, hRbefore (P.node b k) horder h (le_refl h)]
            exact hdefault k (P.node b k) (hprev b hb hbi) h
          · have hba : b = a := by apply Fin.ext; change b.val = i; omega
            subst b
            rw [hend, hRa h (le_refl h)]
            exact hgood
        · refine ⟨k, P, hP, ?_⟩
          intro b hb hbindex
          apply hprev b hb
          by_contra hn
          have hba : b = a := by apply Fin.ext; change b.val = i; omega
          exact ha (hba ▸ hb)
  obtain ⟨h, P, hP, hgood⟩ := stage (E.width 0) (le_refl _)
  exact ⟨h, P, hP, fun a ha => hgood a ha a.isLt⟩

end LevelEvolution
end BoringMilliken
