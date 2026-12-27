import BoringMilliken.FinitePriority
import BoringMilliken.HomogeneousRestriction
import BoringMilliken.PathFamilyTail
import BoringMilliken.StableColours

/-! # The finite part of the one-dimensional base case

Assuming the colour is stable along defaults and a chosen colour remains
reachable above the base, construct the full homogeneous map. Producing the
default-stable strong subtree and the stable base is separate.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (h : Nat) :
    HEq (E₁.defaultPath a h) (E₂.defaultPath b h) := by
  cases he
  cases hab
  rfl

/-- A boring tuple lies above another if their levels can be aligned and
the parent decoder sends the later tuple to the earlier one. -/
def RootTuple.Below (D : E.ParentEdges) {m n : Nat}
    (x : E.BoringRootTuple m) (y : E.BoringRootTuple n) : Prop :=
  ∃ (t : Nat) (he : n = m + t), RootTuple.Extends E D x.1 (RootTuple.castLevel he y.1)

theorem RootTuple.below_refl (D : E.ParentEdges) {m : Nat} (x : E.BoringRootTuple m) :
    RootTuple.Below E D x x := by
  refine ⟨0, rfl, ?_⟩
  intro a
  rfl

theorem RootTuple.below_trans (D : E.ParentEdges) {m n p : Nat}
    (x : E.BoringRootTuple m) (y : E.BoringRootTuple n) (z : E.BoringRootTuple p)
    (hxy : RootTuple.Below E D x y) (hyz : RootTuple.Below E D y z) :
    RootTuple.Below E D x z := by
  obtain ⟨s, hs, hxy⟩ := hxy
  obtain ⟨t, ht, hyz⟩ := hyz
  subst n
  subst p
  refine ⟨s + t, Nat.add_assoc m s t, ?_⟩
  exact RootTuple.boring_extends_trans E D m s t x y z hxy hyz

/-- Boring tuples at arbitrary levels, ordered by decoded extension. -/
abbrev BoringPoint := Σ n : Nat, E.BoringRootTuple n

@[instance_reducible] def boringPointPreorder (D : E.ParentEdges) : Preorder E.BoringPoint where
  le x y := RootTuple.Below E D x.2 y.2
  le_refl x := RootTuple.below_refl E D x.2
  le_trans x y z hxy hyz := RootTuple.below_trans E D x.2 y.2 z.2 hxy hyz

/-- Stability for a single default successor implies stability for any
finite default path. -/
theorem default_colour_stable_of_step {κ : Type u}
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstep : ∀ n (x : E.BoringRootTuple n),
      colour (n + 1) (RootTuple.defaultImage E (h := 1) x) = colour n x) :
    ∀ n (x : E.BoringRootTuple n) h,
      colour (n + h) (RootTuple.defaultImage E (h := h) x) = colour n x := by
  intro n x h
  induction h with
  | zero =>
      have he : RootTuple.defaultImage E (h := 0) x = x := by
        apply Subtype.ext
        funext a
        rfl
      simp only [Nat.add_zero, he]
  | succ h ih =>
      let z := RootTuple.defaultImage E (h := h) x
      let he : (n + h) + 1 = n + (h + 1) := Nat.add_assoc n h 1
      have himage : RootTuple.castBoringLevel he (RootTuple.defaultImage E (h := 1) z) =
          RootTuple.defaultImage E (h := h + 1) x := by
        apply Subtype.ext
        funext a
        apply eq_of_heq
        have hc := RootTuple.castLevel_apply_heq he (RootTuple.defaultImage E (h := 1) z).1 a
        have hl := (E.tail (n + h)).defaultPath_step (z.1 a) 0
        have hr := (E.tail n).defaultPath_step (x.1 a) h
        change (E.tail (n + h)).defaultPath (z.1 a) 1 =
          E.target (n + h) (z.1 a) ((E.safety (n + h)).defaultChild (z.1 a)) at hl
        change (E.tail n).defaultPath (x.1 a) (h + 1) =
          E.target (n + h) ((E.tail n).defaultPath (x.1 a) h)
            ((E.safety (n + h)).defaultChild ((E.tail n).defaultPath (x.1 a) h)) at hr
        exact hc.trans (heq_of_eq (hl.trans hr.symm))
      rw [← himage, RootTuple.colour_cast E colour he (RootTuple.defaultImage E (h := 1) z)]
      exact (hstep (n + h) z).trans ih

/-- The finite construction in the one-tree base case. The assumptions
state exactly the properties obtained from the preceding stabilization:
default paths preserve colours, and a fixed colour can be reached from
every boring tuple above the chosen base. -/
theorem one_dimensional_homogeneous_of_stable {κ : Type u}
    (D : E.ParentEdges) (hone : E.width 0 = 1) (m : Nat)
    (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (c : κ)
    (hdefault : ∀ n (x : E.BoringRootTuple n) h,
      colour (n + h) (RootTuple.defaultImage E (h := h) x) = colour n x)
    (hreach : ∀ n (x : E.BoringRootTuple n), RootTuple.Below E D base x →
      ∃ (h : Nat) (y : E.BoringRootTuple (n + h)),
        RootTuple.Extends E D x.1 y.1 ∧ colour (n + h) y = c) :
    RootTuple.HasHomogeneous E D m base colour 1 c := by
  classical
  let r : Fin (E.width 0) := ⟨0, by omega⟩
  have hr (a : Fin (E.width 0)) : a = r := by
    apply Fin.ext
    have := a.isLt
    change a.val = 0
    omega
  let s := m + 1
  let F := E.tail s
  let A : Fin (F.width 0) → Prop := fun a =>
    ∃ x : E.BoringRootTuple s, RootTuple.Extends E D base.1 x.1 ∧ x.1 r = a
  let good : (k : Nat) → Fin (F.width k) → Prop := fun k a =>
    ∃ x : E.BoringRootTuple (s + k), x.1 r = a ∧ colour (s + k) x = c
  have hgooddefault : ∀ k (a : Fin (F.width k)), good k a → ∀ h,
      good (k + h) ((F.tail k).defaultPath a h) := by
    intro k a ⟨x, hxa, hxc⟩ h
    let z := RootTuple.defaultImage E (h := h) x
    let he : (s + k) + h = s + (k + h) := Nat.add_assoc s k h
    let z' := RootTuple.castBoringLevel he z
    refine ⟨z', ?_, ?_⟩
    · apply eq_of_heq
      have hz := RootTuple.castLevel_apply_heq he z.1 r
      have hp := defaultPath_evolution_heq (E.tail_tail s k) a (x.1 r)
        (heq_of_eq hxa.symm) h
      exact hz.trans hp.symm
    · rw [RootTuple.colour_cast E colour he z]
      exact (hdefault (s + k) x h).trans hxc
  have hgoodchoose : ∀ k (P : F.PathFamily), P.Boring (fun _ => True) k →
      ∀ a, A a → ∃ (h : Nat) (Q : (F.tail k).PathFamily),
        Q.Boring (fun x => x = P.node a k) h ∧
        good (k + h) (Q.node (P.node a k) h) := by
    intro k P hP a ⟨x, hbx, hxa⟩
    let y := RootTuple.image E x P hP
    have hxy : RootTuple.Extends E D x.1 y.1 := RootTuple.image_extends E D x P hP
    have hby : RootTuple.Below E D base y := by
      refine ⟨1 + k, Nat.add_assoc m 1 k, ?_⟩
      exact RootTuple.boring_extends_trans E D m 1 k base x y hbx hxy
    obtain ⟨h, z, hyz, hzc⟩ := hreach (s + k) y hby
    obtain ⟨R, hRz, hR⟩ := z.2
    have hry : R.node r (s + k) = y.1 r := by
      have hh := D.root_segment R r (s + k) h
      rw [hRz r, hyz r] at hh
      exact hh.symm
    let Q₀ := R.tailCompletion (fun _ => True) (s + k)
    have hQ₀ : Q₀.Boring (fun _ => True) h :=
      R.tailCompletion_boring (fun _ => True) (s + k) h (fun _ => True) hR
    have hQ₀end : Q₀.node (y.1 r) h = z.1 r := by
      rw [← hry]
      exact (R.tailCompletion_node (fun _ => True) (s + k) r trivial h).trans (hRz r)
    let he : F.tail k = E.tail (s + k) := E.tail_tail s k
    let Q : (F.tail k).PathFamily := he.symm ▸ Q₀
    have hQfull : Q.Boring (fun _ => True) h := transport_path_boring_full he Q₀ h hQ₀
    have hnode : P.node a k = y.1 r := by
      change P.node a k = P.node (x.1 r) k
      rw [hxa]
    have hQend : HEq (Q.node (P.node a k) h) (z.1 r) :=
      (transport_path_node he Q₀ (P.node a k) (y.1 r) (heq_of_eq hnode) h).trans
        (heq_of_eq hQ₀end)
    let helev : (s + k) + h = s + (k + h) := Nat.add_assoc s k h
    let z' := RootTuple.castBoringLevel helev z
    refine ⟨h, Q, Q.boring_restrict _ _ _ hQfull (by intro b hb; trivial), z', ?_, ?_⟩
    · apply eq_of_heq
      exact (RootTuple.castLevel_apply_heq helev z.1 r).trans hQend.symm
    · rw [RootTuple.colour_cast E colour helev z]
      exact hzc
  obtain ⟨h, Q, hQ, hgood⟩ := F.finite_priority A good hgooddefault hgoodchoose
  refine ⟨h, Q, hQ, ?_⟩
  intro y hy
  have ha : A (y.1 r) := ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzc⟩ := hgood (y.1 r) ha
  have heq : RootTuple.image E y Q hQ = z := by
    apply Subtype.ext
    funext a
    rw [hr a]
    exact hz.symm
  rw [heq]
  exact hzc

/-- With default-colour stability, finite-colour minimality supplies the
stable base and the finite construction supplies a somewhere-dense map. -/
theorem one_dimensional_somewhereDense_of_defaultStable {κ : Type u} [Fintype κ]
    (D : E.ParentEdges) (hone : E.width 0 = 1)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hdefault : ∀ n (x : E.BoringRootTuple n) h,
      colour (n + h) (RootTuple.defaultImage E (h := h) x) = colour n x) :
    ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous E D m base colour 1 c := by
  classical
  let : Preorder E.BoringPoint := E.boringPointPreorder D
  let colouring : E.BoringPoint → κ := fun p => colour p.1 p.2
  obtain ⟨x₀, hx₀⟩ := E.exists_boring_rootTuple 0
  let p₀ : E.BoringPoint := ⟨0, ⟨x₀, hx₀⟩⟩
  obtain ⟨p, _, hp⟩ := StableColours.exists_stable_upperColours colouring p₀
  let c := colouring p
  have hc : c ∈ StableColours.upperColours colouring p :=
    (StableColours.mem_upperColours colouring p c).2 ⟨p, le_rfl, rfl⟩
  have hreach : ∀ n (x : E.BoringRootTuple n), RootTuple.Below E D p.2 x →
      ∃ (h : Nat) (y : E.BoringRootTuple (n + h)),
        RootTuple.Extends E D x.1 y.1 ∧ colour (n + h) y = c := by
    intro n x hpx
    let q : E.BoringPoint := ⟨n, x⟩
    have hpq : p ≤ q := hpx
    obtain ⟨z, hqz, hzc⟩ := StableColours.stable_colour_reachable colouring hp hpq hc
    obtain ⟨h, he, hext⟩ := hqz
    let y := RootTuple.castBoringLevel he z.2
    refine ⟨h, y, hext, ?_⟩
    rw [RootTuple.colour_cast E colour he z.2]
    exact hzc
  exact ⟨p.1, p.2, c,
    E.one_dimensional_homogeneous_of_stable D hone p.1 p.2 colour c hdefault hreach⟩

/-- The same conclusion assuming only stability under the next default
successor, as in the manuscript. -/
theorem one_dimensional_somewhereDense_of_defaultStep {κ : Type u} [Fintype κ]
    (D : E.ParentEdges) (hone : E.width 0 = 1)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstep : ∀ n (x : E.BoringRootTuple n),
      colour (n + 1) (RootTuple.defaultImage E (h := 1) x) = colour n x) :
    ∃ (m : Nat) (base : E.BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous E D m base colour 1 c :=
  E.one_dimensional_somewhereDense_of_defaultStable D hone colour
    (E.default_colour_stable_of_step colour hstep)

end LevelEvolution
end BoringMilliken
