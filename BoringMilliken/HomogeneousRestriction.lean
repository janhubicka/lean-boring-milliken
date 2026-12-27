import BoringMilliken.RootPrefix
import BoringMilliken.HLDiagonal

namespace BoringMilliken
namespace LevelEvolution

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

/-- Move a root tuple across an equality of its level indices. -/
def RootTuple.castLevel {E : LevelEvolution} {m n : Nat} (h : m = n)
    (x : E.RootTuple m) : E.RootTuple n := h ▸ x

theorem RootTuple.castLevel_apply_heq {E : LevelEvolution} {m n : Nat} (h : m = n)
    (x : E.RootTuple m) (a : Fin (E.width 0)) :
    HEq ((RootTuple.castLevel h x) a) (x a) := by
  cases h
  rfl

def RootTuple.castBoringLevel {E : LevelEvolution} {m n : Nat} (h : m = n)
    (x : E.BoringRootTuple m) : E.BoringRootTuple n :=
  ⟨RootTuple.castLevel h x.1, by cases h; exact x.2⟩

/-- Coordinatewise extension through two levels is transitive, provided the
last tuple is boring. -/
theorem RootTuple.boring_extends_trans (E : LevelEvolution) (D : E.ParentEdges)
    (m s t : Nat) (x : E.BoringRootTuple m) (y : E.BoringRootTuple (m + s))
    (z : E.BoringRootTuple ((m + s) + t))
    (hxy : RootTuple.Extends E D x.1 y.1)
    (hyz : RootTuple.Extends E D y.1 z.1) :
    RootTuple.Extends E (m := m) (h := s + t) D x.1
      (RootTuple.castLevel (Nat.add_assoc m s t) z.1) := by
  obtain ⟨P, hp, _⟩ := z.2
  intro a
  have hyP : P.node a (m + s) = y.1 a := by
    have hh := D.root_segment P a (m + s) t
    rw [hp a, hyz a] at hh
    exact hh.symm
  have hxP : P.node a m = x.1 a := by
    have hh := D.root_segment P a m s
    rw [hyP, hxy a] at hh
    exact hh.symm
  have hzP : P.node a (m + (s + t)) =
      (RootTuple.castLevel (Nat.add_assoc m s t) z.1) a := by
    have hn : HEq (P.node a (m + (s + t))) (P.node a ((m + s) + t)) :=
      dependent_heq (P.node a) (Nat.add_assoc m s t).symm
    have hz := RootTuple.castLevel_apply_heq (Nat.add_assoc m s t) z.1 a
    exact eq_of_heq (hn.trans ((heq_of_eq (hp a)).trans hz.symm))
  have hh := D.root_segment P a m (s + t)
  rw [hzP] at hh
  exact hh.trans hxP

/-- The boring image of a tuple under the full family of default paths. -/
noncomputable def RootTuple.defaultImage (E : LevelEvolution) {m h : Nat}
    (x : E.BoringRootTuple m) : E.BoringRootTuple (m + h) :=
  RootTuple.image E x (E.tail m).defaultPathFamily
    ((E.tail m).defaultPathFamily_boring (fun _ => True) h)

/-- Extending a boring tuple by defaults keeps it above any boring base
which was already below the original tuple. -/
theorem RootTuple.default_image_extends_base (E : LevelEvolution) (D : E.ParentEdges)
    (m s t : Nat) (x : E.BoringRootTuple m) (y : E.BoringRootTuple (m + s))
    (hxy : RootTuple.Extends E D x.1 y.1) :
    RootTuple.Extends E (m := m) (h := s + t) D x.1
      (RootTuple.castLevel (Nat.add_assoc m s t) (RootTuple.defaultImage E (h := t) y).1) := by
  apply RootTuple.boring_extends_trans E D m s t x y (RootTuple.defaultImage E (h := t) y) hxy
  exact RootTuple.default_image_extends E D (m := m + s) (h := t) y

/-- The default image with its level expressed relative to the fixed base. -/
noncomputable def RootTuple.defaultImageAbove (E : LevelEvolution) (m s t : Nat)
    (y : E.BoringRootTuple (m + s)) : E.BoringRootTuple (m + (s + t)) :=
  RootTuple.castBoringLevel (Nat.add_assoc m s t) (RootTuple.defaultImage E (h := t) y)

theorem RootTuple.defaultImageAbove_extends (E : LevelEvolution) (D : E.ParentEdges)
    (m s t : Nat) (x : E.BoringRootTuple m) (y : E.BoringRootTuple (m + s))
    (hxy : RootTuple.Extends E D x.1 y.1) :
    RootTuple.Extends E D x.1 (RootTuple.defaultImageAbove E m s t y).1 :=
  RootTuple.default_image_extends_base E D m s t x y hxy

/-- A homogeneous map remains homogeneous on the boring tuples first
extended to its domain along default paths. -/
theorem RootTuple.homogeneous_default_image {κ : Type u} (E : LevelEvolution) (D : E.ParentEdges)
    (m s t h : Nat) (base : E.BoringRootTuple m)
    (Q : (E.tail (m + (s + t))).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (colour : E.BoringRootTuple ((m + (s + t)) + h) → κ) (c : κ)
    (hh : RootTuple.Homogeneous E D m (s + t) h base Q hQ colour c)
    (y : E.BoringRootTuple (m + s)) (hy : RootTuple.Extends E D base.1 y.1) :
    colour (RootTuple.image E (RootTuple.defaultImageAbove E m s t y) Q hQ) = c := by
  apply hh
  exact RootTuple.defaultImageAbove_extends E D m s t base y hy

/-- Reindex an individual level node across an equality of levels. -/
def castIndex (E : LevelEvolution) {m n : Nat} (h : m = n)
    (x : Fin (E.width m)) : Fin (E.width n) := h ▸ x

theorem castIndex_heq (E : LevelEvolution) {m n : Nat} (h : m = n)
    (x : Fin (E.width m)) : HEq (castIndex E h x) x := by
  cases h
  rfl

/-- Transport a full boring path family across equality of level systems. -/
theorem transport_path_boring_full {E₁ E₂ : LevelEvolution} (hE : E₁ = E₂)
    (Q : E₂.PathFamily) (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    (hE.symm ▸ Q).Boring (fun _ => True) h := by
  cases hE
  exact hQ

/-- Compose default paths with an arbitrary full boring path map. The
constructed full map has precisely the intended endpoints. -/
theorem compose_default_paths (E : LevelEvolution) (m s t h : Nat)
    (Q : (E.tail (m + (s + t))).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    ∃ (R : (E.tail (m + s)).PathFamily), ∃ (_ : R.Boring (fun _ => True) (t + h)),
      ∀ a : Fin (E.width (m + s)),
        HEq (R.node a (t + h))
          (Q.node (castIndex E (Nat.add_assoc m s t)
            ((E.tail (m + s)).defaultPath a t)) h) := by
  let F := E.tail (m + s)
  let P := F.defaultPathFamily
  have hE : F.tail t = E.tail (m + (s + t)) := by
    simpa only [F, Nat.add_assoc] using E.tail_tail (m + s) t
  let Q₀ : (F.tail t).PathFamily := hE.symm ▸ Q
  have hQ₀ : Q₀.Boring (fun _ => True) h := transport_path_boring_full hE Q h hQ
  obtain ⟨R, hR, hends⟩ := F.compose_paths P t Q₀ (fun _ => True) (fun _ => True) h
    (F.defaultPathFamily_boring (fun _ => True) t) hQ₀
  have hfull : R.Boring (fun _ => True) (t + h) :=
    R.boring_restrict _ _ _ hR (by intro a ha; exact ⟨trivial, trivial⟩)
  refine ⟨R, hfull, ?_⟩
  intro a
  have ha : F.compDomain P t (fun _ => True) (fun _ => True) a := ⟨trivial, trivial⟩
  have hstart : HEq (P.node a t)
      (castIndex E (Nat.add_assoc m s t) ((E.tail (m + s)).defaultPath a t)) :=
    (castIndex_heq E (Nat.add_assoc m s t) ((E.tail (m + s)).defaultPath a t)).symm
  exact (heq_of_eq (hends a ha)).trans
    (transport_path_node hE Q _ _ hstart h)

/-- Restrict a homogeneous full boring map to an earlier level by following
default paths first. The resulting full boring map has the same homogeneous
color above the same base. -/
theorem RootTuple.homogeneous_restrict_default {κ : Type u}
    (E : LevelEvolution) (D : E.ParentEdges) (m s t h : Nat)
    (base : E.BoringRootTuple m)
    (Q : (E.tail (m + (s + t))).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (colour : E.BoringRootTuple ((m + (s + t)) + h) → κ) (c : κ)
    (hh : RootTuple.Homogeneous E D m (s + t) h base Q hQ colour c) :
    ∃ (R : (E.tail (m + s)).PathFamily) (hR : R.Boring (fun _ => True) (t + h)),
      (∀ a : Fin (E.width (m + s)),
        HEq (R.node a (t + h))
          (Q.node (castIndex E (Nat.add_assoc m s t)
            ((E.tail (m + s)).defaultPath a t)) h)) ∧
      RootTuple.Homogeneous E D m s (t + h) base R hR
        (fun z => colour (RootTuple.castBoringLevel (by omega) z)) c := by
  let he : ((m + s) + (t + h)) = ((m + (s + t)) + h) := by omega
  obtain ⟨R, hR, hends⟩ := compose_default_paths E m s t h Q hQ
  refine ⟨R, hR, hends, ?_⟩
  intro y hy
  have hv : RootTuple.castBoringLevel he (RootTuple.image E y R hR) =
      RootTuple.image E (RootTuple.defaultImageAbove E m s t y) Q hQ := by
    apply Subtype.ext
    funext a
    apply eq_of_heq
    have hcast : HEq ((RootTuple.castBoringLevel he (RootTuple.image E y R hR)).1 a)
        (R.node (y.1 a) (t + h)) :=
      RootTuple.castLevel_apply_heq he (RootTuple.image E y R hR).1 a
    have hdom : castIndex E (Nat.add_assoc m s t)
          ((E.tail (m + s)).defaultPath (y.1 a) t) =
        (RootTuple.defaultImageAbove E m s t y).1 a := by
      apply eq_of_heq
      have h₁ := castIndex_heq E (Nat.add_assoc m s t)
        ((E.tail (m + s)).defaultPath (y.1 a) t)
      have h₂ := RootTuple.castLevel_apply_heq (Nat.add_assoc m s t)
        (RootTuple.defaultImage E (h := t) y).1 a
      exact h₁.trans h₂.symm
    exact hcast.trans ((hends (y.1 a)).trans (heq_of_eq (congrArg (fun z => Q.node z h) hdom)))
  change colour (RootTuple.castBoringLevel he (RootTuple.image E y R hR)) = c
  rw [hv]
  exact RootTuple.homogeneous_default_image E D m s t h base Q hQ colour c hh y hy

theorem RootTuple.colour_cast {κ : Type u} (E : LevelEvolution)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) {m n : Nat} (h : m = n)
    (x : E.BoringRootTuple m) :
    colour n (RootTuple.castBoringLevel h x) = colour m x := by
  cases h
  rfl

/-- Existence of a full boring map at a given source level, homogeneous
above the fixed base in the specified color. -/
def RootTuple.HasHomogeneous {κ : Type u} (E : LevelEvolution) (D : E.ParentEdges)
    (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) (t : Nat) (c : κ) : Prop :=
  ∃ (h : Nat) (Q : (E.tail (m + t)).PathFamily) (hQ : Q.Boring (fun _ => True) h),
    RootTuple.Homogeneous E D m t h base Q hQ (colour ((m + t) + h)) c

/-- Homogeneous maps can be restricted to an earlier source level while
keeping both the base and the color. -/
theorem RootTuple.hasHomogeneous_down {κ : Type u} (E : LevelEvolution) (D : E.ParentEdges)
    (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ) {s t : Nat} (hst : s ≤ t) (c : κ)
    (hh : RootTuple.HasHomogeneous E D m base colour t c) :
    RootTuple.HasHomogeneous E D m base colour s c := by
  have hh' : RootTuple.HasHomogeneous E D m base colour (s + (t - s)) c := by
    simpa only [Nat.add_sub_of_le hst] using hh
  obtain ⟨h, Q, hQ, hhom⟩ := hh'
  obtain ⟨R, hR, _, hRhom⟩ := RootTuple.homogeneous_restrict_default E D m s (t - s) h
    base Q hQ (colour ((m + (s + (t - s))) + h)) c hhom
  refine ⟨(t - s) + h, R, hR, ?_⟩
  intro y hy
  have hc := hRhom y hy
  simpa only [RootTuple.colour_cast] using hc

/-- Cofinally many homogeneous maps have one common color that works at
every source level above the same base. -/
theorem RootTuple.cofinal_homogeneous_one_colour {κ : Type u} [Fintype κ]
    (E : LevelEvolution) (D : E.ParentEdges) (m : Nat) (base : E.BoringRootTuple m)
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hcof : ∀ t, ∃ t', t ≤ t' ∧ ∃ c, RootTuple.HasHomogeneous E D m base colour t' c) :
    ∃ c, ∀ t, RootTuple.HasHomogeneous E D m base colour t c := by
  apply HLDiagonal.cofinal_one_colour (fun t c => RootTuple.HasHomogeneous E D m base colour t c)
  · intro s t c hst hh
    exact RootTuple.hasHomogeneous_down E D m base colour hst c hh
  · exact hcof

end LevelEvolution
end BoringMilliken
