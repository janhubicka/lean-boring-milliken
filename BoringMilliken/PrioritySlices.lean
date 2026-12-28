import BoringMilliken.PriorityStates
import BoringMilliken.PathFamilyTail
import BoringMilliken.BranchSliceGame

/-! # Processing coloured tuple slices

These lemmas connect the ordered finite-priority construction to the actual
boring root tuples. The stability hypothesis is the property stated in the
manuscript, restricted to full boring maps. It is not proved here.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- The colour does not change under a full boring extension when the
chosen coordinate follows its default path. -/
def DefaultStableColour {κ : Type u} (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ) : Prop :=
  ∀ n h (x : E.BoringRootTuple n) (Q : (E.tail n).PathFamily)
    (hQ : Q.Boring (fun _ => True) h),
    Q.node (x.1 a) h = (E.tail n).defaultPath (x.1 a) h →
      colour (n + h) (RootTuple.image E x Q hQ) = colour n x

/-- The manuscript's default-stability condition, stated for arbitrary
boring extensions, not just for images of a previously specified map. -/
def DefaultTupleStableColour {κ : Type u} (D : E.ParentEdges) (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ) : Prop :=
  ∀ n h (x : E.BoringRootTuple n) (y : E.BoringRootTuple (n + h)),
    RootTuple.Extends E D x.1 y.1 →
    y.1 a = (E.tail n).defaultPath (x.1 a) h →
      colour (n + h) y = colour n x

/-- Full-map stability is equivalent to stability for all boring extensions.
The direction from full-map stability to arbitrary tuple extensions completes
their paths without assuming independent choices at different nodes. -/
theorem defaultStableColour_iff_tuples {κ : Type u} (D : E.ParentEdges)
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ) :
    E.DefaultStableColour a colour ↔ E.DefaultTupleStableColour D a colour := by
  constructor
  · intro hs n h x y hxy hdefault
    obtain ⟨P, hp, hbor⟩ := y.2
    have hprefix : ∀ b, P.node b n = x.1 b := by
      intro b
      have he := D.root_segment P b n h
      rw [hp b, hxy b] at he
      exact he.symm
    let Q := P.tailCompletion (fun _ => True) n
    have hQ : Q.Boring (fun _ => True) h :=
      P.tailCompletion_boring (fun _ => True) n h (fun _ => True) hbor
    have hend : ∀ b, Q.node (x.1 b) h = y.1 b := by
      intro b
      rw [← hprefix b]
      exact (P.tailCompletion_node (fun _ => True) n b trivial h).trans (hp b)
    have he : RootTuple.image E x Q hQ = y := by
      apply Subtype.ext
      funext b
      exact hend b
    have hdef : Q.node (x.1 a) h = (E.tail n).defaultPath (x.1 a) h :=
      (hend a).trans hdefault
    have hc := hs n h x Q hQ hdef
    rw [he] at hc
    exact hc
  · intro hs n h x Q hQ hdef
    apply hs n h x (RootTuple.image E x Q hQ)
    · exact RootTuple.image_extends E D x Q hQ
    · exact hdef

/-- A slice is good if every original boring tuple above the base and using
that source node has the specified colour after the accumulated map. -/
def PrioritySliceGood {κ : Type u} (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (base : E.GradedBoringTuple) (c : κ) (n : Nat)
    (s : (E.tail n).PriorityState) (i : Fin ((E.tail n).width 0)) : Prop :=
  ∀ y : E.BoringRootTuple n,
    base.Precedes ⟨n, y⟩ → y.1 a = i →
    colour (n + s.height) (RootTuple.image E y s.paths s.boring) = c

private theorem transport_default_heq {E₁ E₂ : LevelEvolution} (hE : E₁ = E₂)
    (x : Fin (E₁.width 0)) (y : Fin (E₂.width 0)) (hxy : HEq x y) (h : Nat) :
    HEq (E₁.defaultPath x h) (E₂.defaultPath y h) := by
  cases hE
  have hxy' : x = y := eq_of_heq hxy
  subst y
  rfl

/-- Move a later map from a doubly shifted evolution to the same absolute
level in the original evolution. -/
noncomputable def PriorityState.postPaths (n : Nat) (s : (E.tail n).PriorityState)
    (Q : ((E.tail n).tail s.height).PathFamily) : (E.tail (n + s.height)).PathFamily :=
  E.tail_tail n s.height ▸ Q

theorem PriorityState.postPaths_boring (n : Nat) (s : (E.tail n).PriorityState)
    (h : Nat) (Q : ((E.tail n).tail s.height).PathFamily)
    (hQ : Q.Boring (fun _ => True) h) :
    (s.postPaths E n Q).Boring (fun _ => True) h := by
  exact transport_path_boring_full (E.tail_tail n s.height).symm Q h hQ

theorem PriorityState.postPaths_node (n : Nat) (s : (E.tail n).PriorityState)
    (Q : ((E.tail n).tail s.height).PathFamily)
    (x : Fin ((E.tail n).width s.height)) (h : Nat) :
    HEq ((s.postPaths E n Q).node x h) (Q.node x h) := by
  exact transport_path_node (E.tail_tail n s.height).symm Q x x HEq.rfl h

/-- Applying the accumulated map and then the new map agrees with applying
their composite, including the dependent level reindexing. -/
theorem PriorityState.image_extend (n : Nat) (s : (E.tail n).PriorityState)
    (h : Nat) (Q : ((E.tail n).tail s.height).PathFamily)
    (hQ : Q.Boring (fun _ => True) h) (y : E.BoringRootTuple n) :
    RootTuple.castBoringLevel (Nat.add_assoc n s.height h).symm
      (RootTuple.image E y (s.extend (E.tail n) h Q hQ).paths
        (s.extend (E.tail n) h Q hQ).boring) =
      RootTuple.image E (RootTuple.image E y s.paths s.boring)
        (s.postPaths E n Q) (s.postPaths_boring E n h Q hQ) := by
  apply Subtype.ext
  funext r
  apply eq_of_heq
  have hc := RootTuple.castLevel_apply_heq (Nat.add_assoc n s.height h).symm
    (RootTuple.image E y (s.extend (E.tail n) h Q hQ).paths
      (s.extend (E.tail n) h Q hQ).boring).1 r
  have he := s.extend_endpoint (E.tail n) h Q hQ (y.1 r)
  exact hc.trans ((heq_of_eq he).trans (s.postPaths_node E n Q (s.paths.node (y.1 r) s.height) h).symm)

/-- Default stability preserves a good entire slice, even when the new map
moves the other coordinates in a mutually dependent way. -/
theorem prioritySliceGood_extend {κ : Type u} (a : Fin (E.width 0))
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstable : E.DefaultStableColour a colour)
    (base : E.GradedBoringTuple) (c : κ) (n : Nat)
    (s : (E.tail n).PriorityState) (i : Fin ((E.tail n).width 0))
    (hs : E.PrioritySliceGood a colour base c n s i)
    (h : Nat) (Q : ((E.tail n).tail s.height).PathFamily)
    (hQ : Q.Boring (fun _ => True) h)
    (hdefault : Q.node (s.paths.node i s.height) h =
      ((E.tail n).tail s.height).defaultPath (s.paths.node i s.height) h) :
    E.PrioritySliceGood a colour base c n (s.extend (E.tail n) h Q hQ) i := by
  intro y hy hi
  let x := RootTuple.image E y s.paths s.boring
  let Q' := s.postPaths E n Q
  have hQ' := s.postPaths_boring E n h Q hQ
  have hdef' : Q'.node (x.1 a) h = (E.tail (n + s.height)).defaultPath (x.1 a) h := by
    apply eq_of_heq
    have hn := s.postPaths_node E n Q (s.paths.node (y.1 a) s.height) h
    have hd := transport_default_heq (E.tail_tail n s.height)
      (s.paths.node (y.1 a) s.height) (x.1 a) HEq.rfl h
    have he : Q.node (s.paths.node (y.1 a) s.height) h =
        ((E.tail n).tail s.height).defaultPath (s.paths.node (y.1 a) s.height) h := by
      rw [hi]
      exact hdefault
    exact hn.trans ((heq_of_eq he).trans hd)
  have hc := hstable (n + s.height) h x Q' hQ' hdef'
  have he := s.image_extend E n h Q hQ y
  have hcast := RootTuple.colour_cast E colour (Nat.add_assoc n s.height h).symm
    (RootTuple.image E y (s.extend (E.tail n) h Q hQ).paths
      (s.extend (E.tail n) h Q hQ).boring)
  rw [he] at hcast
  exact hcast.symm.trans (hc.trans (hs y hy hi))


private theorem transport_back_forward {α : Sort u} {β : α → Sort v} {x y : α}
    (e : x = y) (r : β y) : e ▸ (e.symm ▸ r) = r := by
  cases e
  rfl

/-- The branch claim supplies the next full map for every slice that can
occur above the base. Nodes to its left are carried along default paths. -/
theorem prioritySlice_choose {κ : Type u} (D : E.ParentEdges)
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (base : E.GradedBoringTuple) (c : κ)
    (hbranch : ∀ point : E.BranchPoint a,
      (base.branchPoint a).StrictExtends point → E.BranchSliceGood a colour base c point)
    (n : Nat) (hn : base.1 < n) (s : (E.tail n).PriorityState)
    (i : Fin ((E.tail n).width 0))
    (hi : ∃ y : E.BoringRootTuple n, base.Precedes ⟨n, y⟩ ∧ y.1 a = i) :
    ∃ (h : Nat) (Q : ((E.tail n).tail s.height).PathFamily)
      (hQ : Q.Boring (fun _ => True) h),
      (∀ b, b < s.paths.node i s.height →
        Q.node b h = ((E.tail n).tail s.height).defaultPath b h) ∧
      E.PrioritySliceGood a colour base c n (s.extend (E.tail n) h Q hQ) i := by
  obtain ⟨y, hy, hyi⟩ := hi
  let z := RootTuple.image E y s.paths s.boring
  have hyz : GradedBoringTuple.Precedes ⟨n, y⟩ ⟨n + s.height, z⟩ :=
    (GradedBoringTuple.precedes_iff_extends D n s.height y z).2
      (RootTuple.image_extends E D y s.paths s.boring)
  have hbz := GradedBoringTuple.precedes_trans D hy hyz
  let point := GradedBoringTuple.branchPoint a (⟨n + s.height, z⟩ : E.GradedBoringTuple)
  have hstrict : (base.branchPoint a).StrictExtends point := by
    obtain ⟨_, P, _, hp⟩ := hbz
    exact ⟨by change base.1 < n + s.height; omega, P, (hp a).1, (hp a).2⟩
  obtain ⟨k, h, R, hR, hk, hleft, hhom⟩ := hbranch point hstrict
  have hk' : k = n + s.height := hk
  subst k
  let he := E.tail_tail n s.height
  let Q : ((E.tail n).tail s.height).PathFamily := he.symm ▸ R
  have hQ : Q.Boring (fun _ => True) h := transport_path_boring_full he R h hR
  have hQR : s.postPaths E n Q = R := transport_back_forward he R
  refine ⟨h, Q, hQ, ?_, ?_⟩
  · intro b hb
    apply eq_of_heq
    have hb' : b.val < point.node.val := by
      change b < s.paths.node i s.height at hb
      change b.val < (z.1 a).val
      change b.val < (s.paths.node (y.1 a) s.height).val
      rw [hyi]
      exact hb
    have hnode := transport_path_node he R b b HEq.rfl h
    have hdef := transport_default_heq he b b HEq.rfl h
    exact hnode.trans ((heq_of_eq (hleft b hb')).trans hdef.symm)
  · intro y' hy' hy'i
    let z' := RootTuple.image E y' s.paths s.boring
    have hy'z' : GradedBoringTuple.Precedes ⟨n, y'⟩ ⟨n + s.height, z'⟩ :=
      (GradedBoringTuple.precedes_iff_extends D n s.height y' z').2
        (RootTuple.image_extends E D y' s.paths s.boring)
    have hbz' := GradedBoringTuple.precedes_trans D hy' hy'z'
    have hpoint : HEq (z'.1 a) point.node := by
      apply heq_of_eq
      change s.paths.node (y'.1 a) s.height = s.paths.node (y.1 a) s.height
      rw [hy'i, hyi]
    have hc := hhom z' hbz' hpoint
    have himage := s.image_extend E n h Q hQ y'
    have heq : RootTuple.image E z' (s.postPaths E n Q)
        (s.postPaths_boring E n h Q hQ) = RootTuple.image E z' R hR := by
      apply Subtype.ext
      funext r
      exact congrArg (fun P : (E.tail (n + s.height)).PathFamily => P.node (z'.1 r) h) hQR
    have himage' := himage.trans heq
    have hcast := RootTuple.colour_cast E colour (Nat.add_assoc n s.height h).symm
      (RootTuple.image E y' (s.extend (E.tail n) h Q hQ).paths
        (s.extend (E.tail n) h Q hQ).boring)
    rw [himage'] at hcast
    exact hcast.symm.trans hc

/-- The branch claim and default colour stability yield a homogeneous full
boring map one level above the branch claim's base. -/
theorem branchSlice_hasHomogeneous_one {κ : Type u} (D : E.ParentEdges)
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (hstable : E.DefaultStableColour a colour)
    (base : E.GradedBoringTuple) (c : κ)
    (hbranch : ∀ point : E.BranchPoint a,
      (base.branchPoint a).StrictExtends point → E.BranchSliceGood a colour base c point) :
    RootTuple.HasHomogeneous E D base.1 base.2 colour 1 c := by
  let n := base.1 + 1
  let A : Fin ((E.tail n).width 0) → Prop := fun i =>
    ∃ y : E.BoringRootTuple n, base.Precedes ⟨n, y⟩ ∧ y.1 a = i
  let good := E.PrioritySliceGood a colour base c n
  have hstab : ∀ (s : (E.tail n).PriorityState) i, good s i → ∀ h
      (Q : ((E.tail n).tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h),
      Q.node (s.paths.node i s.height) h =
        ((E.tail n).tail s.height).defaultPath (s.paths.node i s.height) h →
      good (s.extend (E.tail n) h Q hQ) i := by
    intro s i hs h Q hQ hdef
    exact E.prioritySliceGood_extend a colour hstable base c n s i hs h Q hQ hdef
  have hchoose : ∀ (s : (E.tail n).PriorityState) i, A i →
      ∃ (h : Nat) (Q : ((E.tail n).tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h),
        (∀ b, b < s.paths.node i s.height →
          Q.node b h = ((E.tail n).tail s.height).defaultPath b h) ∧
        good (s.extend (E.tail n) h Q hQ) i := by
    intro s i hi
    exact E.prioritySlice_choose D a colour base c hbranch n (by dsimp [n]; omega) s i hi
  obtain ⟨s, hs⟩ := (E.tail n).finite_priority_on_states A good hstab hchoose
  refine ⟨s.height, s.paths, s.boring, ?_⟩
  intro y hy
  have hpre : base.Precedes ⟨n, y⟩ := by
    cases base with
    | mk m base =>
      exact (GradedBoringTuple.precedes_iff_extends D m 1 base y).2 hy
  exact hs (y.1 a) ⟨y, hpre, rfl⟩ y hpre rfl

end LevelEvolution
end BoringMilliken
