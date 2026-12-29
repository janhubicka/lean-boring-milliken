import BoringMilliken.CompressedTailLift
import BoringMilliken.GapPathSampling
import BoringMilliken.TailMapTransport
import BoringMilliken.AbsoluteFullMap

/-! # Exact full-map transport through retained levels -/
namespace BoringMilliken.OrderedForest
open BoringMilliken LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

private theorem transportPaths {E F : LevelEvolution} (h : E = F)
    (P : E.PathFamily) (A : Fin (E.width 0) → Prop) (A' : Fin (F.width 0) → Prop)
    (ha : HEq A A') (n : Nat) (hb : P.Boring A n) :
    ∃ Q : F.PathFamily, Q.Boring A' n ∧
      ∀ (a : Fin (E.width 0)) (b : Fin (F.width 0)), HEq a b →
        HEq (P.node a n) (Q.node b n) := by
  cases h
  cases ha
  exact ⟨P,hb,fun a b ab => by cases ab; rfl⟩

/-- Sample original paths starting at any retained level, then restore the
actual compressed child labels. The retained endpoint indices agree. -/
theorem compressedTail_sample (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) (b : Nat)
    (P : ((O.toLevelEvolution B).tail (retainedLevel 0 jump b)).PathFamily)
    (A : Fin (O.width (retainedLevel 0 jump b)) → Prop) (h : Nat)
    (hP : P.Boring A (retainedLevel 0 (fun k => jump (b+k)) h)) :
    ∃ Q : (((O.compressedOrdered B jump hj).toLevelEvolution
      (O.compressedBoringSystem B jump hj)).tail b).PathFamily,
      Q.Boring A h ∧
      ∀ a, HEq (P.node a (retainedLevel 0 (fun k => jump (b+k)) h)) (Q.node a h) := by
  let s := retainedLevel 0 jump b
  let J := fun k => jump (b+k)
  let E := (O.toLevelEvolution B).tail s
  let D := O.shiftedEdges B s
  let hE := O.shifted_edges_injective B s
  let G := E.gapEvolution D hE J
  let F := (O.thinEvolution B 0 jump).tail b
  let R := E.gapSample D hE J P
  have hR : R.Boring A h := E.gapSample_boring D hE J (fun k => hj (b+k)) P A h hP
  have he : F = G := (O.thinEvolution_tail B 0 jump b).trans
    (O.thinEvolution_eq_gapEvolution_tail B s J)
  obtain ⟨U,hU,hu⟩ := transportPaths he.symm R A A HEq.rfl h hR
  let C := (O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)
  let e := fun k a => (O.compressedChildEquiv B jump hj k a).symm
  let W := (O.thinEvolution B 0 jump).relabel (fun k a => (O.compressedOrdered B jump hj).Child k a) e
  let V := U.relabelTail (O.thinEvolution B 0 jump) _ e b
  have hV : V.Boring A h := (U.relabelTail_boring_iff (O.thinEvolution B 0 jump) _ e b A h).2 hU
  have hC : W.tail b = C.tail b :=
    congrArg (fun E : LevelEvolution => E.tail b) (O.compressedEvolution_eq_relabel B jump hj).symm
  obtain ⟨Q,hQ,hq⟩ := transportPaths hC V A A HEq.rfl h hV
  exact ⟨Q,hQ,fun a => (hu a a HEq.rfl).trans (hq a a HEq.rfl)⟩

/-- A one-step full endpoint map is exactly a basic choice. -/
theorem FullExtensionMap.exists_basicChoice {s : Nat} (F : O.FullExtensionMap B s 1) :
    ∃ q : O.BasicChoice B s, ∀ x, q.image x = F.image x := by
  obtain ⟨q,hq⟩ := F.map.exists_basicChoice_at_offset F.boring 0 (by decide)
  refine ⟨q,?_⟩
  intro x
  have he := hq x (F.full x)
  rw [(F.map.paths B).start x] at he
  exact he

/-- The gap accumulated from a retained level ends at the next retained
endpoint, even when the map crosses several retained levels. -/
theorem compressed_gap_finish (jump : Nat → Nat) (b h : Nat) :
    retainedLevel 0 jump b + retainedLevel 0 (fun k => jump (b+k)) h =
      retainedLevel 0 jump (b+h) :=
  (retainedLevel_add (retainedLevel 0 jump b) (fun k => jump (b+k)) h).symm.trans
    (retainedLevel_shift 0 jump b h).symm

section Maps
variable (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) (b h : Nat)
local notation "L" => retainedLevel 0 jump
local notation "G" => retainedLevel 0 (fun k => jump (b+k)) h
local notation "Bc" => O.compressedBoringSystem B jump hj

/-- Exact lifting of a full boring map on arbitrary retained levels. -/
noncomputable def liftCompressedMap (F : (O.compressedOrdered B jump hj).FullExtensionMap Bc b h) :
    O.FullExtensionMap B (L b) G :=
  FullExtensionMap.ofPaths
    (Classical.choose (O.compressedTail_lift B jump hj b (F.map.paths Bc) (fun _ => True) h F.paths_boring))
    (Classical.choose_spec (O.compressedTail_lift B jump hj b (F.map.paths Bc) (fun _ => True) h F.paths_boring)).1

theorem liftCompressedMap_image (F : (O.compressedOrdered B jump hj).FullExtensionMap Bc b h) (a : Fin (O.width (L b))) :
    HEq ((O.liftCompressedMap B jump hj b h F).image a) (F.image a) := by
  let hex := O.compressedTail_lift B jump hj b (F.map.paths Bc) (fun _ => True) h F.paths_boring
  have he := FullExtensionMap.ofPaths_image (Classical.choose hex) (Classical.choose_spec hex).1 a
  exact (heq_of_eq he).trans ((Classical.choose_spec hex).2 a trivial)

/-- Exact compression of a full boring map between retained levels. -/
noncomputable def sampleCompressedMap (F : O.FullExtensionMap B (L b) G) :
    (O.compressedOrdered B jump hj).FullExtensionMap Bc b h :=
  FullExtensionMap.ofPaths
    (Classical.choose (O.compressedTail_sample B jump hj b (F.map.paths B) (fun _ => True) h F.paths_boring))
    (Classical.choose_spec (O.compressedTail_sample B jump hj b (F.map.paths B) (fun _ => True) h F.paths_boring)).1

theorem sampleCompressedMap_image (F : O.FullExtensionMap B (L b) G) (a : Fin (O.width (L b))) :
    HEq (F.image a) ((O.sampleCompressedMap B jump hj b h F).image a) := by
  let hex := O.compressedTail_sample B jump hj b (F.map.paths B) (fun _ => True) h F.paths_boring
  have he := FullExtensionMap.ofPaths_image (Classical.choose hex) (Classical.choose_spec hex).1 a
  exact ((Classical.choose_spec hex).2 a).trans (heq_of_eq he).symm

/-- No choices of path witnesses alter the full map: compression and
lifting are inverse, with exactly the same endpoint indices. -/
noncomputable def compressedFullMapEquiv :
    (O.compressedOrdered B jump hj).FullExtensionMap Bc b h ≃ O.FullExtensionMap B (L b) G where
  toFun := O.liftCompressedMap B jump hj b h
  invFun := O.sampleCompressedMap B jump hj b h
  left_inv F := by
    apply FullExtensionMap.ext_image
    funext a
    exact eq_of_heq ((O.sampleCompressedMap_image B jump hj b h _ a).symm.trans
      (O.liftCompressedMap_image B jump hj b h F a))
  right_inv F := by
    apply FullExtensionMap.ext_image
    funext a
    exact eq_of_heq ((O.liftCompressedMap_image B jump hj b h _ a).trans
      (O.sampleCompressedMap_image B jump hj b h F a).symm)

/-- The lift as a map on literal original levels. -/
noncomputable def liftCompressedAbsolute (F : (O.compressedOrdered B jump hj).FullExtensionMap Bc b h) :
    O.AbsoluteFullMap B (L b) (L (b+h)) :=
  ⟨G, compressed_gap_finish jump b h, O.liftCompressedMap B jump hj b h F⟩

theorem liftCompressedAbsolute_image (F : (O.compressedOrdered B jump hj).FullExtensionMap Bc b h) (a : Fin (O.width (L b))) :
    (O.liftCompressedAbsolute B jump hj b h F).image a = F.image a := by
  have hc : ∀ {s t : Nat} (e : s = t) (x : Fin (O.width s)), HEq (O.castLevel e x) x := by
    intro s t e x
    cases e
    rfl
  change O.castLevel (compressed_gap_finish jump b h) ((O.liftCompressedMap B jump hj b h F).image a) = F.image a
  exact eq_of_heq ((hc _ _).trans (O.liftCompressedMap_image B jump hj b h F a))

/-- Conversely compress an absolute full map whose endpoints are retained. -/
noncomputable def sampleCompressedAbsolute (F : O.AbsoluteFullMap B (L b) (L (b+h))) :
    (O.compressedOrdered B jump hj).FullExtensionMap Bc b h :=
  O.sampleCompressedMap B jump hj b h
    (Nat.add_left_cancel (F.finish_eq.trans (compressed_gap_finish jump b h).symm) ▸ F.map)

theorem sampleCompressedAbsolute_image (F : O.AbsoluteFullMap B (L b) (L (b+h)))
    (a : Fin (O.width (L b))) :
    (O.sampleCompressedAbsolute B jump hj b h F).image a = F.image a := by
  let e : F.gap = G := Nat.add_left_cancel (F.finish_eq.trans (compressed_gap_finish jump b h).symm)
  have he := O.sampleCompressedMap_image B jump hj b h (e ▸ F.map) a
  have hc : ∀ {s t : Nat} (e : s = t) (x : Fin (O.width s)), HEq (O.castLevel e x) x := by
    intro s t e x
    cases e
    rfl
  have hmap : ∀ {k l : Nat} (e : k = l) (M : O.FullExtensionMap B (L b) k),
      HEq ((e ▸ M : O.FullExtensionMap B (L b) l).image a) (M.image a) := by
    intro k l e M
    cases e
    rfl
  exact eq_of_heq (he.symm.trans ((hmap e F.map).trans (hc F.finish_eq (F.map.image a)).symm))

end Maps
end BoringMilliken.OrderedForest
