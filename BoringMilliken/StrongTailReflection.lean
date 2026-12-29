import BoringMilliken.StrongPathGeometry
import BoringMilliken.OrderedIndependentPaths

/-! # Reflection of finite jointly boring paths at arbitrary levels

Only the active endpoints need to match. Several selected branches may
be compared with the same ambient path; the proof uses uniqueness of
ancestors and heredity of the entire joint prescription.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (L : Nat → Nat) (hs : ∀ i, (S i).levels = L) (hL : StrictMono L)
local notation "E" => O.strongEvolution B S L hs hL
local notation "G" => O.toLevelEvolution B

theorem strongEvolution_tail_path_ancestor (s : Nat) (P : ((E).tail s).PathFamily)
    (a : Fin (((E).tail s).width 0)) {k l : Nat} (hkl : k ≤ l) :
    T.Ancestor (O.enum (L (s+k)) ((O.selectedSublevel S L (s+k)).index (P.node a k)))
      (O.enum (L (s+l)) ((O.selectedSublevel S L (s+l)).index (P.node a l))) := by
  induction l, hkl using Nat.le_induction with
  | base => exact T.ancestor_refl _
  | succ l hkl ih =>
    have h := O.strongEvolution_target_ancestor B S L hs hL (s+l) (P.node a l) (P.child a l)
    have hp := P.step a l
    change P.node a (l+1) = (E).target (s+l) (P.node a l) (P.child a l) at hp
    rw [← hp] at h
    exact T.ancestor_trans ih h

include B in
private theorem matchingChild_assignment {p q z z' : Nat}
    (he : q = p) (hz : z' = z)
    (i : Fin (O.width p)) (v : O.Child p i)
    (j : Fin (O.width q)) (w : O.Child q j)
    (a : Fin (O.width z)) (b : Fin (O.width z'))
    (hab : HEq a b)
    (h1 : T.Ancestor (T.nextNode (O.enum p i) v) (O.enum z a))
    (h2 : T.Ancestor (T.nextNode (O.enum q j) w) (O.enum z' b))
    (g : O.BasicMap q) (hg : g j = some w) :
    (he ▸ g : O.BasicMap p) i = some v := by
  cases he
  cases hz
  cases hab
  have hc := T.ancestor_unique _ _ _ h1 h2
  have ht : (G).target p i v = (G).target p j w := by
    apply (O.enum (p+1)).injective
    exact (O.target_node B p i v).trans (hc.trans (O.target_node B p j w).symm)
  have hpair : (⟨i,v⟩ : Σ x : Fin ((G).width p), (G).child p x) = ⟨j,w⟩ :=
    O.edge_targets_injective B p ht
  have hij := (Sigma.mk.inj hpair).1
  have hvw := (Sigma.mk.inj hpair).2
  cases hij
  cases hvw
  exact hg

private theorem boring_cast {p q : Nat} (he : q = p)
    (g : O.BasicMap q) (hg : (B q).boring g) :
    (B p).boring (he ▸ g) := by
  cases he
  exact hg

/-- Reflection needs only matching endpoints for the active paths and
does not require the two families to start at the same ambient level. -/
theorem strongEvolution_tail_boring_of_endpoints
    (s t h H : Nat) (P : ((E).tail s).PathFamily) (Q : ((G).tail t).PathFamily)
    (active : Fin (((E).tail s).width 0) → Prop)
    (ambientActive : Fin (((G).tail t).width 0) → Prop)
    (hstart : t ≤ L s) (hendLevel : t+H = L (s+h))
    (hend : ∀ a, active a → ∃ b, ambientActive b ∧
      HEq ((O.selectedSublevel S L (s+h)).index (P.node a h)) (Q.node b H))
    (hQ : Q.Boring ambientActive H) : P.Boring active h := by
  intro k hk
  let l := L (s+k) - t
  have hle : t ≤ L (s+k) := hstart.trans (hL.monotone (by omega))
  have he : t+l = L (s+k) := Nat.add_sub_of_le hle
  have hlt : l < H := by
    have hh := hL (show s+k < s+h by omega)
    omega
  let g : O.BasicMap (L (s+k)) := he ▸ Q.induced ambientActive l
  have hg : (B (L (s+k))).boring g :=
    O.boring_cast B he _ (hQ l hlt)
  apply O.strongEvolution_boring_of_ambient_agrees B S L hs hL (s+k) _ g hg
  intro i v hv
  have hne : P.induced active k i ≠ none := by rw [hv]; exact Option.some_ne_none _
  obtain ⟨a, ha, hai⟩ := (P.induced_domain active k i).1 hne
  subst i
  have hv' := Option.some.inj ((P.induced_selected active a ha k).symm.trans hv)
  subst v
  obtain ⟨b, hb, hab⟩ := hend a ha
  have h1 := O.strongEvolution_child_ancestor B S L hs hL (s+k) (P.node a k) (P.child a k)
  have hstep := P.step a k
  change P.node a (k+1) = (E).target (s+k) (P.node a k) (P.child a k) at hstep
  rw [← hstep] at h1
  have h1' := T.ancestor_trans h1
    (O.strongEvolution_tail_path_ancestor B S L hs hL s P a (show k+1 ≤ h by omega))
  have h2 := O.path_nodes_ancestor B t Q b (show l+1 ≤ H by omega)
  have hstep' : O.enum (t+(l+1)) (Q.node b (l+1)) =
      T.nextNode (O.enum (t+l) (Q.node b l)) (Q.child b l) := by
    rw [Q.step]
    exact O.target_node B (t+l) _ _
  rw [hstep'] at h2
  exact O.matchingChild_assignment B he hendLevel _ _ _ _ _ _ hab h1' h2
    (Q.induced ambientActive l) (Q.induced_selected ambientActive b hb l)

end OrderedForest
end BoringMilliken
