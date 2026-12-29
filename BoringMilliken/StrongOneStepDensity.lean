import BoringMilliken.RootSetEndpointTuples
import BoringMilliken.RootSetDensity
import BoringMilliken.FrozenBoundary

/-! # Intrinsic one-level strong extensions and their density readout

The boundary of a finite strong prefix is the set of all immediate children
of its last level. Any next strong level is the image of a jointly boring
boundary map, hence precisely a good tuple on the actual boundary cones.
The result applies to finite approximations represented by any boring
infinite realizer; the realizer need not refine the final density witness
above the finite one-step extension.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
set_option quotPrecheck false

/-- All immediate children of the prescribed last level of a prefix. -/
noncomputable def boundaryRootSet (p : ℕ) (Z : ∀ i, Set (T i)) :
    Finset (Fin (O.width (p+1))) := by
  classical
  exact Finset.univ.filter (fun a =>
    ∃ x : Fin (O.width p), (O.enum p x).2.1 ∈ Z (O.enum p x).1 ∧
      ∃ v : O.Child p x, (O.toLevelEvolution B).target p x v = a)

theorem mem_boundaryRootSet (p : ℕ) (Z : ∀ i, Set (T i)) (a : Fin (O.width (p+1))) :
    a ∈ O.boundaryRootSet B p Z ↔
      ∃ x : Fin (O.width p), (O.enum p x).2.1 ∈ Z (O.enum p x).1 ∧
        ∃ v : O.Child p x, (O.toLevelEvolution B).target p x v = a := by
  classical
  simp [boundaryRootSet]

theorem strongBoundary_domain (S : StrongVectorSubtree T) (n k : ℕ)
    (hk : (S.levels n+1)+k = S.levels (n+1))
    (a : Fin (O.width (S.levels n+1))) :
    (O.strongBoundaryMap B S.coordinate S.levels S.synchronized n k hk).active a ↔
      a ∈ O.boundaryRootSet B (S.levels n) (fun i => (S.coordinate i).sourceLevel n) :=
  (O.strongBoundaryMap_active B S.coordinate S.levels S.synchronized n k hk a).trans
    ((O.strongBoundary_iff_source B S.coordinate S.levels S.synchronized n a).trans
      (O.mem_boundaryRootSet B (S.levels n) (fun i => (S.coordinate i).sourceLevel n) a).symm)

variable (s : ℕ) (X : Finset (Fin (O.width s)))
local notation "M" => O.rootSetConeModel B s X

/-- From a protected-density witness, every jointly boring map on the
chosen roots whose endpoints are retained has its entire image encoded
by a tuple in the dense family. -/
theorem protectedDensityAt_endpoint (hI : ∀ j, (B j).Independent)
    (U : StrongVectorSubtree T) (k : ℕ)
    (C : Finset ((goodForest ((M).ordered.singletonEdges (M).boringSystem)).ProductLevel k))
    (hC : O.ProtectedDensityAt B s X U k C) (R : O.EndpointMap s k) (hR : R.Boring B)
    (hX : ∀ a, R.active a ↔ a ∈ X)
    (hsub : ∀ a z, R.endpoint a = some z →
      (O.enum (s+k) z).2.1 ∈ (U.coordinate (O.enum (s+k) z).1).carrier) :
    ∃ w ∈ C, ∀ z : Fin (O.width (s+k)), (∃ a, R.endpoint a = some z) ↔
      ∃ i : Fin X.card, O.rootSetGoodValue B s X k w i = O.enum (s+k) z := by
  obtain ⟨w,hw⟩ := O.rootSetEndpoint_good_image B s X hI k R hR hX
  refine ⟨w, hC w ?_, hw⟩
  intro i
  let y := O.rootSetGoodValue B s X k w i
  let z := (O.enum (s+k)).symm y
  have he : O.enum (s+k) z = y := (O.enum (s+k)).apply_symm_apply y
  obtain ⟨a,ha⟩ := (hw z).2 ⟨i,he.symm⟩
  have hm := hsub a z ha
  change y.2.1 ∈ (U.coordinate y.1).carrier
  rwa [he] at hm

/-- An intrinsic one-step extension of a nonempty prefix, whose whole
new source level is retained by the witness, is exactly the image of
a good tuple in the desired dense set. -/
theorem protectedDensityAt_strongStep (hI : ∀ j, (B j).Independent)
    (p : ℕ) (Z : ∀ i, Set (T i))
    (U S : StrongVectorSubtree T) (n k : ℕ)
    (hS : O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono)
    (hp : S.levels n = p) (hZ : ∀ i, (S.coordinate i).sourceLevel n = Z i)
    (hk : p+1+k = S.levels (n+1))
    (C : Finset ((goodForest ((O.rootSetConeModel B (p+1) (O.boundaryRootSet B p Z)).ordered.singletonEdges
      (O.rootSetConeModel B (p+1) (O.boundaryRootSet B p Z)).boringSystem)).ProductLevel k))
    (hC : O.ProtectedDensityAt B (p+1) (O.boundaryRootSet B p Z) U k C)
    (hsub : ∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).carrier) :
    ∃ w ∈ C, ∀ z : Fin (O.width (p+1+k)),
      (O.enum (p+1+k) z).2.1 ∈ (S.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) ↔
        ∃ i : Fin (O.boundaryRootSet B p Z).card,
          O.rootSetGoodValue B (p+1) (O.boundaryRootSet B p Z) k w i = O.enum (p+1+k) z := by
  subst p
  have hZ' : (fun i => (S.coordinate i).sourceLevel n) = Z := funext hZ
  let R := O.strongBoundaryMap B S.coordinate S.levels S.synchronized n k hk
  have hR : R.Boring B := by
    have hg := strongGap_eq S.levels S.levels_strictMono n
    have he : k = strongGap S.levels n := by omega
    subst k
    exact hS.boundary_boring n
  have hX (a : Fin (O.width (S.levels n+1))) :
      R.active a ↔ a ∈ O.boundaryRootSet B (S.levels n) Z := by
    rw [← hZ']
    exact O.strongBoundary_domain B S n k hk a
  have hfront (a : Fin (O.width (S.levels n+1))) (z : Fin (O.width (S.levels n+1+k)))
      (hz : R.endpoint a = some z) :
      (O.enum (S.levels n+1+k) z).2.1 ∈ (S.coordinate (O.enum (S.levels n+1+k) z).1).sourceLevel (n+1) :=
    ((O.strongBoundaryMap_graph B S.coordinate S.levels S.synchronized n k hk a z).1 hz).2.2
  obtain ⟨w,hw,himage⟩ := O.protectedDensityAt_endpoint B (S.levels n+1)
    (O.boundaryRootSet B (S.levels n) Z) hI U k C hC R hR hX
    (fun a z hz => hsub _ (hfront a z hz))
  refine ⟨w,hw,?_⟩
  intro z
  apply Iff.trans ?_ (himage z)
  constructor
  · intro hz
    exact O.selectedLevel_succ_boundary_endpoint B S.coordinate S.levels S.synchronized n k hk z hz.1
  · rintro ⟨a,ha⟩
    exact hfront a z ha

end OrderedForest
end BoringMilliken
