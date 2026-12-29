import BoringMilliken.EnvelopeColour
import BoringMilliken.PosetWords
import Mathlib.Data.Fintype.BigOperators

/-! # Big Ramsey degrees from finite envelopes

The abstract transfer isolates the final step of the poset application.
Using only actual embeddings of the pattern into the finite envelope
avoids an extra colour symbol for non-embeddings.
-/

namespace BoringMilliken

variable {A P O V : Type*} [PartialOrder A] [PartialOrder P] [PartialOrder O] [PartialOrder V]

/-- Every embedding whose image lies in another embedding factors through
it as an order embedding. -/
noncomputable def factorEmbedding (f : A ↪o P) (g : O ↪o P)
    (h : Set.range f ⊆ Set.range g) : A ↪o O := by
  classical
  let p : A → O := fun a => Classical.choose (h ⟨a, rfl⟩)
  have hp : ∀ a, g (p a) = f a := fun a => Classical.choose_spec (h ⟨a, rfl⟩)
  exact {
    toFun := p
    inj' := fun a b hab => f.toEmbedding.injective (by change f a = f b; rw [← hp a, ← hp b, hab])
    map_rel_iff' := by
      intro a b
      change p a ≤ p b ↔ a ≤ b
      rw [← g.le_iff_le, hp, hp, f.le_iff_le] }

theorem factorEmbedding_apply (f : A ↪o P) (g : O ↪o P)
    (h : Set.range f ⊆ Set.range g) (a : A) :
    g (factorEmbedding f g h a) = f a := by
  exact Classical.choose_spec (h ⟨a, rfl⟩)

/-- The big Ramsey degree upper-bound assertion for labelled embeddings. -/
def BigRamseyDegreeLE (A P : Type*) [PartialOrder A] [PartialOrder P] (t : Nat) : Prop :=
  ∀ r (χ : (A ↪o P) → Fin r), ∃ f : P ↪o P, ∃ palette : Finset (Fin r),
    palette.card ≤ t ∧ ∀ e : A ↪o P, Set.range e ⊆ Set.range f → χ e ∈ palette

variable [Fintype A] [Fintype V]

/-- Embeddings in the finite envelope are finite because their underlying
maps are finite. We do not require a separate decidable order instance. -/
@[instance_reducible] noncomputable def finiteEmbeddings : Fintype (A ↪o V) := by
  classical
  exact Fintype.ofInjective (fun f : A ↪o V => (f : A → V)) DFunLike.coe_injective

theorem finiteEmbeddings_card :
    @Fintype.card (A ↪o V) (finiteEmbeddings (A := A) (V := V)) ≤
      Fintype.card V ^ Fintype.card A := by
  classical
  let _ := finiteEmbeddings (A := A) (V := V)
  have h := Fintype.card_le_of_injective (fun f : A ↪o V => (f : A → V))
    DFunLike.coe_injective
  simpa [Fintype.card_fun] using h

/-- An abstract version of the manuscript's envelope argument. The only
application-specific work is to prove the Ramsey theorem for the family
of envelopes and the bounded geometric envelope-cover property. -/
theorem bigRamsey_of_envelopes {S G : Type*}
    (φ : P ↪o O) (ψ : O ↪o P)
    (env : S → (V ↪o O)) (copy : G → (O ↪o O))
    (selected : G → S → Prop)
    (ramsey : ∀ r (χ : S → ((A ↪o V) → Fin r)),
      ∃ g : G, ∃ v : (A ↪o V) → Fin r, ∀ s, selected g s → χ s = v)
    (cover : ∀ (g : G) (e : A ↪o O), Set.range e ⊆ Set.range (copy g) →
      ∃ (s : S) (α : A ↪o V), selected g s ∧ e = α.comp (env s)) :
    BigRamseyDegreeLE A P (Fintype.card V ^ Fintype.card A) := by
  classical
  intro r χ
  let _ := finiteEmbeddings (A := A) (V := V)
  let profile : S → (A ↪o V) → Fin r := fun s α => χ ((α.comp (env s)).comp ψ)
  obtain ⟨g, v, hg⟩ := ramsey r profile
  let f : P ↪o P := (φ.comp (copy g)).comp ψ
  refine ⟨f, Finset.univ.image v, Finset.card_image_le.trans ?_, ?_⟩
  · simpa only [Finset.card_univ] using (finiteEmbeddings_card (A := A) (V := V))
  · intro e he
    have hr : Set.range e ⊆ Set.range ψ := by
      rintro y ⟨a, rfl⟩
      obtain ⟨p, hp⟩ := he (show e a ∈ Set.range e from ⟨a, rfl⟩)
      exact ⟨copy g (φ p), hp⟩
    let eO := factorEmbedding e ψ hr
    have hcopy : Set.range eO ⊆ Set.range (copy g) := by
      rintro y ⟨a, rfl⟩
      obtain ⟨p, hp⟩ := he (show e a ∈ Set.range e from ⟨a, rfl⟩)
      refine ⟨φ p, ψ.toEmbedding.injective ?_⟩
      change ψ (copy g (φ p)) = ψ (eO a)
      rw [factorEmbedding_apply]
      exact hp
    obtain ⟨s, α, hs, hα⟩ := cover g eO hcopy
    have heq : e = (α.comp (env s)).comp ψ := by
      apply DFunLike.coe_injective
      funext a
      change e a = ψ ((α.comp (env s)) a)
      rw [← hα]
      exact (factorEmbedding_apply e ψ hr a).symm
    rw [heq]
    change profile s α ∈ Finset.univ.image v
    rw [hg s hs]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

end BoringMilliken
