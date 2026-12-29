import BoringMilliken.FiniteSchemeOrder

/-! # Finitization of the full-scheme range order

All subapproximations of a finite scheme have bounded levels and
height, and each map over fixed levels has a finite type. -/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace ExtensionBlock

/-- Only finitely many full boring extension blocks can finish before a
fixed level. -/
instance boundedFinite (H : Nat) : Finite {b : O.ExtensionBlock B // b.finish < H} := by
  let code (b : {b : O.ExtensionBlock B // b.finish < H}) :
      Σ s : Fin H, Σ h : Fin H, O.FullExtensionMap B s h :=
    ⟨⟨b.1.source, by have hb := b.2; change b.1.source+b.1.gap < H at hb; omega⟩,
      ⟨⟨b.1.gap, by have hb := b.2; change b.1.source+b.1.gap < H at hb; omega⟩, b.1.map⟩⟩
  apply Finite.of_injective code
  intro b c he
  apply Subtype.ext
  rcases b with ⟨⟨s,h,F⟩,hb⟩
  rcases c with ⟨⟨t,k,G⟩,hc⟩
  have hs : s = t := congrArg (fun z => z.1.val) he
  subst t
  have hrest := eq_of_heq (Sigma.mk.inj he).2
  have hh : h = k := congrArg (fun z => z.1.val) hrest
  subst k
  have hm : F = G := eq_of_heq (Sigma.mk.inj hrest).2
  subst G
  rfl

end ExtensionBlock

namespace FiniteScheme

variable {n m : Nat} {a : O.FiniteScheme B n} {b : O.FiniteScheme B m}

/-- The target levels of a finite range-subscheme are bounded by the
next level of an arbitrary infinite extension of the upper scheme. -/
theorem finish_lt_bound (ab : a.RangeSubscheme b) (i : Fin n) :
    (a.block i).finish < b.extend.levels m := by
  obtain ⟨j,hj⟩ := ab.levels i
  change a.levels i < b.extend.levels m
  rw [hj, ← b.extend_levels j]
  exact b.extend.levels_strict j.isLt

theorem height_le_bound (ab : a.RangeSubscheme b) : n ≤ b.extend.levels m := by
  cases n with
  | zero => omega
  | succ n =>
    let i : Fin (n+1) := ⟨n,by omega⟩
    have hi := finish_lt_bound ab i
    have hn : n ≤ a.extend.levels n := a.extend.levels_strict.le_apply
    change n ≤ a.extend.levels i at hn
    rw [a.extend_levels i] at hn
    change a.levels i < b.extend.levels m at hi
    omega

end FiniteScheme

variable (O B)

def schemeLeFin (a b : (O.schemeApproximationSystem B).FiniteApprox) : Prop :=
  a.2.RangeSubscheme b.2

theorem schemeLeFin_lowerFinite (b : (O.schemeApproximationSystem B).FiniteApprox) :
    Set.Finite {a | O.schemeLeFin B a b} := by
  let H := b.2.extend.levels b.1
  let code (a : {a : (O.schemeApproximationSystem B).FiniteApprox // O.schemeLeFin B a b}) :
      Σ k : Fin (H+1), Fin k → {q : O.ExtensionBlock B // q.finish < H} :=
    ⟨⟨a.1.1, by have h := FiniteScheme.height_le_bound a.2; change a.1.1 ≤ H at h; omega⟩,
      fun i => ⟨a.1.2.block i, FiniteScheme.finish_lt_bound a.2 i⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro a c he
  apply Subtype.ext
  rcases a with ⟨⟨n,a⟩,ha⟩
  rcases c with ⟨⟨m,c⟩,hc⟩
  have hn : n = m := congrArg (fun z => z.1.val) he
  subst m
  have hf := eq_of_heq (Sigma.mk.inj he).2
  have hac : a = c := by
    apply FiniteScheme.ext_block
    funext i
    exact congrArg Subtype.val (congrFun hf i)
  subst c
  rfl

/-- A.2 for the concrete finite block range comparisons. -/
def schemeFinitization : RamseySpace.Finitization (O.schemeApproximationSystem B) where
  leFin := O.schemeLeFin B
  leFin_refl a := a.2.rangeSubscheme_refl
  leFin_trans h₁ h₂ := FiniteScheme.rangeSubscheme_trans _ h₁ h₂
  lowerFinite := O.schemeLeFin_lowerFinite B
  realizesOrder _ _ := FullScheme.prefix_rangeSubscheme_iff
  prefix_leFin := by
    intro n m k a b c hab hbc
    obtain ⟨hnm,f,hfa,hfb⟩ := hab
    change f.approx n = a at hfa
    change f.approx m = b at hfb
    have he : b.truncate n hnm = a := by rw [← hfb, ← hfa]; rfl
    refine ⟨k,c,(O.schemeApproximationSystem B).isInitial_refl c,?_⟩
    change a.RangeSubscheme c
    rw [← he]
    exact FiniteScheme.rangeSubscheme_trans _ (b.truncate_rangeSubscheme n hnm) hbc

end OrderedForest
end BoringMilliken
