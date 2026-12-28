import BoringMilliken.ProtectedInitialLevels

/-! # Gap arithmetic for grafting above a protected finite prefix

The original levels below `n` are consecutive; the first gap reaches the
chosen tail roots, and every later gap is the corresponding tail gap.
-/
namespace BoringMilliken
namespace ProtectedInitialLevels
open OrderedForest

/-- Before the final protected level, there is no skipped ambient level. -/
theorem gap_before (n : Nat) (tail : Nat → Nat) (m : Nat) (hm : m + 1 < n) :
    strongGap (levels n tail) m = 0 := by
  have h₀ : levels n tail m = m := levels_before n tail (by omega)
  have h₁ : levels n tail (m + 1) = m + 1 := levels_before n tail hm
  unfold strongGap
  rw [h₀, h₁]
  omega

/-- The boundary above the last protected level is the original level `n`. -/
theorem cross_source (n : Nat) (tail : Nat → Nat) (m : Nat) (hm : m + 1 = n) :
    levels n tail m + 1 = n := by
  rw [levels_before n tail (by omega)]
  exact hm

/-- The crossing gap is exactly the first selected tail level. -/
theorem gap_cross (n : Nat) (tail : Nat → Nat) (m : Nat) (hm : m + 1 = n) :
    strongGap (levels n tail) m = tail 0 := by
  have h₀ : levels n tail m = m := levels_before n tail (by omega)
  have h₁ : levels n tail (m + 1) = n + tail 0 := by
    rw [hm]
    simpa using levels_tail n tail 0
  unfold strongGap
  rw [h₀, h₁]
  omega

/-- Beyond the protected prefix the source is the corresponding original
tail boundary, shifted by `n`. -/
theorem tail_source (n : Nat) (tail : Nat → Nat) (m : Nat) (hm : n ≤ m) :
    levels n tail m + 1 = n + (tail (m - n) + 1) := by
  have he : n + (m - n) = m := by omega
  have h₀ := levels_tail n tail (m - n)
  rw [he] at h₀
  rw [h₀]
  omega

/-- Beyond the protected prefix, the gap is exactly the corresponding gap
in the original tail. -/
theorem gap_tail (n : Nat) (tail : Nat → Nat) (m : Nat) (hm : n ≤ m) :
    strongGap (levels n tail) m = strongGap tail (m - n) := by
  have he : n + (m - n) = m := by omega
  have he' : n + ((m - n) + 1) = m + 1 := by omega
  have h₀ := levels_tail n tail (m - n)
  have h₁ := levels_tail n tail ((m - n) + 1)
  rw [he] at h₀
  rw [he'] at h₁
  unfold strongGap
  rw [h₀, h₁]
  omega

end ProtectedInitialLevels
end BoringMilliken
