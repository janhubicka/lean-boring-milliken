import BoringMilliken.SchemeOneStep

/-! # Finite-height tail equivalence

Relative comparison of a finite graft is exactly comparison in the
rebased tail of the containing finite prefix, including height zero.
-/
namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

/-- Concatenate a finite cone scheme at the exact cut of a finite scheme. -/
noncomputable def graftFiniteCones {k s : Nat} (hs : a.cut = s)
    (b : (O.allLevelConeModel B s).ordered.FiniteScheme (O.allLevelConeModel B s).boringSystem k) :
    O.FiniteScheme B (n+k) := (a.graftCones s hs b.extend).approx (n+k)

theorem graftFiniteCones_prefix {k s : Nat} (hs : a.cut = s)
    (b : (O.allLevelConeModel B s).ordered.FiniteScheme (O.allLevelConeModel B s).boringSystem k)
    {j : Nat} (hj : j<n) :
    (a.graftFiniteCones hs b).block ⟨j,by omega⟩ = a.block ⟨j,hj⟩ :=
  a.graftCones_block_prefix s hs b.extend hj

theorem graftFiniteCones_tail {k s : Nat} (hs : a.cut = s)
    (b : (O.allLevelConeModel B s).ordered.FiniteScheme (O.allLevelConeModel B s).boringSystem k)
    (j : Fin k) :
    (a.graftFiniteCones hs b).block ⟨n+j,by omega⟩ = O.blockFromCones B s (b.block j) := by
  change (a.graftCones s hs b.extend).block (n+j) = _
  rw [a.graftCones_block_tail]
  exact congrArg (O.blockFromCones B s) (b.extensionBlock_of_lt j j.isLt)

/-- The finite-height version of the exact tail comparison:
an ambient finite prefix of height m+l is enough; no assumption on
the arbitrary continuation beyond it is needed. -/
theorem graftFiniteCones_rangeSubscheme_iff {k m l s : Nat} {f : O.FullScheme B}
    (hs : a.cut = s) (hf : s = (f.block m).source)
    (ha : a.RangeSubscheme (f.approx m))
    (b : (O.allLevelConeModel B s).ordered.FiniteScheme (O.allLevelConeModel B s).boringSystem k) :
    (a.graftFiniteCones hs b).RangeSubscheme (f.approx (m+l)) ↔
      b.RangeSubscheme ((f.rebaseTail m s hf).approx l) := by
  let c := a.graftFiniteCones hs b
  let p := f.rebaseTail m s hf
  have hb (j : Fin k) : c.block ⟨n+j,by omega⟩ = O.blockFromCones B s (b.block j) :=
    a.graftFiniteCones_tail hs b j
  have hc (j : Fin k) : c.levels ⟨n+j,by omega⟩ = s+b.levels j := by
    change (c.block ⟨n+j,by omega⟩).finish = s+(b.block j).finish
    rw [hb,O.blockFromCones_finish]
  have hp (j : Nat) : f.block (m+j) = O.blockFromCones B s (p.block j) :=
    (f.rebaseTail_recover m s hf j).symm
  have hpl (j : Nat) : s+p.levels j = f.levels (m+j) :=
    f.rebaseTail_levels m s hf j
  have hjm (j : Nat) (hj : s≤f.levels j) : m≤j := by
    by_contra hn
    have hbad := f.finish_lt_source (show j < m by omega)
    rw [← hf] at hbad
    omega
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj⟩ := h.levels ⟨n+i,by omega⟩
      change c.levels ⟨n+i,by omega⟩ = f.levels j at hj
      rw [hc] at hj
      have hmb := hjm j (by omega)
      refine ⟨⟨j-m,by have := j.isLt; omega⟩,?_⟩
      change b.levels i = p.levels (j-m)
      have hh := hpl (j-m)
      rw [show m+(j-m)=j by omega] at hh
      omega
    · intro i j hlo hhi
      have hmj : m+j < m+l := by have := j.isLt; omega
      have h := h.respects ⟨n+i,by omega⟩ ⟨m+j,hmj⟩
      change (c.block ⟨n+i,by omega⟩).source ≤ (f.block (m+j)).finish →
        (f.block (m+j)).finish ≤ (c.block ⟨n+i,by omega⟩).finish →
        (c.block ⟨n+i,by omega⟩).Respects (f.block (m+j)) at h
      rw [hb,hp] at h
      apply (O.blockFromCones_respects_iff B s _ _).mp
      apply h
      · rw [O.blockFromCones_source,O.blockFromCones_finish]
        exact Nat.add_le_add_left hlo s
      · rw [O.blockFromCones_finish,O.blockFromCones_finish]
        exact Nat.add_le_add_left hhi s
  · intro h
    constructor
    · intro i
      by_cases hi : i.val<n
      · obtain ⟨j,hj⟩ := ha.levels ⟨i,hi⟩
        refine ⟨⟨j,by have := j.isLt; omega⟩,?_⟩
        change (c.block i).finish = (f.block j).finish
        rw [show c.block i = a.block ⟨i,hi⟩ from a.graftFiniteCones_prefix hs b hi]
        exact hj
      · let i' : Fin k := ⟨i-n,by have := i.isLt; omega⟩
        have hie : i = ⟨n+i',by omega⟩ := Fin.ext (by dsimp [i']; omega)
        obtain ⟨j,hj⟩ := h.levels i'
        refine ⟨⟨m+j,by have := j.isLt; omega⟩,?_⟩
        change c.levels i = f.levels (m+j)
        rw [hie,hc,← hpl]
        exact congrArg (s+·) hj
    · intro i j hlo hhi
      by_cases hi : i.val<n
      · change (c.block i).source ≤ f.levels j at hlo
        change f.levels j ≤ (c.block i).finish at hhi
        rw [show c.block i = a.block ⟨i,hi⟩ from a.graftFiniteCones_prefix hs b hi] at hlo hhi ⊢
        exact FiniteScheme.respects_of_prefix ha ⟨i,hi⟩ j hlo hhi
      · let i' : Fin k := ⟨i-n,by have := i.isLt; omega⟩
        have hie : i = ⟨n+i',by omega⟩ := Fin.ext (by dsimp [i']; omega)
        change (c.block i).source ≤ f.levels j at hlo
        rw [hie,hb,O.blockFromCones_source] at hlo
        have hmb := hjm j (by omega)
        let j' : Fin l := ⟨j-m,by have := j.isLt; omega⟩
        have hje : j.val = m+j' := by dsimp [j']; omega
        have hlow : (b.block i').source ≤ p.levels j' := by
          rw [hje,← hpl] at hlo
          omega
        have hhigh : p.levels j' ≤ b.levels i' := by
          change f.levels j ≤ c.levels i at hhi
          rw [hje,← hpl,hie,hc] at hhi
          omega
        have hres := h.respects i' j' hlow hhigh
        change (c.block i).Respects (f.block j)
        rw [hie,hb,hje,hp]
        exact (O.blockFromCones_respects_iff B s _ _).mpr hres

end FiniteScheme
end OrderedForest
end BoringMilliken
