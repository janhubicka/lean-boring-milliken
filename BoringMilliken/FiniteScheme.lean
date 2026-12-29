import BoringMilliken.FullScheme

/-! # Finite scheme approximations

The height-zero scheme is included. Realization, prefix separation,
coherence and reconstruction of compatible prefixes are proved prior
to imposing the subscheme order. -/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} {O : OrderedForest T} {B : O.BoringSystem}

structure FiniteScheme (O : OrderedForest T) (B : O.BoringSystem) (n : Nat) where
  block : Fin n → O.ExtensionBlock B
  source_zero : ∀ h : 0 < n, (block ⟨0,h⟩).source = 0
  consecutive : ∀ k (h : k+1 < n),
    (block ⟨k+1,h⟩).source = (block ⟨k,by omega⟩).finish + 1

namespace FiniteScheme
variable {n : Nat} (a : O.FiniteScheme B n)

@[ext] theorem ext_block {a b : O.FiniteScheme B n} (he : a.block = b.block) : a = b := by
  cases a
  cases b
  cases he
  rfl

def empty : O.FiniteScheme B 0 where
  block i := Fin.elim0 i
  source_zero h := False.elim (Nat.not_lt_zero _ h)
  consecutive _k h := False.elim (Nat.not_lt_zero _ h)

theorem eq_empty (a : O.FiniteScheme B 0) : a = empty := by
  apply ext_block
  funext i
  exact Fin.elim0 i

def truncate (m : Nat) (hm : m ≤ n) : O.FiniteScheme B m where
  block i := a.block ⟨i.val, by omega⟩
  source_zero h := a.source_zero (by omega)
  consecutive k h := a.consecutive k (by omega)

def identityBlock (s : Nat) : O.ExtensionBlock B :=
  ⟨s, 0, FullExtensionMap.identity s⟩

/-- Fill the tail of a finite scheme by identity maps on successive levels. -/
def extensionBlock (a : O.FiniteScheme B n) : Nat → O.ExtensionBlock B
  | 0 => if h : 0 < n then a.block ⟨0,h⟩ else identityBlock 0
  | k+1 => if h : k+1 < n then a.block ⟨k+1,h⟩
           else identityBlock ((extensionBlock a k).finish+1)

theorem extensionBlock_of_lt (k : Nat) (hk : k < n) :
    a.extensionBlock k = a.block ⟨k,hk⟩ := by
  cases k <;> simp [extensionBlock, hk]

def extend : O.FullScheme B where
  block := a.extensionBlock
  source_zero := by
    by_cases h : 0 < n
    · rw [a.extensionBlock_of_lt 0 h]
      exact a.source_zero h
    · simp [extensionBlock, h, identityBlock]
  consecutive k := by
    by_cases h : k+1 < n
    · rw [a.extensionBlock_of_lt (k+1) h, a.extensionBlock_of_lt k (by omega)]
      exact a.consecutive k h
    · simp [extensionBlock, h, identityBlock]

end FiniteScheme

namespace FullScheme

variable (f : O.FullScheme B)

def approx (n : Nat) : O.FiniteScheme B n where
  block i := f.block i
  source_zero _ := f.source_zero
  consecutive k _ := f.consecutive k

theorem prefix_truncate (n m : Nat) (hm : m ≤ n) :
    (f.approx n).truncate m hm = f.approx m := rfl

theorem prefix_extend (a : O.FiniteScheme B n) : a.extend.approx n = a := by
  apply FiniteScheme.ext_block
  funext i
  exact a.extensionBlock_of_lt i i.isLt

theorem prefix_surjective (n : Nat) : Function.Surjective
    (fun f : O.FullScheme B => f.approx n) :=
  fun a => ⟨a.extend, prefix_extend a⟩

theorem prefix_zero : f.approx 0 = FiniteScheme.empty :=
  FiniteScheme.eq_empty _

theorem prefix_separated {f g : O.FullScheme B}
    (h : ∀ n, f.approx n = g.approx n) : f = g := by
  apply ext_block
  funext k
  exact congrArg (fun a : O.FiniteScheme B (k+1) => a.block ⟨k,by omega⟩) (h (k+1))

theorem prefix_coherent {f g : O.FullScheme B} {n : Nat}
    (h : f.approx n = g.approx n) (m : Nat) (hm : m ≤ n) :
    f.approx m = g.approx m :=
  congrArg (fun a : O.FiniteScheme B n => a.truncate m hm) h

/-- The diagonal of a consistent sequence of finite schemes is a full scheme.
The only compatibility conditions on maps are their local source and
target levels, so they are retained by the diagonal. -/
def ofPrefixes (a : ∀ n, O.FiniteScheme B n)
    (ha : ∀ m n (h : m ≤ n), (a n).truncate m h = a m) : O.FullScheme B where
  block k := (a (k+1)).block ⟨k,by omega⟩
  source_zero := (a 1).source_zero (by omega)
  consecutive k := by
    have he := congrArg (fun b : O.FiniteScheme B (k+1) => b.block ⟨k,by omega⟩)
      (ha (k+1) (k+2) (by omega))
    change (a (k+2)).block ⟨k,by omega⟩ = (a (k+1)).block ⟨k,by omega⟩ at he
    change ((a (k+2)).block ⟨k+1,by omega⟩).source =
      ((a (k+1)).block ⟨k,by omega⟩).finish + 1
    rw [← he]
    exact (a (k+2)).consecutive k (by omega)

theorem ofPrefixes_prefix (a : ∀ n, O.FiniteScheme B n)
    (ha : ∀ m n (h : m ≤ n), (a n).truncate m h = a m) (n : Nat) :
    (ofPrefixes a ha).approx n = a n := by
  apply FiniteScheme.ext_block
  funext k
  have he := congrArg (fun b : O.FiniteScheme B (k.val+1) => b.block ⟨k,by omega⟩)
    (ha (k.val+1) n (by omega))
  exact he.symm

/-- It is enough for each pair of successive prefixes to agree. -/
theorem prefixes_compatible_of_succ (a : ∀ n, O.FiniteScheme B n)
    (ha : ∀ n, (a (n+1)).truncate n (by omega) = a n) :
    ∀ m n (h : m ≤ n), (a n).truncate m h = a m := by
  intro m n h
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have he := congrArg (fun b : O.FiniteScheme B n => b.truncate m h) (ha n)
    exact he.trans ih

theorem exists_scheme_of_compatible_prefixes (a : ∀ n, O.FiniteScheme B n)
    (ha : ∀ n, (a (n+1)).truncate n (by omega) = a n) :
    ∃ f : O.FullScheme B, ∀ n, f.approx n = a n :=
  ⟨ofPrefixes a (prefixes_compatible_of_succ a ha),
    ofPrefixes_prefix a (prefixes_compatible_of_succ a ha)⟩

end FullScheme
end OrderedForest
end BoringMilliken
