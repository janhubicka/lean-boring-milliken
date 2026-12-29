import BoringMilliken.FullExtensionMap
import BoringMilliken.SelectedForestPaths

/-! # Infinite full boring extension schemes

A block remembers its absolute source level, its gap and its full
boring extension map. Blocks, rather than only the projected levels,
are the approximations of the scheme space. The same block type can
be used in finite approximations and in shifted tails.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

structure ExtensionBlock where
  source : Nat
  gap : Nat
  map : O.FullExtensionMap B source gap

namespace ExtensionBlock
variable {O B} (b : O.ExtensionBlock B)

def finish : Nat := b.source + b.gap

/-- Reindex a block at its specified source and target. -/
def asMap (s h : Nat) (hs : b.source = s) (ht : b.finish = s + h) :
    O.FullExtensionMap B s h := by
  have hh : b.gap = h := by
    have := ht
    unfold finish at this
    omega
  exact hs ▸ hh ▸ b.map

end ExtensionBlock

/-- A full scheme uses the entire level immediately following the preceding
target as the source of each next block. Its first source is level zero. -/
structure FullScheme where
  block : Nat → O.ExtensionBlock B
  source_zero : (block 0).source = 0
  consecutive : ∀ n, (block (n + 1)).source = (block n).finish + 1

namespace FullScheme
variable {O B} (f : O.FullScheme B)

def levels (n : Nat) : Nat := (f.block n).finish

theorem levels_strict : StrictMono f.levels := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hs := f.consecutive n
  change (f.block n).finish < (f.block (n + 1)).finish
  unfold ExtensionBlock.finish at *
  omega

def rootMap : O.FullExtensionMap B 0 (f.levels 0) :=
  (f.block 0).asMap 0 (f.levels 0) f.source_zero (Nat.zero_add _).symm

def boundaryMap (n : Nat) :
    O.FullExtensionMap B (f.levels n + 1) (strongGap f.levels n) :=
  (f.block (n + 1)).asMap _ _ (f.consecutive n)
    (strongGap_eq f.levels f.levels_strict n).symm

/-- Construct the scheme from its root map and full later boundary maps. -/
def ofMaps (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n)) : O.FullScheme B where
  block
    | 0 => ⟨0, L 0, r⟩
    | n + 1 => ⟨L n + 1, strongGap L n, p n⟩
  source_zero := rfl
  consecutive n := by
    cases n with
    | zero => simp [ExtensionBlock.finish]
    | succ n =>
      change L (n+1) + 1 = ((L n + 1) + strongGap L n) + 1
      rw [strongGap_eq L hl n]

theorem ofMaps_levels (L : Nat → Nat) (hl : StrictMono L)
    (r : O.FullExtensionMap B 0 (L 0))
    (p : ∀ n, O.FullExtensionMap B (L n + 1) (strongGap L n)) :
    (ofMaps L hl r p).levels = L := by
  funext n
  cases n with
  | zero => exact Nat.zero_add _
  | succ n => exact strongGap_eq L hl n

/-- The selected forest rooted at the image of the first map; at every later
level use precisely the restriction of the full map to the child boundary. -/
noncomputable def projection : ∀ i, Milliken.GeneralTree.StrongSubtree (T i) :=
  O.selectedForestPaths B f.levels f.levels_strict f.rootMap.rootProduct
    (fun n => (f.boundaryMap n).map.paths B)

theorem projection_levels (i : Fin d) : (f.projection i).levels = f.levels := rfl

theorem projection_boring :
    O.BoringStrongProduct B f.projection f.levels f.projection_levels f.levels_strict := by
  exact O.selectedForestPaths_boring B f.levels f.levels_strict f.rootMap.rootProduct
    (fun n => (f.boundaryMap n).map.paths B) (fun n => (f.boundaryMap n).paths_boring)

/-- The root product is literally the image of the full root map. -/
theorem projection_root (i : Fin d) :
    (f.projection i).root = (f.rootMap.rootProduct.1 i).1 := rfl

/-- The projected boundary map is the restriction of the scheme's full map. -/
theorem projection_boundary_agrees (n : Nat)
    (a : Fin (O.width (f.levels n + 1)))
    (z : Fin (O.width ((f.levels n + 1) + strongGap f.levels n)))
    (hz : (O.strongBoundaryMap B f.projection f.levels f.projection_levels n
      (strongGap f.levels n) (strongGap_eq f.levels f.levels_strict n)).endpoint a = some z) :
    (f.boundaryMap n).image a = z :=
  O.selectedForestPaths_boundary_endpoint B f.levels f.levels_strict
    f.rootMap.rootProduct (fun n => (f.boundaryMap n).map.paths B) n a z hz

@[ext] theorem ext_block {f g : O.FullScheme B} (he : f.block = g.block) : f = g := by
  cases f
  cases g
  cases he
  rfl

end FullScheme
end OrderedForest
end BoringMilliken
