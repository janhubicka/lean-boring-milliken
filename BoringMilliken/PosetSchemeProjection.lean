import BoringMilliken.PosetSchemeEmbedding
import BoringMilliken.SchemeNeighborhoodLift

/-! # Concrete scheme projection
The recursive binary word map enumerates precisely the selected levels
of the actual strong product, not just an abstract family of embeddings.
-/

namespace BoringMilliken.PosetWords

open BinaryNode OrderedForest Milliken.GeneralTree

namespace BinaryNode

def asWord {n : Nat} (x : BinaryNode n) : WordNode Bit := ⟨List.ofFn x.bits⟩

theorem asWord_length {n : Nat} (x : BinaryNode n) : x.asWord.word.length = n := by
  simp [asWord]

theorem asWord_append {n : Nat} (x : BinaryNode n) (b : Bit) :
    (x.append b).asWord = x.asWord.append b := by
  apply congrArg WordNode.mk
  change List.ofFn (Fin.snoc x.bits b) = List.ofFn x.bits ++ [b]
  rw [List.ofFn_succ_last]
  simp

theorem asWord_cast {n m : Nat} (h : n = m) (x : BinaryNode n) :
    (castNode h x).asWord = x.asWord := by
  cases h
  rfl

theorem asWord_injective_with_tree {n : Nat} {x y : BinaryNode n}
    (ht : x.tree = y.tree) (hw : x.asWord = y.asWord) : x = y := by
  cases x with
  | mk xt xb =>
    cases y with
    | mk yt yb =>
      cases ht
      have hh := congrArg WordNode.word hw
      change List.ofFn xb = List.ofFn yb at hh
      exact congrArg (BinaryNode.mk xt) (List.ofFn_injective hh)

end BinaryNode

namespace BinaryScheme

variable (f : BinaryScheme)

-- The actual indexed endpoint and its vector have the same underlying word.
theorem vectorMap_level {s h : Nat}
    (F : binaryOrdered.FullExtensionMap concreteBinaryModel.boringSystem s h)
    (x : BinaryNode s) :
    vectorLevel (s+h) (concreteBinaryModel.vectorMap F x) =
      binaryOrdered.enum (s+h) (F.image ((BinaryNode.enum s).symm x)) := rfl

theorem nodeImage_zero_word (x : BinaryNode 0) :
    (f.nodeImage 0 x).asWord = (f.projection x.tree).root := by
  let a := (BinaryNode.enum 0).symm x
  have he := congrArg (binaryOrdered.enum (0 + f.levels 0))
    (congrFun f.rootMap.rootProduct_toRoot a)
  change binaryOrdered.enum (0 + f.levels 0)
     ((binaryOrdered.enum (0 + f.levels 0)).symm
       ⟨binaryOrdered.rootIndexEquiv a, f.rootMap.rootProduct.1 (binaryOrdered.rootIndexEquiv a)⟩) =
     binaryOrdered.enum (0 + f.levels 0) (f.rootMap.image a) at he
  rw [Equiv.apply_symm_apply] at he
  have ht : binaryOrdered.rootIndexEquiv a = x.tree := by
    refine (binaryOrdered.rootIndexEquiv_apply a).trans ?_
    change (BinaryNode.enum 0 a).tree = x.tree
    rw [Equiv.apply_symm_apply]
  have hw := congrArg (fun z : binaryForest.Level (0+f.levels 0) => z.2.1) he
  change (f.rootMap.rootProduct.1 (binaryOrdered.rootIndexEquiv a)).1 =
    (concreteBinaryModel.vectorMap f.rootMap x).asWord at hw
  rw [ht] at hw
  rw [nodeImage, asWord_cast, f.projection_root]
  exact hw.symm

theorem nodeImage_append_word {n : Nat} (x : BinaryNode n) (b : Bit) :
    (f.nodeImage (n+1) (x.append b)).asWord =
      binaryOrdered.forestPathNode concreteBinaryModel.boringSystem
        (f.levels n + 1) (strongGap f.levels n) ((f.boundaryMap n).map.paths _)
        x.tree ((f.nodeImage n x).asWord.append b) (by
          rw [WordNode.ambient_level]
          change ((f.nodeImage n x).asWord.word ++ [b]).length = _
          simp [asWord_length]) := by
  let v := (f.nodeImage n x).append b
  have ht : v.tree = x.tree := f.nodeImage_tree n x
  have hlev : (binaryForest x.tree).level ((f.nodeImage n x).asWord.append b) = f.levels n + 1 := by
    rw [WordNode.ambient_level]
    change ((f.nodeImage n x).asWord.word ++ [b]).length = _
    simp [asWord_length]
  have he : (⟨x.tree, ⟨(f.nodeImage n x).asWord.append b, hlev⟩⟩ :
    binaryForest.Level (f.levels n + 1)) = vectorLevel _ v := by
    refine Sigma.ext ht.symm ?_
    apply heq_of_eq
    apply Subtype.ext
    change (f.nodeImage n x).asWord.append b = v.asWord
    exact (asWord_append _ _).symm
  obtain ⟨hz, _, hp⟩ := binaryOrdered.forestPathNode_spec concreteBinaryModel.boringSystem
    (f.levels n+1) (strongGap f.levels n) ((f.boundaryMap n).map.paths _)
    x.tree ((f.nodeImage n x).asWord.append b) hlev
  rw [he] at hp
  have hi : (binaryOrdered.enum (f.levels n+1)).symm (vectorLevel _ v) =
    (BinaryNode.enum (f.levels n+1)).symm v := by
    change ((BinaryNode.enum _).trans (vectorLevel _)).symm (vectorLevel _ v) = _
    simp
  rw [hi] at hp
  have hw := congrArg (fun z : binaryForest.Level ((f.levels n+1)+strongGap f.levels n) => z.2.1) hp
  change (concreteBinaryModel.vectorMap (f.boundaryMap n) v).asWord = _ at hw
  rw [nodeImage_append, asWord_cast]
  exact hw

/-- Each recursive image node belongs to the actual selected source level. -/
theorem nodeImage_mem (n : Nat) (x : BinaryNode n) :
    (f.nodeImage n x).asWord ∈ (f.projection x.tree).sourceLevel n := by
  induction n with
  | zero =>
    rw [f.nodeImage_zero_word]
    exact ⟨(f.projection x.tree).root_mem, (f.projection x.tree).root_level⟩
  | succ n ih =>
    obtain ⟨⟨v,b⟩, rfl⟩ := (splitEquiv n).surjective x
    change (f.nodeImage (n+1) (v.append b)).asWord ∈ (f.projection v.tree).sourceLevel (n+1)
    rw [f.nodeImage_append_word]
    exact binaryOrdered.selectedForestPaths_next_mem concreteBinaryModel.boringSystem
      f.levels f.levels_strict f.rootMap.rootProduct
      (fun k => (f.boundaryMap k).map.paths _) v.tree n
      (f.nodeImage n v).asWord (ih v) ((f.nodeImage n v).asWord.append b)
      (WordNode.covBy_append _ _)

/-- The selected image above the corresponding free bit is in its
immediate-child cone. -/
theorem nodeImage_append_above {n : Nat} (x : BinaryNode n) (b : Bit) :
    (f.nodeImage n x).asWord.append b ≤ (f.nodeImage (n+1) (x.append b)).asWord := by
  rw [← asWord_append]
  exact f.nodeImage_append_prefix x b

/-- Each selected level is exhausted by the binary vectors of the source
level. Strongness supplies uniqueness in the appropriate child cone. -/
theorem nodeImage_surjective (n : Nat) (i : Fin 2) (z : WordNode Bit)
    (hz : z ∈ (f.projection i).sourceLevel n) :
    ∃ x : BinaryNode n, x.tree = i ∧ (f.nodeImage n x).asWord = z := by
  induction n generalizing z with
  | zero =>
    let x : BinaryNode 0 := ⟨i, Fin.elim0⟩
    refine ⟨x, rfl, ?_⟩
    rw [f.nodeImage_zero_word]
    rw [(f.projection i).sourceLevel_zero_eq_singleton] at hz
    exact hz.symm
  | succ n ih =>
    obtain ⟨p, hp, hpl, hpz⟩ := (f.projection i).predecessor_exists n z hz.1 hz.2
    obtain ⟨x, hxi, hxp⟩ := ih p ⟨hp,hpl⟩
    have hne : p ≠ z := by
      intro he
      exact (ne_of_lt ((f.projection i).levels_strictMono (Nat.lt_succ_self n)))
        (hpl.symm.trans ((congrArg (binaryForest i).level he).trans hz.2))
    obtain ⟨suffix, hs⟩ := (WordNode.le_iff_prefix p z).1 hpz
    cases suffix with
    | nil =>
      apply False.elim
      apply hne
      cases p; cases z
      exact congrArg WordNode.mk (by simpa using hs)
    | cons b tail =>
      have habove : p.append b ≤ z := by
        change p.word ++ [b] <+: z.word
        refine ⟨tail, ?_⟩
        simpa [List.append_assoc] using hs
      have hmem := f.nodeImage_mem (n+1) (x.append b)
      change (f.nodeImage (n+1) (x.append b)).asWord ∈
        (f.projection x.tree).sourceLevel (n+1) at hmem
      rw [hxi] at hmem
      have ha := f.nodeImage_append_above x b
      rw [hxp] at ha
      obtain ⟨q, hq, hu⟩ := (f.projection i).successor_unique n p hp hpl
        (p.append b) (WordNode.covBy_append p b)
      exact ⟨x.append b, hxi, (hu _ ⟨hmem.1,hmem.2,ha⟩).trans
        (hu _ ⟨hz.1,hz.2,habove⟩).symm⟩

/-- A binary node on a specified source level is uniquely represented. -/
theorem nodeImage_injective (n : Nat) : Function.Injective (f.nodeImage n) := by
  intro x y he
  apply star_antisymm
  · apply (f.nodeImage_star_iff n x y).1
    rw [he]
    exact star_refl _
  · apply (f.nodeImage_star_iff n y x).1
    rw [he]
    exact star_refl _

/-- The precise selected-level representation, including both existence
and uniqueness of the source vector. -/
theorem nodeImage_iff (n : Nat) (i : Fin 2) (z : WordNode Bit) :
    z ∈ (f.projection i).sourceLevel n ↔
      ∃! x : BinaryNode n, x.tree = i ∧ (f.nodeImage n x).asWord = z := by
  constructor
  · intro hz
    obtain ⟨x, hxi, hxz⟩ := f.nodeImage_surjective n i z hz
    refine ⟨x, ⟨hxi,hxz⟩, ?_⟩
    rintro y ⟨hyi,hyz⟩
    apply f.nodeImage_injective n
    exact asWord_injective_with_tree
      ((f.nodeImage_tree n y).trans (hyi.trans (hxi.symm.trans (f.nodeImage_tree n x).symm)))
      (hyz.trans hxz.symm)
  · rintro ⟨x, ⟨hxi,hxz⟩, _⟩
    have hx := f.nodeImage_mem n x
    rwa [hxi,hxz] at hx

/-- The checked vector maps enumerate all and only the nodes of every
finite initial part of the actual strong product. -/
theorem nodeImage_initialPart_iff (N : Nat) (i : Fin 2) (z : WordNode Bit) :
    z ∈ (f.projection i).initialPart N ↔
      ∃ n < N, ∃ x : BinaryNode n, x.tree = i ∧ (f.nodeImage n x).asWord = z := by
  constructor
  · rintro ⟨hz,n,hn,hl⟩
    exact ⟨n,hn,f.nodeImage_surjective n i z ⟨hz,hl⟩⟩
  · rintro ⟨n,hn,x,hxi,hxz⟩
    have hx := f.nodeImage_mem n x
    rw [hxi,hxz] at hx
    exact ⟨hx.1,n,hn,hx.2⟩

/-- The selected ternary words are exactly the valid endpoint pairs
on each actual selected level. -/
theorem wordImage_range_iff {n : Nat} (w : Fin (f.levels n) → Letter) :
    (∃ u : Fin n → Letter, f.wordImage u = w) ↔
      (lowerNode w).asWord ∈ (f.projection 0).sourceLevel n ∧
      (upperNode w).asWord ∈ (f.projection 1).sourceLevel n := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [f.wordImage_lower, f.wordImage_upper]
    exact ⟨f.nodeImage_mem n (lowerNode u), f.nodeImage_mem n (upperNode u)⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨x,hxt,hx⟩ := f.nodeImage_surjective n 0 _ hl
    obtain ⟨y,hyt,hy⟩ := f.nodeImage_surjective n 1 _ hu
    have hxl : f.nodeImage n x = lowerNode w :=
      asWord_injective_with_tree ((f.nodeImage_tree n x).trans hxt) hx
    have hyu : f.nodeImage n y = upperNode w :=
      asWord_injective_with_tree ((f.nodeImage_tree n y).trans hyt) hy
    have hxy : StarLE x y := (f.nodeImage_star_iff n x y).1 (by
      rw [hxl,hyu]; exact word_valid w)
    obtain ⟨u,hul,huu⟩ := (decode_word x y hxt hyt).1 hxy
    refine ⟨u, ?_⟩
    have h1 : lowerNode (f.wordImage u) = lowerNode w := by
      rw [f.wordImage_lower,hul,hxl]
    have h2 : upperNode (f.wordImage u) = upperNode w := by
      rw [f.wordImage_upper,huu,hyu]
    funext j
    exact endpoints_injective _ _ (congrArg (fun z => z.bits j) h1)
      (congrArg (fun z => z.bits j) h2)

/-- The selected scheme map reproduces source letters at free splits,
and its two endpoints are genuine selected nodes. -/
theorem image_endpoints_mem (w : Word) :
    (⟨(f.image w).map lower⟩ : WordNode Bit) ∈ (f.projection 0).sourceLevel w.length ∧
    (⟨(f.image w).map upper⟩ : WordNode Bit) ∈ (f.projection 1).sourceLevel w.length := by
  induction w using List.ofFnRec with
  | h n w =>
    rw [image_ofFn]
    simp only [List.length_ofFn, List.map_ofFn]
    exact (f.wordImage_range_iff (f.wordImage w)).1 ⟨w,rfl⟩

/-- All realized finite strong approximations inherit the order
embedding by restricting the full scheme to the specified height. -/
noncomputable def finiteOrderEmbedding (N : Nat) :
    {w : AllAmalgamation // w.word.length < N} ↪o AllAmalgamation :=
  (OrderEmbedding.subtype (fun w : AllAmalgamation => w.word.length < N)).trans f.orderEmbedding

/-- The selected word representation is intrinsic to the selected
frontiers up to the source height, even for finite approximations. -/
theorem nodeImage_word_eq_of_sourceLevel_eq (g : BinaryScheme) (n : Nat)
    (he : ∀ j ≤ n, ∀ i, (f.projection i).sourceLevel j = (g.projection i).sourceLevel j)
    (x : BinaryNode n) :
    (f.nodeImage n x).asWord = (g.nodeImage n x).asWord := by
  induction n with
  | zero =>
    rw [f.nodeImage_zero_word, g.nodeImage_zero_word]
    have h := he 0 le_rfl x.tree
    rw [(f.projection x.tree).sourceLevel_zero_eq_singleton,
      (g.projection x.tree).sourceLevel_zero_eq_singleton] at h
    exact Set.singleton_injective h
  | succ n ih =>
    obtain ⟨⟨v,b⟩, rfl⟩ := (splitEquiv n).surjective x
    let p := (f.nodeImage n v).asWord
    have hp : p ∈ (f.projection v.tree).sourceLevel n := f.nodeImage_mem n v
    have hf := f.nodeImage_mem (n+1) (v.append b)
    have hg := g.nodeImage_mem (n+1) (v.append b)
    change (g.nodeImage (n+1) (v.append b)).asWord ∈
      (g.projection v.tree).sourceLevel (n+1) at hg
    rw [← he (n+1) le_rfl v.tree] at hg
    have ha := f.nodeImage_append_above v b
    have hb := g.nodeImage_append_above v b
    rw [← ih (fun j hj => he j (by omega)) v] at hb
    obtain ⟨q,hq,hu⟩ := (f.projection v.tree).successor_unique n p hp.1 hp.2
      (p.append b) (WordNode.covBy_append p b)
    exact (hu _ ⟨hf.1,hf.2,ha⟩).trans (hu _ ⟨hg.1,hg.2,hb⟩).symm

theorem nodeImage_word_eq_of_projection_eq (g : BinaryScheme)
    (he : f.projection = g.projection) (n : Nat) (x : BinaryNode n) :
    (f.nodeImage n x).asWord = (g.nodeImage n x).asWord :=
  f.nodeImage_word_eq_of_sourceLevel_eq g n (fun j _ i => by rw [he]) x

/-- Agreement of finite projected carriers already suffices for agreement
of the word maps on the corresponding finite source levels. -/
theorem nodeImage_word_eq_of_initialPart_eq (g : BinaryScheme) {N n : Nat}
    (he : ∀ i, (f.projection i).initialPart N = (g.projection i).initialPart N)
    (hn : n < N) (x : BinaryNode n) :
    (f.nodeImage n x).asWord = (g.nodeImage n x).asWord :=
  f.nodeImage_word_eq_of_sourceLevel_eq g n (fun j hj i =>
    FullScheme.projection_sourceLevel_eq_of_initialPart_eq he i (by omega)) x

theorem wordImage_endpoints (w : Word) :
    let p := List.equivSigmaTuple w
    (⟨(f.image w).map lower⟩ : WordNode Bit) = (f.nodeImage p.1 (lowerNode p.2)).asWord ∧
    (⟨(f.image w).map upper⟩ : WordNode Bit) = (f.nodeImage p.1 (upperNode p.2)).asWord := by
  intro p
  change (⟨(List.ofFn (f.wordImage p.2)).map lower⟩ : WordNode Bit) = _ ∧
    (⟨(List.ofFn (f.wordImage p.2)).map upper⟩ : WordNode Bit) = _
  rw [List.map_ofFn,List.map_ofFn]
  exact ⟨congrArg asWord (f.wordImage_lower p.2),congrArg asWord (f.wordImage_upper p.2)⟩

theorem word_eq_of_maps {u v : Word}
    (hl : u.map lower = v.map lower) (hu : u.map upper = v.map upper) : u = v := by
  apply List.IsPrefix.eq_of_length
    (prefix_of_endpoint_prefixes (by rw [hl]) (by rw [hu]))
  simpa using congrArg List.length hl

/-- All full completions of the same strong product induce the same
ternary word map. -/
theorem image_eq_of_projection_eq (g : BinaryScheme) (he : f.projection = g.projection) :
    f.image = g.image := by
  funext w
  have hf := f.wordImage_endpoints w
  have hg := g.wordImage_endpoints w
  have hl := hf.1.trans ((f.nodeImage_word_eq_of_projection_eq g he _ _).trans hg.1.symm)
  have hu := hf.2.trans ((f.nodeImage_word_eq_of_projection_eq g he _ _).trans hg.2.symm)
  exact word_eq_of_maps (congrArg WordNode.word hl) (congrArg WordNode.word hu)

/-- No choice of an infinite extension changes the finite poset map
induced by an actual finite strong approximation. -/
theorem image_eq_of_initialPart_eq (g : BinaryScheme) {N : Nat}
    (he : ∀ i, (f.projection i).initialPart N = (g.projection i).initialPart N)
    (w : Word) (hw : w.length < N) : f.image w = g.image w := by
  have hf := f.wordImage_endpoints w
  have hg := g.wordImage_endpoints w
  have hlen : (List.equivSigmaTuple w).1 < N := hw
  have hl := hf.1.trans ((f.nodeImage_word_eq_of_initialPart_eq g he hlen _).trans hg.1.symm)
  have hu := hf.2.trans ((f.nodeImage_word_eq_of_initialPart_eq g he hlen _).trans hg.2.symm)
  exact word_eq_of_maps (congrArg WordNode.word hl) (congrArg WordNode.word hu)

/-- Exact range criterion in the list representation used for the poset. -/
theorem image_range_iff (z : Word) :
    (∃ w, f.image w = z) ↔ ∃ n,
      (⟨z.map lower⟩ : WordNode Bit) ∈ (f.projection 0).sourceLevel n ∧
      (⟨z.map upper⟩ : WordNode Bit) ∈ (f.projection 1).sourceLevel n := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.length,f.image_endpoints_mem w⟩
  · rintro ⟨n,hl,hu⟩
    induction z using List.ofFnRec with
    | h m z =>
      have hm : m = f.levels n := by
        have h := hl.2
        rw [WordNode.ambient_level] at h
        change ((List.ofFn z).map lower).length = f.levels n at h
        simpa using h
      subst m
      have h : (lowerNode z).asWord ∈ (f.projection 0).sourceLevel n ∧
          (upperNode z).asWord ∈ (f.projection 1).sourceLevel n := by
        rw [List.map_ofFn] at hl hu
        exact ⟨hl,hu⟩
      obtain ⟨w,hw⟩ := (f.wordImage_range_iff z).2 h
      exact ⟨List.ofFn w,by rw [f.image_ofFn,hw]⟩

/-- Containment of actual selected carriers implies containment of the
corresponding ternary-word ranges. -/
theorem image_range_mono (g : BinaryScheme)
    (h : ∀ i, (g.projection i).carrier ⊆ (f.projection i).carrier)
    (z : Word) (hz : ∃ w, g.image w = z) : ∃ w, f.image w = z := by
  obtain ⟨n,hl,hu⟩ := (g.image_range_iff z).1 hz
  have hl' := h 0 hl.1
  have hu' := h 1 hu.1
  obtain ⟨m,hm⟩ := (f.projection 0).carrier_levels _ hl'
  have huLevel : (binaryForest 1).level (⟨z.map upper⟩ : WordNode Bit) = f.levels m := by
    have hlLevel := hm
    change (binaryForest 0).level (⟨z.map lower⟩ : WordNode Bit) = f.levels m at hlLevel
    rw [WordNode.ambient_level] at hlLevel ⊢
    simpa using hlLevel
  exact (f.image_range_iff z).2 ⟨m,⟨hl',hm⟩,⟨hu',huLevel⟩⟩

/-- Every selected binary node is an endpoint of an imaged ternary word.
In fact words using only L and R suffice, since their two source bit
strings are identical. -/
theorem node_endpoints_cover (i : Fin 2) (z : WordNode Bit)
    (hz : z ∈ (f.projection i).carrier) :
    ∃ w, (if i = 0 then ⟨(f.image w).map lower⟩ else ⟨(f.image w).map upper⟩ : WordNode Bit) = z := by
  obtain ⟨n,hn⟩ := (f.projection i).carrier_levels z hz
  obtain ⟨x,hxi,hxz⟩ := f.nodeImage_surjective n i z ⟨hz,hn⟩
  let v : Fin n → Letter := fun j => if x.bits j = 0 then L else R
  have hv (j : Fin n) : lower (v j) = x.bits j ∧ upper (v j) = x.bits j := by
    have h : x.bits j = 0 ∨ x.bits j = 1 := by
      have hlt := (x.bits j).isLt
      rcases Nat.eq_zero_or_pos (x.bits j).val with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases h with h | h <;> simp [v,h,lower,upper] <;> decide
  refine ⟨List.ofFn v,?_⟩
  rw [f.image_ofFn]
  simp only [List.map_ofFn]
  by_cases hi : i = 0
  · simp only [hi,ite_true]
    have hx : lowerNode v = x := by
      cases x with
      | mk t bits =>
        have ht : t = 0 := hxi.trans hi
        cases ht
        exact congrArg (BinaryNode.mk 0) (funext fun j => (hv j).1)
    exact (congrArg asWord (f.wordImage_lower v)).trans (by rw [hx,hxz])
  · simp only [hi,ite_false]
    have hi' : i = 1 := by
      fin_cases i <;> simp_all
    have hx : upperNode v = x := by
      cases x with
      | mk t bits =>
        have ht : t = 1 := hxi.trans hi'
        cases ht
        exact congrArg (BinaryNode.mk 1) (funext fun j => (hv j).2)
    exact (congrArg asWord (f.wordImage_upper v)).trans (by rw [hx,hxz])

/-- Exact equivalence between containment of poset word ranges and
containment of the corresponding strong products. -/
theorem image_range_subset_iff (g : BinaryScheme) :
    Set.range g.image ⊆ Set.range f.image ↔
      ∀ i, (g.projection i).carrier ⊆ (f.projection i).carrier := by
  constructor
  · intro h i z hz
    obtain ⟨w,hz'⟩ := g.node_endpoints_cover i z hz
    obtain ⟨v,hv⟩ := h (Set.mem_range_self w)
    have hm := f.image_endpoints_mem v
    rw [hv] at hm
    by_cases hi : i = 0
    · simp only [hi,ite_true] at hz' ⊢
      rw [hi,← hz']
      exact hm.1.1
    · have hi' : i = 1 := by fin_cases i <;> simp_all
      simp only [hi,ite_false] at hz'
      rw [hi',← hz']
      exact hm.2.1
  · intro h z hz
    exact f.image_range_mono g h z hz

end BinaryScheme
end BoringMilliken.PosetWords
