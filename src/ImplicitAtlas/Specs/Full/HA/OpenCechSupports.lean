import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.SheafOperations

/-!
# Open covers, Čech cohomology and supports — Pardon A.4.1–9, A.4.11 (arXiv:1309.2370v6, pp. 119–122)

SPEC module: definitions, and the claims of the lemmas as `Prop`s (`…Statement`).  Nothing
here asserts a proved conclusion; the only theorems are elementary well-definedness facts
(restriction of supported sections, `cechPatch` comparisons, monotonicity of subquotients).

## Dictionary

| Pardon | Lean |
| --- | --- |
| Remark A.4.1 (refinements, filtered system) | `OpenCechCover`, `CoverRefinement`, `RefinementIndependenceStatement`, `CoverDirectedStatement` |
| Remark A.4.2 (empty cover) | `emptyCover`, `EmptyCoverFinalStatement`, `EmptySpaceStatement` |
| Def. A.4.3, (A.4.1) `Ȟ•(X; F)` | `cechAlt`, `cechD`, `cechCoverH`, `openCechH` (direct limit over all covers and refinements) |
| Def. A.4.3, `Ȟ•_K`, `Ȟ•_c` | `removeCompact`, `supportedSections`, `supportedModule`, `openCechHK`, `compactCechH` |
| Lemma A.4.4 | `finiteCechH`, `cechColimIncl`, `FiniteCoversStatement` |
| Lemma A.4.5 | `compactToOpenAmbient`, `CompactSupportsStatement` |
| Def. A.4.6 (i), (ii) | `pullbackAmbient`, `PullbackStatement`; `compactPullbackAmbient`, `CompactPullbackStatement` |
| Lemma A.4.7 | `OpenCechCover.extend`, `extendCochain`, `extendAmbient`, `ExtensionByZeroStatement` |
| Lemma A.4.8 | `FiniteFiberStatement` |
| Lemma A.4.9 | `PullbackEquivariance`, `actAmbient`, `unitPullbackAmbient`, `QuotientInvariantsStatement` |
| Lemma A.4.11 (open side) | `OpenCechCover.RefinedByCompact`, `CompactRefinementStatement`; the compact-cover side (A.4.10) and the comparison are HA05 |

## Conventions

* A cover is `{U_α}_{α ∈ A}` with an arbitrary index type `A : Type` (empty cover, repeated
  opens, non-injective refinements are allowed).  Pardon's product over subsets `S ⊆ A`,
  `|S| = p+1`, with signs made canonical by orientation lines (footnote 42), is rendered by
  *alternating* cochains on tuples `Fin (p+1) → A` (`cechAlt`): `c(t ∘ σ) = sgn σ · c(t)` and
  `c(t) = 0` for repeated indices.
* The Čech cohomology of one cover is alternating cocycles modulo coboundaries, taken inside the
  cocycles, so that no unproved fact (`d(alt) ⊆ alt`, `d² = 0`) is needed to write it down; those
  facts are `CechComplexStatement`.
* The direct limit is the explicit colimit "`⨁ H` modulo `[f^*z] = [z]` for *every*
  refinement `f`", computed on cocycles, `cechColim`; `Ȟ_c` adds the relations of the
  inclusions `F_K ⊆ F_L`.  Both are `Type 1` modules because covers are indexed by arbitrary
  `Type`s.
* The natural maps of A.4.6–9 are given by an *ambient* linear map `g` between the direct sums
  of cochains.  The claim of each lemma is stated with `InducesMap`/`InducesIso`: `g` carries
  cocycles to cocycles and relations to relations (so induces a map of colimits), and the induced
  map is bijective.  The map is thereby the canonical one, not "some isomorphism".
* Sheaf hypotheses (`OpenSheafCondition`), properness, compactness, finiteness of fibers and the
  invertibility of `#Γ` appear exactly where the paper has them.

## A.4.9 and the equivariant structure

The `Γ`-equivariance of `π^*F` is "by functoriality" in the paper.  The library has no
identification `γ^*π^*F ≅ π^*F`, so the action is recorded as the datum `PullbackEquivariance`
(characterised by being trivial on pulled back sections, which determines it since sections of
`π^*F` are locally of this form); `PullbackEquivarianceExists` asserts the datum exists, and
`QuotientInvariantsStatement` is asserted for every such datum.  The three arrows of A.4.9
are asserted through their composite `Ȟ•(X/Γ; F) → Ȟ•(X; π^*F)^Γ`: injective with image the
invariants (the first arrow is induced by the unit `F → π_*π^*F`, the last by A.4.6; the
middle one is the exactness of invariants for `ℤ[1/#Γ]`-modules).
-/

open CategoryTheory TopologicalSpace Opposite
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Elementwise restriction lemmas -/

theorem ModuleDiagram.res_res_apply {I : Type} [Preorder I] (F : ModuleDiagram R I)
    {U V W : I} (h : V ≤ U) (k : W ≤ V) (x : F.obj U) :
    F.res V W k (F.res U V h x) = F.res U W (k.trans h) x :=
  congrArg (fun g => g.hom x) (F.res_comp U V W h k)

theorem ModuleDiagram.res_self_apply {I : Type} [Preorder I] (F : ModuleDiagram R I) {U : I}
    (h : U ≤ U) (x : F.obj U) : F.res U U h x = x :=
  congrArg (fun g => g.hom x) (F.res_id U)

theorem ModuleDiagram.hom_res_apply {F G : OpenModule R X} (u : F.Hom G) {U V : Opens X}
    (h : V ≤ U) (x : F.obj U) :
    u.app (op V) (F.res U V h x) = G.res U V h (u.app (op U) x) :=
  congrArg (fun g => g.hom x) (u.naturality (homOfLE h).op)

/-! ### Supports: sections supported in a compact set, A.4.3 -/

section Supports
variable [T2Space X]

/-- `U \ K` for a compact `K`, as an open set (compact sets of a Hausdorff space are closed). -/
def removeCompact (U : Opens X) (K : KSet X) : Opens X :=
  ⟨U.1 \ K.1, U.2.sdiff K.2.isClosed⟩

theorem removeCompact_le (U : Opens X) (K : KSet X) : removeCompact U K ≤ U :=
  fun _ hx => hx.1

theorem removeCompact_mono {U V : Opens X} (h : V ≤ U) (K : KSet X) :
    removeCompact V K ≤ removeCompact U K :=
  fun _ hx => ⟨h hx.1, hx.2⟩

theorem removeCompact_anti {K L : KSet X} (h : K ≤ L) (U : Opens X) :
    removeCompact U L ≤ removeCompact U K :=
  fun _ hx => ⟨hx.1, fun hk => hx.2 ((show K.1 ⊆ L.1 from h) hk)⟩

/-- The restriction `F(U) → F(U \ K)`. -/
def offRestriction (F : OpenModule R X) (U : Opens X) (K : KSet X) :
    F.obj U ⟶ F.obj (removeCompact U K) :=
  F.res U _ (removeCompact_le U K)

/-- A.4.3: `ker[F(U) → F(U \ K)]`, the sections over `U` supported in `K`. -/
def supportedSections (F : OpenModule R X) (U : Opens X) (K : KSet X) :
    Submodule R (F.obj U) :=
  LinearMap.ker (offRestriction F U K).hom

theorem supportedSections_res (F : OpenModule R X) {U V : Opens X} (h : V ≤ U) (K : KSet X)
    {x : F.obj U} (hx : x ∈ supportedSections F U K) :
    F.res U V h x ∈ supportedSections F V K := by
  have hx' : F.res U (removeCompact U K) (removeCompact_le U K) x = 0 := hx
  change F.res V (removeCompact V K) (removeCompact_le V K) (F.res U V h x) = 0
  rw [F.res_res_apply h, ← F.res_res_apply (removeCompact_le U K) (removeCompact_mono h K) x,
    hx']
  exact map_zero (F.res _ _ _).hom

theorem supportedSections_mono (F : OpenModule R X) (U : Opens X) {K L : KSet X} (h : K ≤ L) :
    supportedSections F U K ≤ supportedSections F U L := by
  intro x hx
  have hx' : F.res U (removeCompact U K) (removeCompact_le U K) x = 0 := hx
  change F.res U (removeCompact U L) (removeCompact_le U L) x = 0
  rw [← F.res_res_apply (removeCompact_le U K) (removeCompact_anti h U) x, hx']
  exact map_zero (F.res _ _ _).hom

/-- The coefficient presheaf `U ↦ ker[F(U) → F(U \ K)]` used for `Ȟ_K` (A.4.3). -/
def supportedModule (F : OpenModule R X) (K : KSet X) : OpenModule R X where
  obj U := ModuleCat.of R (supportedSections F U K)
  res U V h := ModuleCat.ofHom
    ((F.res U V h).hom.restrict (fun _ hx => supportedSections_res F h K hx))
  res_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (F.res_self_apply le_rfl x.1)
  res_comp U V W h k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (F.res_res_apply h k x.1)

/-- The inclusion of the supported sections into `F`. -/
def supportedInclusion (F : OpenModule R X) (K : KSet X) : (supportedModule F K).Hom F where
  app U := ModuleCat.ofHom (supportedSections F U.unop K).subtype
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Enlarging the support. -/
def supportedMono (F : OpenModule R X) {K L : KSet X} (h : K ≤ L) :
    (supportedModule F K).Hom (supportedModule F L) where
  app U := ModuleCat.ofHom (Submodule.inclusion (supportedSections_mono F U.unop h))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

end Supports


/-! ### Open covers and refinements, Remarks A.4.1–2 and Definition A.4.3 -/

/-- A cover `{U_α}_{α ∈ A}` of `X` by open sets.  The index type is arbitrary: the empty cover
(Remark A.4.2: it covers `∅`), repeated sets and several indices carrying the same open set
are all allowed. -/
structure OpenCechCover (X : Type) [TopologicalSpace X] where
  ι : Type
  set : ι → Opens X
  covers : ∀ x : X, ∃ a, x ∈ set a

/-- Remark A.4.1: a refinement of `V = {U_α}_{α∈A}` is a cover `W = {U_β}_{β∈B}` together with
`f : B → A` such that `U_β ⊆ U_{f β}`.  No injectivity or monotonicity is assumed. -/
structure CoverRefinement (V W : OpenCechCover X) where
  toFun : W.ι → V.ι
  le : ∀ b, W.set b ≤ V.set (toFun b)

/-- The identity refinement. -/
def CoverRefinement.refl (V : OpenCechCover X) : CoverRefinement V V :=
  ⟨fun a => a, fun _ => le_rfl⟩

/-- The intersection `⋂_{i} U_{t i}` of finitely many members of a cover (the whole space for
the empty tuple). -/
def cechPatch (V : OpenCechCover X) {n : ℕ} (t : Fin n → V.ι) : Opens X :=
  ⟨{x | ∀ i, x ∈ V.set (t i)}, by
    convert isOpen_iInter_of_finite fun i => (V.set (t i)).2 using 1
    ext x
    simp⟩

/-- Passing to a sub-tuple (a face or a permutation) enlarges the intersection. -/
theorem cechPatch_le_comp (V : OpenCechCover X) {m n : ℕ} (t : Fin m → V.ι) (g : Fin n → Fin m) :
    cechPatch V t ≤ cechPatch V (t ∘ g) :=
  fun _ hx j => hx (g j)

/-- A refinement compares the intersections. -/
theorem cechPatch_refine {V W : OpenCechCover X} (f : CoverRefinement V W) {n : ℕ}
    (t : Fin n → W.ι) : cechPatch W t ≤ cechPatch V (f.toFun ∘ t) :=
  fun _ hx j => f.le (t j) (hx j)

/-! ### The alternating Čech complex of a cover, A.4.1

Pardon takes the product over subsets `S ⊆ A` with `|S| = p + 1`, and remarks (footnote 42)
that the signs are made canonical by tensoring with orientation lines.  Here `S` is replaced by
tuples `t : Fin (p+1) → A`; alternating cochains (`c(t ∘ σ) = sgn σ · c(t)`, `c(t) = 0` for
non-injective `t`) are the sections of `F(⋂_{α∈S} U_α)` tensored with the orientation line of
`S`.  The cochains below form the ambient module; the alternating ones the actual complex. -/

/-- All families `c(t) ∈ F(⋂_i U_{t i})`, indexed by tuples of length `p + 1`. -/
abbrev CechCochains (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) : Type :=
  ∀ t : Fin (p + 1) → V.ι, F.obj (cechPatch V t)

/-- The Čech differential `(dc)(t₀,…,t_{p+1}) = ∑ᵢ (-1)^i c(t₀,…,t̂ᵢ,…,t_{p+1})|`. -/
def cechD (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) :
    CechCochains F V p →ₗ[R] CechCochains F V (p + 1) where
  toFun c t := ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (F.res (cechPatch V (t ∘ i.succAbove)) (cechPatch V t)
      (cechPatch_le_comp V t i.succAbove)).hom (c (t ∘ i.succAbove))
  map_add' c c' := by
    funext t
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Alternating cochains: skew-symmetric under permutations of the tuple, zero on tuples with a
repeated index. -/
def cechAlt (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) :
    Submodule R (CechCochains F V p) where
  carrier := {c | (∀ t : Fin (p + 1) → V.ι, ¬ Function.Injective t → c t = 0) ∧
    ∀ (σ : Equiv.Perm (Fin (p + 1))) (t : Fin (p + 1) → V.ι),
      (F.res (cechPatch V (t ∘ σ)) (cechPatch V t) (cechPatch_le_comp V t σ)).hom (c (t ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • c t}
  zero_mem' := ⟨fun _ _ => rfl, fun σ t => by simp⟩
  add_mem' := by
    rintro a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
    refine ⟨fun t ht => by simp [ha₁ t ht, hb₁ t ht], fun σ t => ?_⟩
    simp only [Pi.add_apply, map_add, ha₂ σ t, hb₂ σ t, smul_add]
  smul_mem' := by
    rintro r c ⟨h₁, h₂⟩
    refine ⟨fun t ht => by simp [h₁ t ht], fun σ t => ?_⟩
    simp only [Pi.smul_apply, map_smul, h₂ σ t]
    exact smul_comm _ _ _

/-- Alternating cocycles. -/
def cechCocycles (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) :
    Submodule R (CechCochains F V p) :=
  cechAlt F V p ⊓ LinearMap.ker (cechD F V p)

/-- Coboundaries `d(alternating (p-1)-cochains)`; none in degree `0`. -/
def cechCoboundaries (F : OpenModule R X) (V : OpenCechCover X) :
    (p : ℕ) → Submodule R (CechCochains F V p)
  | 0 => ⊥
  | p + 1 => Submodule.map (cechD F V p) (cechAlt F V p)

/-- The Čech cohomology `H^p` of one cover: alternating cocycles modulo coboundaries.  (The
quotient is taken inside the cocycles, so no claim about `d(alt) ⊆ alt` or `d² = 0` is needed
to state it; those are `CechComplexStatement` below.) -/
abbrev cechCoverH (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ) : Type :=
  ↥(cechCocycles F V p) ⧸ (cechCoboundaries F V p).comap (cechCocycles F V p).subtype

/-- Statement: the alternating cochains are stable under `d`, and `d² = 0` (A.4.1). -/
def CechComplexStatement (F : OpenModule R X) : Prop :=
  ∀ (V : OpenCechCover X) (p : ℕ),
    (∀ c ∈ cechAlt F V p, cechD F V p c ∈ cechAlt F V (p + 1)) ∧
    ∀ c : CechCochains F V p, cechD F V (p + 1) (cechD F V p c) = 0

/-! ### Maps of cochains from a refinement and a coefficient map -/

/-- The map on cochains induced by a refinement `f : V ⟶ W` and a map of coefficient presheaves
`u : F → G`: `(f^*c)(t) = u(c(f ∘ t))|`. -/
def cechMap {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (f : CoverRefinement V W) (p : ℕ) :
    CechCochains F V p →ₗ[R] CechCochains G W p where
  toFun c t := (G.res (cechPatch V (f.toFun ∘ t)) (cechPatch W t) (cechPatch_refine f t)).hom
    ((u.app (op (cechPatch V (f.toFun ∘ t)))).hom (c (f.toFun ∘ t)))
  map_add' c c' := by
    funext t
    simp only [Pi.add_apply, map_add]
  map_smul' r c := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

/-- Statement: `cechMap u f` preserves alternating cochains and commutes with `d`; it carries
cocycles to cocycles and coboundaries to coboundaries. -/
def CechMapStatement {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (f : CoverRefinement V W) (p : ℕ) : Prop :=
  (∀ c ∈ cechAlt F V p, cechMap u f p c ∈ cechAlt G W p) ∧
  (∀ c, cechD G W p (cechMap u f p c) = cechMap u f (p + 1) (cechD F V p c))

/-! ### The direct limit over covers -/

/-- The ambient module `⨁_V C^p(V; F)` of the direct limit over all covers. -/
def CechAmbient (F : OpenModule R X) (p : ℕ) : Type 1 :=
  ⨁ V : OpenCechCover X, CechCochains F V p

instance (F : OpenModule R X) (p : ℕ) : AddCommGroup (CechAmbient F p) :=
  inferInstanceAs (AddCommGroup (⨁ V : OpenCechCover X, CechCochains F V p))

instance (F : OpenModule R X) (p : ℕ) : Module R (CechAmbient F p) :=
  inferInstanceAs (Module R (⨁ V : OpenCechCover X, CechCochains F V p))

open Classical in
/-- `⨁_{V ∈ 𝒞} Z^p(V; F)`, a submodule of the ambient module. -/
def cechZ (𝒞 : Set (OpenCechCover X)) (F : OpenModule R X) (p : ℕ) :
    Submodule R (CechAmbient F p) :=
  ⨆ V ∈ 𝒞, Submodule.map (DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V)
    (cechCocycles F V p)

open Classical in
/-- The relations of the direct limit over the covers `𝒞`: coboundaries, and
`[f^* z] = [z]` for every refinement `f : V ⟶ W` of covers in `𝒞` (Remark A.4.1: different
refinements are all imposed, they agree on cohomology). -/
def cechRel (𝒞 : Set (OpenCechCover X)) (F : OpenModule R X) (p : ℕ) :
    Submodule R (CechAmbient F p) :=
  (⨆ V ∈ 𝒞, Submodule.map (DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V)
    (cechCoboundaries F V p)) ⊔
  Submodule.span R {y | ∃ (V W : OpenCechCover X) (_ : V ∈ 𝒞) (_ : W ∈ 𝒞)
    (f : CoverRefinement V W) (z : CechCochains F V p), z ∈ cechCocycles F V p ∧
    y = DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) W
        (cechMap (𝟙 F.diagram) f p z) -
      DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V z}

/-- `colim_{V ∈ 𝒞} Ȟ^p(V; F)`, over the covers in `𝒞` and all their refinements. -/
abbrev cechColim (𝒞 : Set (OpenCechCover X)) (F : OpenModule R X) (p : ℕ) : Type 1 :=
  ↥(cechZ 𝒞 F p) ⧸ (cechRel 𝒞 F p).comap (cechZ 𝒞 F p).subtype

/-- A.4.3, (A.4.1): `Ȟ^p(X; F) = colim_{X = ⋃ U_α} H^p[ ⨁_p ∏_{|S| = p+1} F(⋂_S U_α)[-p] ]`
over all open covers. -/
abbrev openCechH (F : OpenModule R X) (p : ℕ) : Type 1 := cechColim Set.univ F p

/-- The same colimit over finite covers only (A.4.4). -/
abbrev finiteCechH (F : OpenModule R X) (p : ℕ) : Type 1 :=
  cechColim {V : OpenCechCover X | Finite V.ι} F p

/-- A map of ambient modules which sends cocycles to cocycles and relations to relations
induces a map of the quotients. -/
def subQuotMap {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {Z B : Submodule R P} {Z' B' : Submodule R Q} (g : P →ₗ[R] Q)
    (hZ : ∀ z ∈ Z, g z ∈ Z') (hB : ∀ b ∈ B, g b ∈ B') :
    (↥Z ⧸ B.comap Z.subtype) →ₗ[R] (↥Z' ⧸ B'.comap Z'.subtype) :=
  Submodule.mapQ _ _ (g.restrict hZ) (fun b hb => hB b hb)

/-- The compatibility conditions of an ambient map with the cocycles and relations. -/
def InducesMap {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (Z B : Submodule R P) (Z' B' : Submodule R Q) (g : P →ₗ[R] Q) : Prop :=
  (∀ z ∈ Z, g z ∈ Z') ∧ ∀ b ∈ B, g b ∈ B'

/-- The ambient map `g` induces a well defined map of the quotients, and this map is bijective. -/
def InducesIso {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (Z B : Submodule R P) (Z' B' : Submodule R Q) (g : P →ₗ[R] Q) : Prop :=
  ∃ h : InducesMap Z B Z' B' g, Function.Bijective (subQuotMap g h.1 h.2)

theorem cechZ_mono {𝒞 𝒟 : Set (OpenCechCover X)} (h : 𝒞 ⊆ 𝒟) (F : OpenModule R X) (p : ℕ) :
    cechZ 𝒞 F p ≤ cechZ 𝒟 F p :=
  iSup₂_mono' fun V hV => ⟨V, h hV, le_rfl⟩

theorem cechRel_mono {𝒞 𝒟 : Set (OpenCechCover X)} (h : 𝒞 ⊆ 𝒟) (F : OpenModule R X) (p : ℕ) :
    cechRel 𝒞 F p ≤ cechRel 𝒟 F p :=
  sup_le_sup (iSup₂_mono' fun V hV => ⟨V, h hV, le_rfl⟩)
    (Submodule.span_mono fun _ ⟨V, W, hV, hW, f, z, hz, hy⟩ =>
      ⟨V, W, h hV, h hW, f, z, hz, hy⟩)

/-- The natural map `colim_{𝒞} → colim_{𝒟}` for `𝒞 ⊆ 𝒟`. -/
def cechColimIncl {𝒞 𝒟 : Set (OpenCechCover X)} (h : 𝒞 ⊆ 𝒟) (F : OpenModule R X) (p : ℕ) :
    cechColim 𝒞 F p →ₗ[R] cechColim 𝒟 F p :=
  subQuotMap LinearMap.id (fun _ hz => cechZ_mono h F p hz) (fun _ hb => cechRel_mono h F p hb)

/-- Remark A.4.1: any two refinements `V ⟶ W` induce the same map on cohomology (the relevant
space of refinements is contractible or empty). -/
def RefinementIndependenceStatement (F : OpenModule R X) : Prop :=
  ∀ (V W : OpenCechCover X) (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V p),
    z ∈ cechCocycles F V p →
      cechMap (𝟙 F.diagram) f p z - cechMap (𝟙 F.diagram) g p z ∈ cechCoboundaries F W p

/-- Remark A.4.1: the covers are directed by refinement, so the systems defining the Čech
cohomologies are filtered. -/
def CoverDirectedStatement (X : Type) [TopologicalSpace X] : Prop :=
  ∀ V W : OpenCechCover X, ∃ U : OpenCechCover X,
    Nonempty (CoverRefinement V U) ∧ Nonempty (CoverRefinement W U)

/-- The empty cover of the empty space. -/
def emptyCover (X : Type) [TopologicalSpace X] [IsEmpty X] : OpenCechCover X where
  ι := Empty
  set := fun e => e.elim
  covers := fun x => isEmptyElim x

/-- Remark A.4.2: the empty cover is a final object of the covers of `∅`: every cover has
exactly one refinement by it. -/
def EmptyCoverFinalStatement (X : Type) [TopologicalSpace X] [IsEmpty X] : Prop :=
  ∀ V : OpenCechCover X, Nonempty (CoverRefinement V (emptyCover X)) ∧
    Subsingleton (CoverRefinement V (emptyCover X))

/-- Remark A.4.2: `Ȟ^•(∅; -) = 0`, because the empty cover is a final object. -/
def EmptySpaceStatement (R X : Type) [CommRing R] [TopologicalSpace X] [IsEmpty X] : Prop :=
  ∀ (F : OpenModule R X) (p : ℕ), Subsingleton (openCechH F p)

/-- Lemma A.4.4: on a compact space finite covers suffice. -/
def FiniteCoversStatement (F : OpenModule R X) [CompactSpace X] : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    Function.Bijective (cechColimIncl (𝒞 := {V : OpenCechCover X | Finite V.ι})
      (𝒟 := Set.univ) (Set.subset_univ _) F p)


/-! ### Supports and compact supports, A.4.3 -/

section CompactSupports
variable [T2Space X]

/-- `Ȟ^p_K(X; F)`: the construction (A.4.1) with every `F(U)` replaced by `ker[F(U) → F(U \ K)]`. -/
abbrev openCechHK (F : OpenModule R X) (K : KSet X) (p : ℕ) : Type 1 :=
  openCechH (supportedModule F K) p

/-- The ambient module `⨁_{K, V} C^p(V; F_K)` of `Ȟ^p_c = colim_{K ⊆ X} Ȟ^p_K`. -/
def CompactCechAmbient (F : OpenModule R X) (p : ℕ) : Type 1 :=
  ⨁ KV : KSet X × OpenCechCover X, CechCochains (supportedModule F KV.1) KV.2 p

instance (F : OpenModule R X) (p : ℕ) : AddCommGroup (CompactCechAmbient F p) :=
  inferInstanceAs (AddCommGroup
    (⨁ KV : KSet X × OpenCechCover X, CechCochains (supportedModule F KV.1) KV.2 p))

instance (F : OpenModule R X) (p : ℕ) : Module R (CompactCechAmbient F p) :=
  inferInstanceAs (Module R
    (⨁ KV : KSet X × OpenCechCover X, CechCochains (supportedModule F KV.1) KV.2 p))

open Classical in
/-- All cocycles `Z^p(V; F_K)` over all pairs `(K, V)`. -/
def compactCechZ (F : OpenModule R X) (p : ℕ) : Submodule R (CompactCechAmbient F p) :=
  ⨆ KV : KSet X × OpenCechCover X, Submodule.map
    (DirectSum.lof R (KSet X × OpenCechCover X)
      (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) KV)
    (cechCocycles (supportedModule F KV.1) KV.2 p)

open Classical in
/-- The relations of `colim_{K} colim_{V}`: coboundaries; `[f^*z] = [z]` for refinements at a
fixed `K`; and `[ι z] = [z]` for the inclusions `F_K ⊆ F_L` of coefficients, `K ⊆ L`. -/
def compactCechRel (F : OpenModule R X) (p : ℕ) : Submodule R (CompactCechAmbient F p) :=
  (⨆ KV : KSet X × OpenCechCover X, Submodule.map
    (DirectSum.lof R (KSet X × OpenCechCover X)
      (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) KV)
    (cechCoboundaries (supportedModule F KV.1) KV.2 p)) ⊔
  Submodule.span R
    {y | (∃ (K : KSet X) (V W : OpenCechCover X) (f : CoverRefinement V W)
        (z : CechCochains (supportedModule F K) V p), z ∈ cechCocycles (supportedModule F K) V p ∧
        y = DirectSum.lof R (KSet X × OpenCechCover X)
            (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, W)
            (cechMap (𝟙 (supportedModule F K).diagram) f p z) -
          DirectSum.lof R (KSet X × OpenCechCover X)
            (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, V) z) ∨
      (∃ (K L : KSet X) (h : K ≤ L) (V : OpenCechCover X)
        (z : CechCochains (supportedModule F K) V p), z ∈ cechCocycles (supportedModule F K) V p ∧
        y = DirectSum.lof R (KSet X × OpenCechCover X)
            (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (L, V)
            (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) -
          DirectSum.lof R (KSet X × OpenCechCover X)
            (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, V) z)}

/-- A.4.3: `Ȟ^p_c(X; F) = colim_{K ⊆ X} Ȟ^p_K(X; F)`, the colimit over compact `K`. -/
abbrev compactCechH (F : OpenModule R X) (p : ℕ) : Type 1 :=
  ↥(compactCechZ F p) ⧸ (compactCechRel F p).comap (compactCechZ F p).subtype

open Classical in
/-- The ambient map of the natural map `Ȟ^p_c(X; F) → Ȟ^p(X; F)` (A.4.5): forget the support
condition. -/
def compactToOpenAmbient (F : OpenModule R X) (p : ℕ) :
    CompactCechAmbient F p →ₗ[R] CechAmbient F p :=
  DirectSum.toModule R (KSet X × OpenCechCover X) (CechAmbient F p) fun KV =>
    DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) KV.2 ∘ₗ
      cechMap (supportedInclusion F KV.1) (CoverRefinement.refl KV.2) p

/-- Lemma A.4.5: on a compact space the natural map `Ȟ^•_c(X; F) → Ȟ^•(X; F)` is an
isomorphism. -/
def CompactSupportsStatement (F : OpenModule R X) [CompactSpace X] : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    InducesIso (compactCechZ F p) (compactCechRel F p) (cechZ Set.univ F p)
      (cechRel Set.univ F p) (compactToOpenAmbient F p)

end CompactSupports

/-! ### Pullback of covers and the maps `f^*`, Definition A.4.6 -/

/-- The preimage of a cover of `Y` is a cover of `X`, with the same indices. -/
def OpenCechCover.comap (f : C(X, Y)) (V : OpenCechCover Y) : OpenCechCover X where
  ι := V.ι
  set a := Opens.comap f (V.set a)
  covers x := (V.covers (f x)).imp fun _ ha => ha

/-- `C^p(V; f_*F) = C^p(f^{-1}V; F)`: the identification of the Čech complexes of Definition
A.4.6, as a map (restriction along the equality of intersections). -/
def pullbackCochain (f : C(X, Y)) (F : OpenModule R X) (V : OpenCechCover Y) (p : ℕ) :
    CechCochains (directOpen f F) V p →ₗ[R] CechCochains F (V.comap f) p where
  toFun c t := (F.res (Opens.comap f (cechPatch V t)) (cechPatch (V.comap f) t)
    (fun _ hx i => hx i)).hom (c t)
  map_add' c c' := by
    funext t
    exact map_add (F.res _ _ _).hom (c t) (c' t)
  map_smul' r c := by
    funext t
    exact map_smul (F.res _ _ _).hom r (c t)

open Classical in
/-- The ambient map of `f^* : Ȟ^p(Y; f_*F) → Ȟ^p(X; F)`. -/
def pullbackAmbient (f : C(X, Y)) (F : OpenModule R X) (p : ℕ) :
    CechAmbient (directOpen f F) p →ₗ[R] CechAmbient F p :=
  DirectSum.toModule R (OpenCechCover Y) (CechAmbient F p) fun V =>
    DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) (V.comap f) ∘ₗ
      pullbackCochain f F V p

/-- Definition A.4.6 (i): the pullback `f^* : Ȟ^•(Y; f_*F) → Ȟ^•(X; F)` for `F ∈ Shv X` is
well defined (cocycles to cocycles, relations to relations). -/
def PullbackStatement (f : C(X, Y)) (F : OpenModule R X) : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    InducesMap (cechZ Set.univ (directOpen f F) p) (cechRel Set.univ (directOpen f F) p)
      (cechZ Set.univ F p) (cechRel Set.univ F p) (pullbackAmbient f F p)

section ProperPullback
variable [T2Space X] [T2Space Y] (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))

/-- Sections of `f_*F` supported in `K` pull back to sections supported in `f⁻¹K`. -/
theorem supportedSections_pullback (F : OpenModule R X) (W : Opens Y) (K : KSet Y)
    {s : F.obj (Opens.comap f W)} (hs : s ∈ supportedSections (directOpen f F) W K)
    {P : Opens X} (h : P ≤ Opens.comap f W) :
    F.res (Opens.comap f W) P h s ∈ supportedSections F P (preK f hf K) := by
  have hs' : F.res (Opens.comap f W) (Opens.comap f (removeCompact W K))
      (fun _ hx => hx.1) s = 0 := hs
  have hle : removeCompact P (preK f hf K) ≤ Opens.comap f (removeCompact W K) :=
    fun _ hx => ⟨h hx.1, hx.2⟩
  change F.res P (removeCompact P (preK f hf K)) (removeCompact_le P (preK f hf K))
    (F.res (Opens.comap f W) P h s) = 0
  rw [F.res_res_apply h, ← F.res_res_apply (show Opens.comap f (removeCompact W K) ≤
      Opens.comap f W from fun _ hx => hx.1) hle s, hs']
  exact map_zero (F.res _ _ _).hom

/-- `C^p(V; (f_*F)_K) → C^p(f^{-1}V; F_{f^{-1}K})`. -/
def compactPullbackCochain (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ) :
    CechCochains (supportedModule (directOpen f F) K) V p →ₗ[R]
      CechCochains (supportedModule F (preK f hf K)) (V.comap f) p where
  toFun c t := ⟨(F.res (Opens.comap f (cechPatch V t)) (cechPatch (V.comap f) t)
      (fun _ hx i => hx i)).hom (c t).1,
    supportedSections_pullback f hf F (cechPatch V t) K (c t).2 _⟩
  map_add' c c' := by
    funext t
    exact Subtype.ext (map_add (F.res _ _ _).hom (c t).1 (c' t).1)
  map_smul' r c := by
    funext t
    exact Subtype.ext (map_smul (F.res _ _ _).hom r (c t).1)

open Classical in
/-- The ambient map of `f^* : Ȟ^p_c(Y; f_*F) → Ȟ^p_c(X; F)` for a proper `f`. -/
def compactPullbackAmbient (F : OpenModule R X) (p : ℕ) :
    CompactCechAmbient (directOpen f F) p →ₗ[R] CompactCechAmbient F p :=
  DirectSum.toModule R (KSet Y × OpenCechCover Y) (CompactCechAmbient F p) fun KV =>
    DirectSum.lof R (KSet X × OpenCechCover X)
      (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (preK f hf KV.1, KV.2.comap f) ∘ₗ
      compactPullbackCochain f hf F KV.1 KV.2 p

/-- Definition A.4.6 (ii): for a proper `f`, the pullback `f^* : Ȟ^•_c(Y; f_*F) → Ȟ^•_c(X; F)`
is well defined. -/
def CompactPullbackStatement (F : OpenModule R X) : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    InducesMap (compactCechZ (directOpen f F) p) (compactCechRel (directOpen f F) p)
      (compactCechZ F p) (compactCechRel F p) (compactPullbackAmbient f hf F p)

/-- Lemma A.4.8: for a proper map with finite fibers, `f^*` is an isomorphism on `Ȟ^•` and on
`Ȟ^•_c`. -/
def FiniteFiberStatement [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (F : OpenModule R X) : Prop :=
  (∀ y : Y, (f ⁻¹' {y}).Finite) → OpenSheafCondition F → ∀ p : ℕ,
    InducesIso (cechZ Set.univ (directOpen f F) p) (cechRel Set.univ (directOpen f F) p)
      (cechZ Set.univ F p) (cechRel Set.univ F p) (pullbackAmbient f F p) ∧
    InducesIso (compactCechZ (directOpen f F) p) (compactCechRel (directOpen f F) p)
      (compactCechZ F p) (compactCechRel F p) (compactPullbackAmbient f hf F p)

end ProperPullback

/-! ### Compact refinements, for A.4.11 -/

/-- `V` is refined by the finite compact cover `{K_i}`: each `K_i` lies in some member of `V`
(A.4.11, "open cover refined by `{K_i}_{i=1}^n`"). -/
def OpenCechCover.RefinedByCompact (V : OpenCechCover X) {n : ℕ} (K : Fin n → KSet X) : Prop :=
  ∃ g : Fin n → V.ι, ∀ i, (K i).1 ⊆ (V.set (g i) : Set X)

/-- On a compact Hausdorff space every open cover has a finite compact refinement; this is the
cofinality used in Lemmas A.4.4, A.4.11. -/
def CompactRefinementStatement (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    Prop :=
  ∀ V : OpenCechCover X, ∃ (n : ℕ) (K : Fin n → KSet X),
    (⋃ i, (K i).1) = Set.univ ∧ V.RefinedByCompact K


/-! ### Extension by zero along an open embedding, Lemma A.4.7 -/

section ExtensionByZero
variable [T2Space X] [T2Space Y] {j : C(X, Y)} (hj : Topology.IsOpenEmbedding j)

/-- The compact set `j(K) ⊆ Y`. -/
def imageK (j : C(X, Y)) (K : KSet X) : KSet Y := ⟨j '' K.1, K.2.image j.continuous⟩

/-- (A.4.2), `f_!`: add `Y \ K` to the images of the members of a cover of `X`. -/
def OpenCechCover.extend (K : KSet X) (V : OpenCechCover X) : OpenCechCover Y where
  ι := Option V.ι
  set
    | none => removeCompact ⊤ (imageK j K)
    | some a => ⟨j '' (V.set a : Set X), hj.isOpenMap _ (V.set a).2⟩
  covers y := by
    by_cases hy : y ∈ j '' K.1
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨a, ha⟩ := V.covers x
      exact ⟨some a, ⟨x, ha, rfl⟩⟩
    · exact ⟨none, ⟨Set.mem_univ y, hy⟩⟩

omit [T2Space X] in
theorem extend_range (K : KSet X) (V : OpenCechCover X) (o : Option V.ι) (ho : o.isSome = true)
    {y : Y} (hy : y ∈ (V.extend hj K).set o) : y ∈ Set.range j := by
  cases o with
  | none => simp at ho
  | some a =>
    obtain ⟨x, _, rfl⟩ := (hy : y ∈ j '' (V.set a : Set X))
    exact ⟨x, rfl⟩

omit [T2Space X] in
theorem extend_mem (K : KSet X) (V : OpenCechCover X) (o : Option V.ι) (ho : o.isSome = true)
    {x : X} (hy : j x ∈ (V.extend hj K).set o) : x ∈ V.set (o.get ho) := by
  cases o with
  | none => simp at ho
  | some a =>
    obtain ⟨x', hx', hxx⟩ := (hy : j x ∈ j '' (V.set a : Set X))
    have : x' = x := hj.toIsEmbedding.injective hxx
    subst this
    exact hx'

/-- The extension by zero of a section over `⋂ U_{t'}`, supported in `K`, to a section of
`f_!F` over the image of the intersection. -/
def extendCochain (F : OpenModule R X) (K : KSet X) (V : OpenCechCover X) (p : ℕ) :
    CechCochains (supportedModule F K) V p →ₗ[R]
      CechCochains (supportedModule (extensionByZero j hj F) (imageK j K)) (V.extend hj K) p where
  toFun c t :=
    if h : ∀ i, (t i).isSome = true then
      ⟨⟨(F.res (cechPatch V (fun i => (t i).get (h i)))
          (Opens.comap j (cechPatch (V.extend hj K) t))
          (fun x hx i => extend_mem hj K V (t i) (h i) (hx i))).hom
          (c (fun i => (t i).get (h i))).1,
        fun y hy hout => absurd (extend_range hj K V (t 0) (h 0) (hy 0)) hout⟩,
        Subtype.ext (by
          have hc := (c (fun i => (t i).get (h i))).2
          have hc' : F.res (cechPatch V (fun i => (t i).get (h i)))
              (removeCompact (cechPatch V (fun i => (t i).get (h i))) K)
              (removeCompact_le _ K) (c (fun i => (t i).get (h i))).1 = 0 := hc
          change F.res (Opens.comap j (cechPatch (V.extend hj K) t))
            (Opens.comap j (removeCompact (cechPatch (V.extend hj K) t) (imageK j K)))
            (fun _ hx => hx.1) ((F.res (cechPatch V (fun i => (t i).get (h i)))
              (Opens.comap j (cechPatch (V.extend hj K) t))
              (fun x hx i => extend_mem hj K V (t i) (h i) (hx i))).hom
              (c (fun i => (t i).get (h i))).1) = 0
          rw [F.res_res_apply]
          have hle : Opens.comap j (removeCompact (cechPatch (V.extend hj K) t) (imageK j K)) ≤
              removeCompact (cechPatch V (fun i => (t i).get (h i))) K :=
            fun x hx => ⟨fun i => extend_mem hj K V (t i) (h i) (hx.1 i),
              fun hxK => hx.2 ⟨x, hxK, rfl⟩⟩
          rw [← F.res_res_apply (removeCompact_le _ K) hle, hc']
          exact map_zero (F.res _ _ _).hom)⟩
    else 0
  map_add' c c' := by
    funext t
    by_cases h : ∀ i, (t i).isSome = true
    · simp only [Pi.add_apply, dif_pos h]
      exact Subtype.ext (Subtype.ext (map_add (F.res _ _ _).hom _ _))
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' r c := by
    funext t
    by_cases h : ∀ i, (t i).isSome = true
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos h]
      exact Subtype.ext (Subtype.ext (map_smul (F.res _ _ _).hom r _))
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg h, smul_zero]

open Classical in
/-- The ambient map of `f_! : Ȟ^p_c(X; F) → Ȟ^p_c(Y; f_!F)` (A.4.3, via (A.4.2)). -/
def extendAmbient (F : OpenModule R X) (p : ℕ) :
    CompactCechAmbient F p →ₗ[R] CompactCechAmbient (extensionByZero j hj F) p :=
  DirectSum.toModule R (KSet X × OpenCechCover X) (CompactCechAmbient (extensionByZero j hj F) p)
    fun KV => DirectSum.lof R (KSet Y × OpenCechCover Y)
      (fun KV => CechCochains (supportedModule (extensionByZero j hj F) KV.1) KV.2 p)
      (imageK j KV.1, KV.2.extend hj KV.1) ∘ₗ extendCochain hj F KV.1 KV.2 p

/-- Lemma A.4.7: for the inclusion `f` of an open subset, `f_! : Ȟ^•_c(X; F) → Ȟ^•_c(Y; f_!F)`
is a natural isomorphism. -/
def ExtensionByZeroStatement (F : OpenModule R X) : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    InducesIso (compactCechZ F p) (compactCechRel F p)
      (compactCechZ (extensionByZero j hj F) p) (compactCechRel (extensionByZero j hj F) p)
      (extendAmbient hj F p)

end ExtensionByZero


/-! ### Finite quotients, Lemma A.4.9

`Γ` is a finite group acting on `X`, `π : X → X/Γ` is the quotient map and `F` a sheaf on `X/Γ`
of modules over a ring in which `#Γ` is invertible (`ℤ[1/#Γ]`-modules).  The sheaf `π^*F` is
canonically `Γ`-equivariant ("by functoriality", as Pardon writes).  This action is not present
in the library as an isomorphism `γ^*π^*F ≅ π^*F`, so it is recorded as explicit data
`PullbackEquivariance`, *characterised* by the one property that determines it: it is the
identity on sections pulled back from `F` (`act_pulled`), and the sections of `π^*F` are locally of
this form.  The existence of this data is the separate statement `PullbackEquivarianceExists`;
`QuotientInvariantsStatement` is then asserted for every such datum (which is unique). -/

section Quotient
variable (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- The quotient space `X/Γ`. -/
abbrev OrbitSpace : Type := Quotient (MulAction.orbitRel Γ X)

/-- The quotient map `π : X → X/Γ`. -/
def orbitQuotientMap : C(X, OrbitSpace Γ X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The action of `γ` as a continuous self-map of `X`. -/
def smulMap (γ : Γ) : C(X, X) := ⟨fun x => γ • x, continuous_const_smul γ⟩

variable {Γ X}

omit [ContinuousConstSMul Γ X] in
theorem orbitQuotientMap_smul (γ : Γ) (x : X) :
    orbitQuotientMap Γ X (γ • x) = orbitQuotientMap Γ X x :=
  Quotient.sound ⟨γ, rfl⟩

theorem pullback_image_subset (γ : Γ) (W : Opens X) (V : Opens (OrbitSpace Γ X))
    (h : orbitQuotientMap Γ X '' W.1 ⊆ V.1) :
    orbitQuotientMap Γ X '' (Opens.comap (smulMap Γ X γ) W).1 ⊆ V.1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← orbitQuotientMap_smul γ x]
  exact h ⟨γ • x, hx, rfl⟩

/-- A `Γ`-equivariant structure on `π^*F`, characterised by being the identity on pulled back
sections (`act_pulled`); `act γ W : (π^*F)(W) → (π^*F)(γ⁻¹ W)` and compatibility with
restriction. -/
structure PullbackEquivariance (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (F : OpenModule R (OrbitSpace Γ X)) where
  act : ∀ (γ : Γ) (W : Opens X), (inverseOpen (orbitQuotientMap Γ X) F).obj W ⟶
    (inverseOpen (orbitQuotientMap Γ X) F).obj (Opens.comap (smulMap Γ X γ) W)
  act_res : ∀ (γ : Γ) {W W' : Opens X} (h : W' ≤ W)
    (s : (inverseOpen (orbitQuotientMap Γ X) F).obj W),
    (inverseOpen (orbitQuotientMap Γ X) F).res _ _
        (show Opens.comap (smulMap Γ X γ) W' ≤ Opens.comap (smulMap Γ X γ) W from
          fun _ hx => h hx) (act γ W s) =
      act γ W' ((inverseOpen (orbitQuotientMap Γ X) F).res W W' h s)
  act_pulled : ∀ (γ : Γ) (W : Opens X) (V : Opens (OrbitSpace Γ X))
    (h : orbitQuotientMap Γ X '' W.1 ⊆ V.1) (σ : F.obj V),
    act γ W (inverseOpenSection (orbitQuotientMap Γ X) F W V h σ) =
      inverseOpenSection (orbitQuotientMap Γ X) F (Opens.comap (smulMap Γ X γ) W) V
        (pullback_image_subset γ W V h) σ

/-- The canonical equivariant structure exists. -/
def PullbackEquivarianceExists (R : Type) [CommRing R] (Γ X : Type) [Group Γ] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] : Prop :=
  ∀ F : OpenModule R (OrbitSpace Γ X), OpenSheafCondition F → Nonempty (PullbackEquivariance Γ X F)

variable {F : OpenModule R (OrbitSpace Γ X)}

/-- The action of `γ` on `C^p(V; π^*F)`, landing in the cochains of the cover `γ⁻¹V`. -/
def actCochain (E : PullbackEquivariance Γ X F) (γ : Γ) (V : OpenCechCover X) (p : ℕ) :
    CechCochains (inverseOpen (orbitQuotientMap Γ X) F) V p →ₗ[R]
      CechCochains (inverseOpen (orbitQuotientMap Γ X) F) (V.comap (smulMap Γ X γ)) p where
  toFun c t := ((inverseOpen (orbitQuotientMap Γ X) F).res
    (Opens.comap (smulMap Γ X γ) (cechPatch V t)) (cechPatch (V.comap (smulMap Γ X γ)) t)
    (fun _ hx i => hx i)).hom ((E.act γ (cechPatch V t)).hom (c t))
  map_add' c c' := by
    funext t
    simp only [Pi.add_apply, map_add]
  map_smul' r c := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

open Classical in
/-- The ambient map of the action of `γ` on `Ȟ^p(X; π^*F)`. -/
def actAmbient (E : PullbackEquivariance Γ X F) (γ : Γ) (p : ℕ) :
    CechAmbient (inverseOpen (orbitQuotientMap Γ X) F) p →ₗ[R]
      CechAmbient (inverseOpen (orbitQuotientMap Γ X) F) p :=
  DirectSum.toModule R (OpenCechCover X)
    (CechAmbient (inverseOpen (orbitQuotientMap Γ X) F) p) fun V =>
    DirectSum.lof R (OpenCechCover X)
      (fun V => CechCochains (inverseOpen (orbitQuotientMap Γ X) F) V p)
      (V.comap (smulMap Γ X γ)) ∘ₗ actCochain E γ V p

/-- The unit `F → π_*π^*F` on Čech cochains, composed with the pullback of covers
(the composite of the first and third maps of A.4.9 on cochains). -/
def unitCochain (F : OpenModule R (OrbitSpace Γ X)) (V : OpenCechCover (OrbitSpace Γ X))
    (p : ℕ) :
    CechCochains F V p →ₗ[R]
      CechCochains (inverseOpen (orbitQuotientMap Γ X) F) (V.comap (orbitQuotientMap Γ X)) p where
  toFun c t := (inverseOpenSection (orbitQuotientMap Γ X) F
      (cechPatch (V.comap (orbitQuotientMap Γ X)) t) (cechPatch V t)
      (by
        rintro _ ⟨x, hx, rfl⟩ i
        exact hx i)).hom (c t)
  map_add' c c' := by
    funext t
    exact map_add (inverseOpenSection _ F _ _ _).hom (c t) (c' t)
  map_smul' r c := by
    funext t
    exact map_smul (inverseOpenSection _ F _ _ _).hom r (c t)

open Classical in
/-- The ambient map of `π^* : Ȟ^p(X/Γ; F) → Ȟ^p(X; π^*F)`. -/
def unitPullbackAmbient (F : OpenModule R (OrbitSpace Γ X)) (p : ℕ) :
    CechAmbient F p →ₗ[R] CechAmbient (inverseOpen (orbitQuotientMap Γ X) F) p :=
  DirectSum.toModule R (OpenCechCover (OrbitSpace Γ X))
    (CechAmbient (inverseOpen (orbitQuotientMap Γ X) F) p) fun V =>
    DirectSum.lof R (OpenCechCover X)
      (fun V => CechCochains (inverseOpen (orbitQuotientMap Γ X) F) V p)
      (V.comap (orbitQuotientMap Γ X)) ∘ₗ unitCochain F V p

/-- Lemma A.4.9, for a finite group `Γ` and coefficients in which `#Γ` is invertible: the
composite of the three maps
`Ȟ^•(X/Γ; F) → Ȟ^•(X/Γ; (π_*π^*F)^Γ) → Ȟ^•(X/Γ; π_*π^*F)^Γ → Ȟ^•(X; π^*F)^Γ`
(the first induced by the unit `F → π_*π^*F`, the last by A.4.6) is well defined, each `γ`
acts on `Ȟ^•(X; π^*F)`, and the composite is injective with image exactly the invariants. -/
def QuotientInvariantsStatement [Finite Γ] [Invertible (Nat.card Γ : R)]
    (F : OpenModule R (OrbitSpace Γ X)) (E : PullbackEquivariance Γ X F) : Prop :=
  OpenSheafCondition F → ∀ p : ℕ,
    (∀ γ : Γ, InducesMap (cechZ Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
      (cechRel Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
      (cechZ Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
      (cechRel Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p) (actAmbient E γ p)) ∧
    ∃ h : InducesMap (cechZ Set.univ F p) (cechRel Set.univ F p)
        (cechZ Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
        (cechRel Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
        (unitPullbackAmbient F p),
      Function.Injective (subQuotMap (unitPullbackAmbient F p) h.1 h.2) ∧
      Set.range (subQuotMap (unitPullbackAmbient F p) h.1 h.2) =
        {x | ∀ (γ : Γ) (hγ : InducesMap
            (cechZ Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
            (cechRel Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
            (cechZ Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p)
            (cechRel Set.univ (inverseOpen (orbitQuotientMap Γ X) F) p) (actAmbient E γ p)),
          subQuotMap (actAmbient E γ p) hγ.1 hγ.2 x = x}

end Quotient


end ImplicitAtlas.Full.HA
end
