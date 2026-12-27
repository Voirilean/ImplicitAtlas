import ImplicitAtlas.Specs.Full.FA.ResolutionAtlasData
import ImplicitAtlas.Specs.Full.FA.FreeResolutionModule
import ImplicitAtlas.Specs.Full.FA.AugmentedFlow
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (iii)–(iv) (pp. 62–63) and Convention 7.0.1 (ground commutative ring `R`):
the finite subatlas `B ⊆ f*A`, its §7.3 augmented complexes `C_•vir(f*X rel ∂;B)⁺` and
`C_•vir(∂f*X;B)⁺`, the fundamental cycles `[E_α]`, and the system of chains `λ`.

Compared to the earlier `ℤ`-only, unpinned version:
1. The ground ring is generalized from `ℤ` to an arbitrary commutative ring `R` (`[CommRing R]`),
   matching Pardon Convention 7.0.1 and Lemma 7.8.3 (universal coefficients).
2. The finite subatlas `B ⊆ f*A` is realized as a `CornerAtlas` (`subAtlasB`) with finite index
   sets (`subAtlasB_index`, `subAtlasB_isRestriction`), carrying `AugmentedFlow.AugmentationData`
   over `R` together with coherence proofs (`augCoh`, `augObsCoh`, `augPushCoh`).
3. `relFModule`, `bdFModule`, and `bdArrow` are pinned via canonical isomorphisms (`relIso`,
   their product and face maps being those of (7.3.6)–(7.3.7) (`faceData`, `prodData`,
   `virtualPinned`),
   `bdIso`, `bdArrow_eq`) to the §7.3 constructions `AugmentedFlow.augRel`, `AugmentedFlow.augBd`,
   and `AugmentedFlow.augArrow`, shifted by `-t.vdim`: the chain `λ_{σ,p,q}`, of cochain degree
   `FreeResolution.cochainDegree t = -t.vdim`, is then a chain of degree `0` of `augRel`, as in
   Definition 7.5.3 (iv).
4. `coneIso` is pinned (`coneIso_pinned`) to the local description (4.3.1) of the orientation
   identification of the top closed stratum atlas.
5. The data of `B` are those of `f*A`: stratum levels, orientation data and identifications
   (`subAtlasB_chartLevel`, `subAtlasB_orientData`, `augData_ident_*`), and the fixed cycles of
   `augData` are the `[E_α]` of `cycle` (`augData_baseLabel`, `augData_seed`).  The stratum
   compatibility of the orientation data (`normalCompat`) is not compared: it enters none of the
   structures built from `B` and the compatibility laws of `CornerIdentification` do not involve
   it, so that it can be taken to be the restriction of the one of `f*A`.
6. The action of `H` is pinned (`relAct_pinned`) to the one induced by the action on the atlases;
   it determines `relAct` (`relAct_pinned_unique`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory
open scoped Classical TensorProduct

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

namespace Resolution

/-- One covering group, obstruction space and representation, as a system of labels over a point. -/
def unitLabels (l : IndexLabel) : GA.Labels.{0, 0} Unit where
  Γ _ := l.Γ
  group _ := l.group
  finiteGroup _ := l.finiteGroup
  E _ := l.E
  normed _ := l.normed
  normedSpace _ := l.normedSpace
  finiteDimensional _ := l.finiteDimensional
  ρ _ := l.ρ

/-- The action of `H` on `B̄ = ∐ B̄(σ,p,q)` for an `H`-invariant subatlas `B`. -/
def actB {Y : SemiBase} {Q : Generators Y} {D : EquivariantFlowCategoryDiagram Y Q H}
    (Atl : EquivariantCornerAtlas D) (B : ∀ t : FlowTriple Q, Set (Atl.index t))
    (hB : ∀ (g : H) (t : FlowTriple Q), Atl.barAct g t '' B t = B (D.gen.triple g t))
    (g : H) (α : Σ t : FlowTriple Q, ↥(B t)) : Σ t : FlowTriple Q, ↥(B t) :=
  ⟨D.gen.triple g α.1, Atl.barAct g α.1 α.2.1, by
    rw [← hB g α.1]
    exact Set.mem_image_of_mem _ α.2.2⟩

/-- Finiteness of `subAtlasB.index t` deduced from `B_finite` and `subAtlasB_index`. -/
def subAtlasBFinite {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {I : FlowTriple Q → Type}
    {B : ∀ t : FlowTriple Q, Set (I t)} (hfin : ∀ t, (B t).Finite)
    {J : FlowTriple Q → Type} (e : ∀ t, J t ≃ ↥(B t)) : ∀ t, Finite (J t) :=
  fun t =>
    letI : Finite ↥(B t) := (hfin t).to_subtype
    Finite.of_equiv _ (e t).symm

/-- The inclusion of the corner index sets of a subatlas `B ⊆ A`. -/
abbrev incIdx {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {sub full : CornerAtlas D} {B : ∀ t : FlowTriple Q, Set (full.index t)}
    (e : ∀ t, sub.index t ≃ ↥(B t)) (t : FlowTriple Q) (u : D.X.Strata t)
    (a : cornerIndex D sub.index t u) : cornerIndex D full.index t u :=
  ⟨a.1, (e a.1.1.triple a.2).val⟩

section AugHelpers

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} {R : Type} [CommRing R]

abbrev AugData (hfin : ∀ t, Finite (subB.index t)) :=
  @AugmentedFlow.AugmentationData Y Q D subB hfin R _

abbrev AugCoh {hfin : ∀ t, Finite (subB.index t)} (data : AugData (subB := subB) (R := R) hfin)
    (t : FlowTriple Q) :=
  @AugmentedFlow.Coherent Y Q D subB hfin R _ data t

abbrev AugObsCoh {hfin : ∀ t, Finite (subB.index t)} (data : AugData (subB := subB) (R := R) hfin)
    (t : FlowTriple Q) :=
  @AugmentedFlow.ObsCoherent Y Q D subB hfin R _ data t

abbrev AugPushCoh {hfin : ∀ t, Finite (subB.index t)} (data : AugData (subB := subB) (R := R) hfin)
    (t : FlowTriple Q) :=
  @AugmentedFlow.PushCoherent Y Q D subB hfin R _ data t

abbrev augRelB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (coh : AugCoh data t) : SuperComplex R :=
  @AugmentedFlow.augRel Y Q D subB hfin R _ data t coh

abbrev augBdB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (coh : AugCoh data t) : SuperComplex R :=
  @AugmentedFlow.augBd Y Q D subB hfin R _ data t coh

abbrev augArrowB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (coh : AugCoh data t) : augBdB coh ⟶ augRelB coh :=
  @AugmentedFlow.augArrow Y Q D subB hfin R _ data t coh

abbrev augObsB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (oc : AugObsCoh data t) : SuperComplex R :=
  @AugmentedFlow.augObs Y Q D subB hfin R _ data t oc

abbrev obsDiagB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (oc : AugObsCoh data t) :=
  @AugmentedFlow.obsDiag Y Q D subB hfin R _ data t oc

abbrev sStarB {hfin : ∀ t, Finite (subB.index t)} {data : AugData (subB := subB) (R := R) hfin}
    {t : FlowTriple Q} (pc : AugPushCoh data t) (coh : AugCoh data t) (oc : AugObsCoh data t) :
    AugmentedFlow.shiftCx (-t.vdim) (augRelB coh) ⟶ augObsB oc :=
  @AugmentedFlow.sStar Y Q D subB hfin R _ data t pc coh oc

end AugHelpers

/-- The right-hand side `μ` of (7.5.1) over an arbitrary additive commutative group `M`. -/
def systemBoundaryR {M : Type} [AddCommGroup M] {I : ℕ → Type} (n : ℕ) (g : ℤ)
    (products : ∀ k, I k →₀ M) (faces : ℕ → M) : M :=
  (∑ k ∈ Finset.range (n + 1), flowSign k g • ((products k).sum fun _ x => x)) -
    (∑ k ∈ Finset.Ico 1 n, flowSign k g • faces k)

/-- The generators which may stand at vertex `k` of `t.σ`. -/
abbrev MiddleIndexR {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} (t : FlowTriple Q) (k : ℕ) : Type :=
  Σ' h : k < t.n + 1, Q.gen (Y.vertexAt t.σ ⟨k, h⟩)

/-- `q` is a middle generator of `t = (σ, p, r)` at vertex `k`. -/
def IsMiddleGeneratorR {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    (t : FlowTriple Q) (k : ℕ) (q : MiddleIndexR t k) : Prop :=
  (0 < k ∨ Q.action _ t.p < Q.action _ q.2) ∧ (k < t.n ∨ Q.action _ q.2 < Q.action _ t.q)

/-- A system of chains `λ_t ∈ W(t)^{deg t}` (Definition 7.5.1, eq. (7.5.1)) for an `F`-module
`W : FModule (SuperComplex R) Q` over an arbitrary commutative ring `R`. -/
structure ChainSystemData {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}
    {R : Type} [CommRing R] (W : FModule (SuperComplex R) Q) (deg : FlowTriple Q → ℤ) where
  /-- The chains `λ_{σ,p,q}`. -/
  chain : ∀ t : FlowTriple Q, (W.obj t).X (deg t)
  /-- The product terms of `μ`, by vertex and middle generator. -/
  products : ∀ (t : FlowTriple Q) (k : ℕ), MiddleIndexR t k →₀ (W.obj t).X (deg t + 1)
  /-- Only middle generators carry product terms. -/
  products_mem : ∀ (t : FlowTriple Q) (k : ℕ), ∀ q ∈ (products t k).support,
    IsMiddleGeneratorR t k q
  /-- The inner face terms of `μ`, by omitted vertex. -/
  faces : ∀ (t : FlowTriple Q), ℕ → (W.obj t).X (deg t + 1)
  /-- Only inner vertices `0 < k < n` carry face terms. -/
  faces_mem : ∀ (t : FlowTriple Q) (k : ℕ), ¬ (0 < k ∧ k < t.n) → faces t k = 0
  /-- (7.5.1): `dλ = μ`. -/
  boundary : ∀ t : FlowTriple Q, ((W.obj t).d (deg t) (deg t + 1)).hom (chain t) =
    systemBoundaryR t.n (Q.grade _ t.p) (products t) (faces t)
  /-- Product terms are the images of `λ_left · λ_right` under `W.prod` (7.1.1). -/
  products_eq : ∀ (hd : FreeResolution.Homogeneous Q deg)
    (t : FlowTriple Q) (k : Fin (t.n + 1)) (q : Q.gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ Q.action _ t.p < Q.action _ q)
    (hr : k.val < t.n ∨ Q.action _ q < Q.action _ t.q),
    products t k.val ⟨k.isLt, q⟩ =
      ((W.prod t k q hl hr).f (deg t + 1)).hom
        (FreeResolution.tensorElem (W.obj (t.left k q hl)) (W.obj (t.right k q hr))
          (deg (t.left k q hl)) (deg (t.right k q hr)) (deg t + 1) (hd.prod t k q hl hr)
          (chain (t.left k q hl)) (chain (t.right k q hr)))
  /-- Face terms are the images of `λ_{omit}` under `W.face` (7.1.2). -/
  faces_eq : ∀ (hd : FreeResolution.Homogeneous Q deg)
    (t : FlowTriple Q) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    faces t k.val =
      ((W.face t k h0 hn).f (deg t + 1)).hom
        (((W.obj (t.omit k h0 hn)).XIsoOfEq (hd.face t k h0 hn)).hom.hom
          (chain (t.omit k h0 hn)))

end Resolution

/-- Definition 7.5.3 (i)–(iv) over a commutative ring `R`: an `n`-simplex `f` of the resolution
with `(f*X, f*A, f*ω, B)`, the finite subatlas `B` equipped with its §7.3 augmentation data over
`R`, the fundamental cycles `[E_α]`, and the system of chains `λ` pinned to the §7.3 augmented
complexes `augRel`, `augBd`, `augArrow`. -/
structure ResolutionChainData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (n : ℕ) (R : Type := ℤ) [CommRing R]
    extends ResolutionAtlasData E A ω n where
  /-- The finite subatlas `B ⊆ f*A` realized as a `CornerAtlas` on `f*X`. -/
  subAtlasB : CornerAtlas (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  /-- Identification of the seed index sets of `subAtlasB` with `B(t)`. -/
  subAtlasB_index : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    subAtlasB.index t ≃ ↥(B t)
  /-- Chart homeomorphisms identifying `subAtlasB` with the subatlas `B` of `(ResolutionPullback.atlas A toSemiMap.toHom)`. -/
  subAtlasB_chartHomeo : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index t s)),
    (subAtlasB.atlas t s).atlas.charts.space I ≃ₜ
      ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.charts.space
        (I.image (fun a =>
          (⟨a.1, (subAtlasB_index a.1.1.triple a.2).val⟩ :
            cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram (ResolutionPullback.atlas A toSemiMap.toHom).index t s)))
  /-- Each stratum atlas of `subAtlasB` is a restriction of `(ResolutionPullback.atlas A toSemiMap.toHom)` along `subAtlasB_index`. -/
  subAtlasB_isRestriction : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t),
    IsRestriction (subAtlasB.atlas t s).atlas.toPre ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.toPre
      (fun a =>
        (⟨a.1, (subAtlasB_index a.1.1.triple a.2).val⟩ :
          cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram (ResolutionPullback.atlas A toSemiMap.toHom).index t s))
      (fun x y => x = y) (subAtlasB_chartHomeo t s)
  /-- The identification of charts preserves the stratum levels. -/
  subAtlasB_chartLevel : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index t s))
    (y : (subAtlasB.atlas t s).atlas.charts.space I),
    ((subAtlasB.atlas t s).chartLevel I y).1 =
      (((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).chartLevel _ (subAtlasB_chartHomeo t s I y)).1
  /-- `subAtlasB` carries the orientation data of `(ResolutionPullback.atlas A toSemiMap.toHom)`. -/
  subAtlasB_orientData : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t),
    HEq (subAtlasB.atlas t s).orientData ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).orientData
  /-- §7.3 augmentation data for the finite subatlas `subAtlasB` over `R`. -/
  augData :
    Resolution.AugData (subB := subAtlasB) (R := R) (Resolution.subAtlasBFinite B_finite subAtlasB_index)
  /-- §7.3 coherence of `relDiag` / `bdDiag` for `augData`. -/
  augCoh :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), Resolution.AugCoh augData t
  /-- §7.3 coherence of `obsDiag` for `augData`. -/
  augObsCoh :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), Resolution.AugObsCoh augData t
  /-- §7.3 naturality of `s_*` for `augData`. -/
  augPushCoh :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), Resolution.AugPushCoh augData t
  /-- The identifications (i) of `augData` are those of `f*A`. -/
  augData_ident_restr :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s s' : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t) (h : s ≤ s')
    (I : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index t s'))
    (y : (subAtlasB.atlas t s').atlas.charts.space I)
    (hy : (subAtlasB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
    (hy' : ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s').chartLevel _ (subAtlasB_chartHomeo t s' I y) ≤ ⟨s, h⟩),
    HEq (subAtlasB_chartHomeo t s _ (augData.ident.restr t s s' h I ⟨y, hy⟩))
      ((ResolutionPullback.atlas A toSemiMap.toHom).identification.restr t s s' h _ ⟨subAtlasB_chartHomeo t s' I y, hy'⟩)
  /-- The identifications (ii) of `augData` are those of `f*A`. -/
  augData_ident_face :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ {T U : FlowTriple (Generators.pullback toSemiMap.toHom P)}
    (d : FaceDatum T U) (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata U)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index U s))
    (y : (subAtlasB.atlas U s).atlas.charts.space I),
    HEq (subAtlasB_chartHomeo T (faceStratum (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X d s) _
        (augData.ident.face d s I y))
      ((ResolutionPullback.atlas A toSemiMap.toHom).identification.face d s _ (subAtlasB_chartHomeo U s I y))
  /-- The identifications (iii) of `augData` are those of `f*A`. -/
  augData_ident_prod :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ {T U V : FlowTriple (Generators.pullback toSemiMap.toHom P)}
    (d : ProdDatum T U V) (sU : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata U)
    (sV : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata V)
    (I : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index U sU))
    (J : Finset (cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlasB.index V sV))
    (y : (subAtlasB.atlas U sU).atlas.charts.space I ×
      (subAtlasB.atlas V sV).atlas.charts.space J),
    HEq (subAtlasB_chartHomeo T
        (prodStratum (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X d sU sV) _
        (augData.ident.prod d sU sV I J y))
      ((ResolutionPullback.atlas A toSemiMap.toHom).identification.prod d sU sV _ _
        (subAtlasB_chartHomeo U sU I y.1, subAtlasB_chartHomeo V sV J y.2))
  /-- The covering group, obstruction space and representation `(Γ_α, E_α, ρ_α)` of `α ∈ B̄`. -/
  obsLabel : (Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)) → IndexLabel
  /-- At every corner at which `α` occurs, the atlas `f*A` carries the label of `α`. -/
  obsLabel_spec : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Strata t)
    (c : cornerIndex (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram (ResolutionPullback.atlas A toSemiMap.toHom).index t s)
    (hc : c.2 ∈ B c.1.1.triple),
    labelAt ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.lab c = obsLabel ⟨c.1.1.triple, c.2, hc⟩
  /-- The obstruction data is `H`-invariant. -/
  obsLabel_act : ∀ (g : H)
    (α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)),
    obsLabel (Resolution.actB (ResolutionPullback.atlas A toSemiMap.toHom) B B_invariant g α) = obsLabel α
  /-- (iii) one fundamental cycle `[E_α] ∈ C_•(E;α)` over `R` for every `α ∈ B̄`. -/
  cycle : ∀ α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t),
    AugmentedFlow.VectorCycle R (Resolution.unitLabels (obsLabel α)) Finset.univ
  /-- (iii) the collection of cycles is `H`-invariant. -/
  cycle_invariant : ∀ (g : H)
    (α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)),
    HEq (cycle (Resolution.actB (ResolutionPullback.atlas A toSemiMap.toHom) B B_invariant g α)).val (cycle α).val
  /-- The labels of the base indices of `augData` are those of `B`. -/
  augData_baseLabel :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (a : subAtlasB.index t),
    augData.baseLabel t a = obsLabel ⟨t, subAtlasB_index t a⟩
  /-- The fixed cycles of `augData` are the `[E_α]`; all other cycles used in §7.3 are exterior
  products of these. -/
  augData_seed :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (a : subAtlasB.index t),
    HEq (augData.seed t a).val (cycle ⟨t, subAtlasB_index t a⟩).val
  /-- (iv) `C_•vir(f*X rel ∂;B)⁺`, as an F-module of complexes of `R`-modules. -/
  relFModule : FModule (SuperComplex R) (Generators.pullback toSemiMap.toHom P)
  /-- Pinning `relFModule.obj t` to §7.3 `AugmentedFlow.augRel` (shifted to match `cochainDegree`). -/
  relIso :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
      relFModule.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (Resolution.augRelB (augCoh t))
  /-- (iv) the chains are supported inside `supp f*X`. -/
  relSupp : ∀ t, relFModule.Supp t → (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Supp t
  /-- (iv) the system of chains `λ` on `C_•vir(f*X rel ∂;B)⁺` (Definition 7.5.1). -/
  chainSystem : Resolution.ChainSystemData relFModule FreeResolution.cochainDegree
  /-- The action of `H` on `C_•vir(f*X rel ∂;B)⁺`. -/
  relAct : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    relFModule.obj t ⟶ relFModule.obj ((ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)
  /-- The identity of `H` acts trivially. -/
  relAct_one : ∀ t, HEq (relAct 1 t) (𝟙 (relFModule.obj t))
  /-- The action is compatible with multiplication in `H`. -/
  relAct_mul : ∀ (g h : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (relAct (g * h) t) (relAct h t ≫ relAct g ((ResolutionPullback.diagram E toSemiMap.toHom).gen.triple h t))
  /-- The action is the one induced by the action of `H` on the atlases of `B`: `lift` on the
  index sets, the identity on covering groups and obstruction spaces, `chartAct` on the charts.
  (The naturality required by `IsPinnedAct` uses the `H`-invariance of the fixed cycles, which
  follows from `cycle_invariant` by `augData_seed_act`.) -/
  relAct_pinned : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ResolutionPinning.IsPinnedAct (ResolutionPullback.atlas A toSemiMap.toHom) (Resolution.incIdx subAtlasB_index)
      subAtlasB_chartHomeo augData augCoh g t (relIso t)
      (relIso ((ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)) (relAct g t)
  /-- (iv) the system of chains `λ` is `H`-invariant. -/
  chain_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (((relAct g t).f (FreeResolution.cochainDegree t)).hom (chainSystem.chain t))
      (chainSystem.chain ((ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t))
  /-- `C_•vir(∂f*X;B)⁺`. -/
  bdFModule : FModule (SuperComplex R) (Generators.pullback toSemiMap.toHom P)
  /-- Pinning `bdFModule.obj t` to §7.3 `AugmentedFlow.augBd` (shifted to match `cochainDegree`). -/
  bdIso :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
      bdFModule.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (Resolution.augBdB (augCoh t))
  /-- The natural map `C_•vir(∂f*X;B)⁺ → C_•vir(f*X rel ∂;B)⁺`. -/
  bdArrow : bdFModule ⟶ relFModule
  /-- Pinning `bdArrow.app t` to §7.3 `AugmentedFlow.augArrow`. -/
  bdArrow_eq :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
      (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
        AugmentedFlow.shiftMap (Resolution.augArrowB (augCoh t)) (-t.vdim)
  /-- The coherence of the face maps (7.3.7) of the augmented complexes, and of `s_*`. -/
  faceData :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ {T X : FlowTriple (Generators.pullback toSemiMap.toHom P)} (d : FaceDatum T X),
      ResolutionPinning.FaceData augData augCoh augObsCoh augPushCoh d
  /-- The product input (7.3.6) of the augmented complexes, its coherence, and that of `s_*`. -/
  prodData :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ {T A B : FlowTriple (Generators.pullback toSemiMap.toHom P)} (d : ProdDatum T A B),
      ResolutionPinning.ProdData augData augCoh augObsCoh augPushCoh d
  /-- The product and face maps of `relFModule` and `bdFModule` are those of §7.3. -/
  virtualPinned :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ResolutionPinning.VirtualPinned augData augCoh augObsCoh augPushCoh relFModule relIso
      bdFModule bdIso faceData prodData
  /-- The boundary chains `μ`. -/
  mu : ∀ t, (bdFModule.obj t).X (FreeResolution.cochainDegree t + 1)
  /-- `μ` is a cycle. -/
  mu_closed : ∀ t, ((bdFModule.obj t).d (FreeResolution.cochainDegree t + 1)
    (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0
  /-- `dλ = μ` (via `bdArrow`). -/
  d_chain : ∀ t, ((relFModule.obj t).d (FreeResolution.cochainDegree t)
      (FreeResolution.cochainDegree t + 1)).hom (chainSystem.chain t) =
    ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)
  /-- The identification of the homology of the mapping cone of `bdArrow`, in the degree of `λ`,
  with `Ȟ⁰(f*X; o ⊗ R)` (global sections of the orientation sheaf with coefficients in `R`). -/
  coneIso : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (h : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Supp t),
    (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
      ModuleCat.of R ↥(GA.coeffSections ((ResolutionPullback.orientation ω toSemiMap.toHom).O t
          (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)) R)
  /-- (iv) `(μ,λ)` is a cycle of the mapping cone whose class is the fundamental section.  With the
  sign convention of `CochainComplex.mappingCone` the cycle is `(-μ, λ)`, and its class is
  `(-1)^{vdim t} · (1 ⊗ f*ω_t)`.  The sign is forced: by (7.2.4), (7.2.5) and `systemBoundaryR`,
  lower chains with classes `c_s ω_s` give `μ_t = c_L c_R dω_t` on product faces and
  `μ_t = c_omit dω_t` on omitted faces, while the cone reads the boundary value from `-μ_t`, so
  `c_t = -c_L c_R = -c_omit`.  Since `vdim t = vdim L + vdim R + 1 = vdim omit + 1`, the choice
  `c_t = (-1)^{vdim t}` satisfies this and `c_t = 1` does not.  The sections `(-1)^{vdim t} ω_t`
  are the fundamental classes of the paper for the outward-normal-first boundary orientation. -/
  pair_class : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (h : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Supp t),
    ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
      ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
          (FreeResolution.cochainDegree t)).hom z =
        ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
            (FreeResolution.cochainDegree t) (by omega)).hom (-(mu t)) +
          ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
            (FreeResolution.cochainDegree t)).hom (chainSystem.chain t) ∧
      (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
          (FreeResolution.cochainDegree t)).hom z) =
        ((t.vdim.negOnePow : ℤˣ) : ℤ) •
        GA.oneSection ((ResolutionPullback.orientation ω toSemiMap.toHom).O t
            (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)) R
          ((ResolutionPullback.orientation ω toSemiMap.toHom).ω t h)
          ((ResolutionPullback.orientation ω toSemiMap.toHom).ω_section t h)

  /-- `coneIso` is the orientation identification (4.3.1) of the top closed stratum atlas of
  `B`, with the orientation data of `f*A` (`ResolutionPinning.ConePinned`). -/
  coneIso_pinned : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (h : (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X.Supp t),
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ResolutionPinning.ConePinned augData
      (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)
      ((ResolutionPullback.atlas A toSemiMap.toHom).atlas t (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)).atlas
      ((ResolutionPullback.orientation ω toSemiMap.toHom).O t (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h))
      ((ResolutionPullback.orientation ω toSemiMap.toHom).isOrientation t
        (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h))
      (fun a => ⟨a.1, (subAtlasB_index a.1.1.triple a.2).val⟩)
      (fun I => ⟨fun y => subAtlasB_chartHomeo t
          (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h) I y.val,
        (subAtlasB_chartHomeo t
          (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h) I).continuous.comp
          continuous_subtype_val⟩)
      (bdArrow.app t) (FreeResolution.cochainDegree t)
      (ResolutionPinning.augBdEmbed (augCoh t)
        (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)
        ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
        (FreeResolution.cochainDegree t) rfl)
      (ResolutionPinning.augRelEmbed (augCoh t)
        (FModule.Strata.top (ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.X t h)
        ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
        (FreeResolution.cochainDegree t) rfl)
      (coneIso t h).hom.hom

namespace ResolutionChainData

variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
  (ρ : ResolutionChainData E A ω n R)

/-- The fixed cycles of the augmentation data are `H`-invariant. -/
theorem augData_seed_act (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (a : ρ.subAtlasB.index t) :
    letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
      Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
    ∃ a' : ρ.subAtlasB.index (ρ.pullbackDiagram.gen.triple g t),
      (ρ.subAtlasB_index _ a').val = ρ.pullbackAtlas.barAct g t (ρ.subAtlasB_index t a).val ∧
      ρ.augData.baseLabel _ a' = ρ.augData.baseLabel t a ∧
      HEq (ρ.augData.seed _ a').val (ρ.augData.seed t a).val := by
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have hmem : ρ.pullbackAtlas.barAct g t (ρ.subAtlasB_index t a).val ∈
      ρ.B (ρ.pullbackDiagram.gen.triple g t) := by
    rw [← ρ.B_invariant g t]
    exact Set.mem_image_of_mem _ (ρ.subAtlasB_index t a).2
  have key : (⟨ρ.pullbackDiagram.gen.triple g t,
        ρ.subAtlasB_index _ ((ρ.subAtlasB_index _).symm ⟨_, hmem⟩)⟩ :
        Σ t, ↥(ρ.B t)) =
      Resolution.actB ρ.pullbackAtlas ρ.B ρ.B_invariant g ⟨t, ρ.subAtlasB_index t a⟩ := by
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨(ρ.subAtlasB_index _).symm ⟨_, hmem⟩, by rw [Equiv.apply_symm_apply], ?_, ?_⟩
  · rw [ρ.augData_baseLabel, ρ.augData_baseLabel, key, ρ.obsLabel_act]
  · refine (ρ.augData_seed _ _).trans (HEq.trans ?_ (ρ.augData_seed t a).symm)
    rw [key]
    exact ρ.cycle_invariant g ⟨t, ρ.subAtlasB_index t a⟩

/-- `relAct_pinned` determines `relAct`. -/
theorem relAct_pinned_unique (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (f : ρ.relFModule.obj t ⟶ ρ.relFModule.obj (ρ.pullbackDiagram.gen.triple g t))
    (hf : letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      ResolutionPinning.IsPinnedAct ρ.pullbackAtlas (Resolution.incIdx ρ.subAtlasB_index)
        ρ.subAtlasB_chartHomeo ρ.augData ρ.augCoh g t (ρ.relIso t)
        (ρ.relIso (ρ.pullbackDiagram.gen.triple g t)) f) :
    f = ρ.relAct g t := by
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  exact ResolutionPinning.IsPinnedAct.unique
    (fun t u => (ρ.subAtlasB_isRestriction t u).1) hf (ρ.relAct_pinned g t)

end ResolutionChainData

end ImplicitAtlas.Full.FA
end
