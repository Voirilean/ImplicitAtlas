import Mathlib
import ImplicitAtlas.Specs.Full.SA.SectionAtlas
import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

/-!
# SA06 · Pardon, §5.3: manifold with obstruction bundle (arXiv:1309.2370v6, pp. 43–45)

Definition 5.3.1 and (5.3.2) are card SA06A (`SectionAtlas`), Definition 5.3.2 and Remark 5.3.3 are
card SA06B (`ThomEuler`).  This file states Proposition 5.3.4: the canonical identification
`o_X ≅ o_B ⊗ o_E^∨` and `[X]^vir = e_c(E, s) ∩ [B]` over every open neighbourhood of `X = s⁻¹(0)`,
together with (5.3.3).  All claims are `Prop` definitions; none is assumed.

Conventions (the paper does not fix them).

* `o_B` is the orientation system of the tangent bundle, `o_B ⊗ o_E^∨` is `Hom(o_E, o_B)`.
* At `y = (x, 0) ∈ X_I^reg` the frame `e_I(x, y)` and the identification
  `θ_x : o_X,x ≅ Hom(o_{E_x}, o_{B,x})` satisfy `ε × e_I(t)(w) = θ(t)(ε) × w` under a local product
  structure `B × E_I ≅ E_x × X_I`.  The equation factor `E_x` is on the *left*: the GA cards put
  the factor `E_{J∖I}` added by a larger chart on the right, and this placement makes the frames
  compatible under `I ⊆ J` without a sign.
* `[B]` takes the value `1` on every point class, and `e_c ∩ [B]` is `α ↦ [B](α ∪ e_c)`.
* The sign relating `[X]^vir` (whose normalisation comes from the Čech–chain comparison of the VA
  cards) to `α ↦ [B](α ∪ e_c)` depends only on `(dim B, rank E)`.  The paper absorbs it into the
  word "canonical"; here its existence is part of the claim (`VirtualEulerSignStatement`).
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ## The cup product on Čech classes -/

section Cup
variable {R} {Z : Type} [TopologicalSpace Z]

/-- The first `p + 1` vertices of an `(m)`-simplex, `m = p + q`. -/
def frontFace {p q m : ℕ} (h : p + q = m) : Fin (p + 1) → Fin (m + 1) :=
  fun i => ⟨i.val, by omega⟩

/-- The last `q + 1` vertices of an `(m)`-simplex, `m = p + q`. -/
def backFace {p q m : ℕ} (h : p + q = m) : Fin (q + 1) → Fin (m + 1) :=
  fun j => ⟨p + j.val, by omega⟩

/-- `c` is a cup product of `a` and `b` (the second supported away from `A`) for a pairing of
coefficients: on a common pair cover with ordered index set there are representatives with
`c(t₀…t_{p+q}) = a(t₀…t_p) · b(t_p…t_{p+q})` on increasing tuples. -/
def IsCupProduct {F G H : HA.OpenModule R Z}
    (pair : ∀ U : Opens Z, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U) {A : Opens Z} {p q m : ℕ}
    (hm : p + q = m) (a : RelCechH F ⊥ p) (b : RelCechH G A q) (c : RelCechH H A m) : Prop :=
  ∃ (V : PairCover Z A) (_ : LinearOrder V.cover.ι)
    (a₀ : HA.CechCochains F V.cover p) (ha : a₀ ∈ relCocycles F V.forget p)
    (b₀ : HA.CechCochains G V.cover q) (hb : b₀ ∈ relCocycles G V q)
    (c₀ : HA.CechCochains H V.cover m) (hc : c₀ ∈ relCocycles H V m),
    a = relClass F ⊥ p V.forget a₀ ha ∧ b = relClass G A q V b₀ hb ∧
    c = relClass H A m V c₀ hc ∧
    ∀ t : Fin (m + 1) → V.cover.ι, StrictMono t →
      c₀ t = pair (HA.cechPatch V.cover t)
        ((F.res (HA.cechPatch V.cover (t ∘ frontFace hm)) (HA.cechPatch V.cover t)
          (fun _ hx i => hx (frontFace hm i))).hom (a₀ (t ∘ frontFace hm)))
        ((G.res (HA.cechPatch V.cover (t ∘ backFace hm)) (HA.cechPatch V.cover t)
          (fun _ hx i => hx (backFace hm i))).hom (b₀ (t ∘ backFace hm)))

end Cup

/-! ## Fundamental classes of open submanifolds -/

section Fundamental
variable (n : ℕ) {B : Type} [TopologicalSpace B] [T2Space B]
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- The inclusion of an open set. -/
def openIncl (U : Opens B) : C(U, B) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `κ ∈ Ȟ^n(U, U ∖ u; o_B)` is the point class at `u`: on every small neighbourhood `V` of `u`
in a chart, it is the pullback of the tautological class of `(ℝ^n, ℝ^n ∖ 0)` along the chart
centred at `u`, the coefficients being identified by the derivative of the chart. -/
def IsPointClass (U : Opens B) (u : U)
    (κ : RelCechH (baseOrientation R n (openIncl U))
      (compactCompl ⟨{u}, isCompact_singleton⟩) n) : Prop :=
  ∀ (b : B) (V : Opens U) (_hu : u ∈ V)
    (j : C(V, U)) (_hj : ∀ z : V, j z = z.val)
    (A : Opens V) (_hA : ∀ z : V, z ∈ A ↔ z.val ≠ u)
    (h1 : ∀ z ∈ A, j z ∈ compactCompl ⟨{u}, isCompact_singleton⟩)
    (hbase : ∀ z : V, ((openIncl U).comp j) (ContinuousMap.id V z) ∈
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b).baseSet)
    (χ : C(V, VFC.Rn n)) (_hsource : ∀ z : V, z.val.val ∈ (chartAt (VFC.Rn n) b).source)
    (_hχ : ∀ z : V, χ z = chartAt (VFC.Rn n) b z.val.val - chartAt (VFC.Rn n) b u.val)
    (hpt : ∀ z ∈ A, χ z ∈ punctured n),
    relPull (ContinuousMap.id V) (A := A) (A' := A) (fun _ h => h)
        (trivializationCoeff R n (trivializationAt (VFC.Rn n) (TangentFibre n B) b)
          ((openIncl U).comp j) (ContinuousMap.id V) hbase) n
        (relPull j (A := A) (A' := compactCompl ⟨{u}, isCompact_singleton⟩) h1
          (orientationPull R n (E := TangentFibre n B) (openIncl U) j) n κ) =
      relPull χ (A := A) (A' := punctured n) hpt
        (locallyConstantPull (modelOrientation R n) χ) n (tautologicalClass R n)

/-- `μ` is the fundamental class of `U`, as a functional on `Ȟ^n_c(U; o_B)`: it is `1` on every
point class. -/
def IsBaseFundamentalClass (U : Opens B)
    (μ : CompactH (baseOrientation R n (openIncl U)) n →ₗ[R] R) : Prop :=
  ∀ (u : U) (κ), IsPointClass R n U u κ →
    μ (toCompactH _ n ⟨{u}, isCompact_singleton⟩ κ) = 1

/-- Claim: point classes exist and are unique, and there is exactly one fundamental class. -/
def BaseFundamentalClassStatement [MetrizableSpace B] (U : Opens B) : Prop :=
  (∀ u : U, ∃! κ, IsPointClass R n U u κ) ∧
    ∃! μ : CompactH (baseOrientation R n (openIncl U)) n →ₗ[R] R,
      IsBaseFundamentalClass R n U μ

end Fundamental

/-! ## The canonical comparison `o_X ≅ o_B ⊗ o_E^∨` -/

section Section
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] (s : VFC.Sec n r E)

/-- The section as a section in the sense of the Euler class card. -/
def asBundleSection : BundleSection r E :=
  ⟨fun b => s b, s.contMDiff_toFun.continuous⟩

theorem zeros_eq_zeroSet : VFC.zeros s = (asBundleSection s).zeroSet r := rfl

/-- The inclusion of `X = s⁻¹(0)` into `B`. -/
def zerosIncl : C(↥(VFC.zeros s), B) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of `X` into a neighbourhood `U`. -/
def zerosInto (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) : C(↥(VFC.zeros s), U) :=
  ⟨fun x => ⟨x.val, hU x⟩, continuous_subtype_val.subtype_mk _⟩

variable [CompactSpace ↥(VFC.zeros s)]

/-- Fibre identifications `o_{X,x} ≅ Hom(o_{E_x}, o_{B,x})`. -/
abbrev FibreComparison (O : GA.OrientationSystem ↥(VFC.zeros s) R) :=
  ∀ x : ↥(VFC.zeros s), O.fiber x ≃ₗ[R]
    (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val))

/-- The identifications are continuous: locally constant sections of `o_B ⊗ o_E^∨` on `B`
restrict to sections of `o_X`. -/
def IsStalkComparison (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (θ : FibreComparison R s O) : Prop :=
  ∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
    (x : ↥(VFC.zeros s)) (_ : x.val ∈ V),
    ∃ (W : Opens B) (hWV : W ≤ V) (_ : x.val ∈ W)
      (a : O.openModule.obj (preOpen (zerosIncl s) W)),
      ∀ (z : ↥(VFC.zeros s)) (hz : z.val ∈ W),
        θ z (HA.openGerm O.openModule (preOpen (zerosIncl s) W) z hz a) = σ.1 ⟨z.val, hWV hz⟩

/-- `ψ` is the coefficient map `(o_B ⊗ o_E^∨)|_U → i_* o_X` given by the identifications. -/
def IsComparisonHom (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) O.openModule)) : Prop :=
  ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V)
    (z : ↥(VFC.zeros s)) (hz : zerosInto s U hU z ∈ V),
    θ z (HA.openGerm O.openModule (preOpen (zerosInto s U hU) V) z hz
      ((ψ.app (op V)).hom σ)) = σ.1 ⟨zerosInto s U hU z, hz⟩

variable (A : SectionDataAtlas s ι)

/-- The point of `B × E_I` underlying a regular point of the thickening `X_I`. -/
abbrev thickPoint (I : Finset ι) (y : A.toGA.Regular I) :
    B × Obs (fun a => (A.datum a).dim) I :=
  sectionIncl s (toThickening A.datum) A.valid I y

/-- **The canonical frames** of the section atlas.  At `y = (x, 0)`, for every local product
structure `ψ : M → B × E_I` around `y` (`M ⊆ ℝ^r × X_I^reg` open, `ψ(0, z) = z`, and the value
of (5.3.1) at `ψ(v, z)`, read in a trivialization of `E`, is `v`), and every local homology class
`a` of `M` at `(0, y)`: if `a` is `ε × e_I(t)(w)` in `ℝ^r × X_I^reg`, then it is `θ(t)(ε) × w` in
(chart of `B`) `× E_I`. -/
def IsCanonicalSectionFrame (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O) : Prop :=
  ∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
    (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
    (hy : y.val ∉ A.toGA.charts.bd I)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × A.toGA.Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M, B × Obs (fun a => (A.datum a).dim) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = thickPoint s A I m.val.2)
    (_hbase : ∀ m : M, (ψ m).1 ∈ e₀.baseSet ∧ (ψ m).1 ∈ (chartAt (VFC.Rn n) x.val).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1
      (thickEq s (toThickening A.datum) I (ψ m).1 (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × A.toGA.Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, VFC.Rn n × GA.E A.toGA.lab I))
    (_hχ : ∀ m : M, χ m =
      (chartAt (VFC.Rn n) x.val (ψ m).1 - chartAt (VFC.Rn n) x.val x.val, (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim A.toGA I = k) (h2 : n + GA.dimE A.toGA.lab I = k)
    (t : O.fiber x) (w : GA.ObsLine A.toGA.lab I R) (ε : vectorOrientation R r (E x.val))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim A.toGA I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd A.toGA I y hy R)).hom (e I x y p t w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))) h2)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
            (orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                  x.val))
              (θ x t ε)) ⊗ₜ[R] w))

/-- **Claim** (Proposition 5.3.4, first part): the section atlas is locally orientable and
`o_X ≅ o_B ⊗ o_E^∨` with compatible frames which are the canonical ones. -/
def CanonicalOrientationStatement : Prop :=
  GA.LocallyOrientable A.toGA ∧
    ∀ l : HA.RelativeShuffleLeibniz R,
      ∃ (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
        (e : GA.OrientationIdentification A.toGA R O),
        IsStalkComparison R s O θ ∧ IsCanonicalSectionFrame R s A l O θ e ∧
          GA.CompatibleIdentification A.toGA R O e

/-! ## The Euler side -/

/-- `s⁻¹(0)` as a compact subset of the neighbourhood `U`. -/
def zerosCompact (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) : KSet U :=
  ⟨Set.range (zerosInto s U hU), isCompact_range (zerosInto s U hU).continuous⟩

/-- `s^* τ` restricted to `(U, U ∖ X)`. -/
def eulerOn (τ : ThomGroup R r E) (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) :
    RelCechH (orientationAlong R r (E := E) (openIncl U)) (compactCompl (zerosCompact s U hU))
      r :=
  relPull (openIncl U) (A := compactCompl (zerosCompact s U hU))
    (A' := (asBundleSection s).nonzeroOpen r)
    (fun z hz hz0 => hz ⟨⟨z.val, hz0⟩, Subtype.ext rfl⟩)
    (orientationPull R r (E := E) (ContinuousMap.id B) (openIncl U)) r
    (eulerSupported R r τ (asBundleSection s))

/-! ## Proposition 5.3.4 -/

/-- `a` is the restriction to `X` of the class `α` on the neighbourhood `U`, through the
coefficient map `ψ` and the comparison `Φ` of the two Čech models. -/
def IsRestriction (O : GA.OrientationSystem ↥(VFC.zeros s) R) (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (p : ℕ)
    (ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) O.openModule))
    (Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH
        (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ))
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
    (a : HA.CompactCech.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ)) :
    Prop :=
  HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.vanishingIncl O A.toGA.boundary))) (p : ℤ) a =
    Φ (toOpenCechH O.openModule ⊥ p
      (relPull (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p α))

/-- **Proposition 5.3.4 for one section atlas, with sign `sign`.**  `[X]^vir`, characterised by
`VA.IsVFCWith` for the canonical frames, is `sign · e_c(E, s) ∩ [B]` on every open neighbourhood `U`
of `X`: if `a` is the restriction of `α ∈ Ȟ^{n-r}(U; o_B ⊗ o_E^∨)` and `c = α ∪ s^*τ`, then
`[X]^vir(a) = sign · [U](c)`.  For `n < r` the class vanishes. -/
def VirtualEulerStatement (sign : ℤˣ) : Prop :=
  ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (θ : FibreComparison R s O) (e : GA.OrientationIdentification A.toGA R O),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
  ∀ (h : GA.UnitsAt A.toGA.lab R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R),
    VA.IsVFCWith A.toGA R h O e v →
    (n < r → v = 0) ∧
    ∀ (p : ℕ) (hp : p + r = n) (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
      (τ : ThomGroup R r E), IsThomClass R r τ →
    ∀ μ : CompactH (baseOrientation R n (openIncl U)) n →ₗ[R] R,
      IsBaseFundamentalClass R n U μ →
    ∀ ψ, IsComparisonHom R s O θ U hU ψ →
    ∀ Φ, HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    ∀ (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
      (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n),
      IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
        (eulerOn R s τ U hU) c →
    ∀ (a : HA.CompactCech.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ))
      (a' : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r)),
      HEq a a' → IsRestriction R s A O U hU p ψ Φ α a →
      v a' = (sign : ℤ) • μ (toCompactH _ n (zerosCompact s U hU) c)

/-- **Claim**: the data quantified over in `VirtualEulerStatement` exist, and every class of `X`
is the restriction of a class of some neighbourhood, so that the statement determines
`[X]^vir`. -/
def VirtualEulerDataStatement [MetrizableSpace B] : Prop :=
  ∀ (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O),
    IsStalkComparison R s O θ →
  ∀ p : ℕ, p + r = n →
    (∀ (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U),
      (∃ ψ, IsComparisonHom R s O θ U hU ψ) ∧
      ∀ (τ : ThomGroup R r E) (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
        (hp : p + r = n), ∃ c, IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
          (eulerOn R s τ U hU) c) ∧
    (∃ Φ, HA.CompactCech.IsOpenCompactComparison O.openModule p Φ) ∧
    ∀ (Φ : HA.openCechH O.openModule p →ₗ[R]
        HA.CompactCech.compactCechH
          (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ)),
      HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
      ∀ a : HA.CompactCech.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ),
      ∃ (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U),
        ∀ ψ, IsComparisonHom R s O θ U hU ψ → ∃ α, IsRestriction R s A O U hU p ψ Φ α a

/-- **Claim (5.3.3)**, with its orientation signs and boundary cancellation: if `s` and `s'` are
joined by a homotopy with compact zero track, the virtual classes of the two section atlases, with
their canonical orientations, agree on every class of a neighbourhood `U` of the track. -/
def VirtualHomotopyStatement [MetrizableSpace B] : Prop :=
  ∀ (s' : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s')] (H : SectionHomotopy r E),
    (∀ b, H.val (b, 0) = s b) → (∀ b, H.val (b, 1) = s' b) →
    compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) →
  ∀ (ι' : Type) [DecidableEq ι'] (A' : SectionDataAtlas s' ι') (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O)
    (O' : GA.OrientationSystem ↥(VFC.zeros s') R) (θ' : FibreComparison R s' O')
    (e' : GA.OrientationIdentification A'.toGA R O'),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
    IsStalkComparison R s' O' θ' → IsCanonicalSectionFrame R s' A' l O' θ' e' →
    GA.CompatibleIdentification A'.toGA R O' e' →
  ∀ (h : GA.UnitsAt A.toGA.lab R) (h' : GA.UnitsAt A'.toGA.lab R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R)
    (v' : HA.compactCechH (VA.orientationComplex O' A'.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R),
    VA.IsVFCWith A.toGA R h O e v → VA.IsVFCWith A'.toGA R h' O' e' v' →
  ∀ (p : ℕ), p + r = n → ∀ (U : Opens B)
    (_ : ∀ (b : B) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → H.val (b, t) = 0 → b ∈ U)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (hU' : ∀ x : ↥(VFC.zeros s'), x.val ∈ U)
    ψ ψ' Φ Φ', IsComparisonHom R s O θ U hU ψ → IsComparisonHom R s' O' θ' U hU' ψ' →
    HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    HA.CompactCech.IsOpenCompactComparison O'.openModule p Φ' →
  ∀ (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p) a a' b b',
    IsRestriction R s A O U hU p ψ Φ α a → IsRestriction R s' A' O' U hU' p ψ' Φ' α a' →
    HEq a b → HEq a' b' → v b = v' b'

/-- The claims of §5.3 about the Euler classes of the smooth bundle (Definition 5.3.2): the Thom
class is unique, `e` does not depend on the section and `e_c` is invariant under homotopies with
compact zero track. -/
def SmoothEulerClassStatement : Prop :=
  ∀ [MetrizableSpace B], ThomClassStatement R r E ∧ EulerIndependenceStatement R r E ∧
    CompactEulerHomotopyStatement R r E

end Section

/-- **Claim (Proposition 5.3.4).**  There is a sign depending only on `(dim B, rank E)` such that
for every smooth manifold without boundary, smooth vector bundle, section with compact zero set,
section atlas and coefficient ring, the virtual fundamental class for the canonical orientation is
that sign times `e_c(E, s) ∩ [B]`. -/
def VirtualEulerSignStatement : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ,
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B]
      (n r : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι),
      VirtualEulerStatement R s A (sign n r)

end ImplicitAtlas.Full.SA
end
