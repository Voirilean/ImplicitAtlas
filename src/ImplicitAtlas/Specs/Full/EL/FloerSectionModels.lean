import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# Banach models of the weighted sections along a Floer cylinder

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6): C.1.6 (pp. 169–170, (C.1.8)–(C.1.9): the spaces
`W^{k,2,δ}(u^*TM)` and `W^{k-1,2,δ}(Ω^{0,1} ⊗ u^*TM)` on the cylinder with a *fixed* orbit at each
end and no free constant), C.4 (pp. 172–175: the weighted norms in the frames relative to the
orbit, integrals over one period), C.13.2 (p. 193).  Conventions of `FloerEnds`: a pair `(p, q)`
has positive orbit `p` (paired with `H₁`) and negative orbit `q` (paired with `H₀`); the time is
measured in turns (one period is `1`; `y 0 = t`), the axial coordinate is `y 1 = s`, and the
cylinder map is the `FloerCylinderMap` of the input.

## What is defined

1. **Sections along `u`.**  The map `u` of a `FloerOperatorDatum` is only of class `W^{k,2}_{loc}`
   (hence `C^{k-2}`, never smooth) and does not come with a smooth pull-back atlas.  A section
   of `u^*TM` over the lift of the cylinder to the plane is therefore recorded by its values
   `ξ y ∈ TangentSpace I (u y) = E` (`FloerAlong`); its *geometric coordinates* are computed in the
   target charts `extChartAt I x`: `FloerPatch.expr` is `e ∘ (d(extChartAt I x)_{u y}) (ξ y)`.
   A (0,1)-form is a **real anti-linear** map `η y : ℝ² → E` (`FloerForms`,
   `AntiLinearForm`: `η (j v) = - J_s η v` for the complex structure `j ∂_s = ∂_t` of the cylinder
   and the almost complex structure `J_s` of the path at the same `s`).
2. **Local and end conditions.**  `IsLocalSobolev`: weak derivatives up to order `k` (or `k-1`) in
   `L²` in *every* patch (`FloerPatch`: a chart of the target around a point, an open set with
   compact closure of the plane mapped by `u` into the chart).  The tail condition `IsFloerTail`
   is stated in the coordinates `d(log_t)_{u(t,s)}` of the smooth tube `FloerTube` of the orbit
   (the frame **relative to the orbit**; a parallel translation along geodesics gives an equivalent
   frame: this is part of `FloerSectionAnalysis`), weak derivatives on the lifted strip `s > N`,
   weighted `L²` integrals `e^{2δ s}` over **one period** (`endPeriod`).  There is **no
   free constant**: the weight forces the decay.
3. **Norms and choices.**  `FloerNormChoice`: the finite family of patches covering the compact
   part, the cut `N`, and the two tubes; `sourceNorm`, `targetNorm`: sums of patch norms and tail
   norms.  The norm depends on the choice only up to equivalence (p. 142).
4. **Models.**  `FloerSourceModel x W`, `FloerTargetModel x Y`: a *given* real normed space
   realizes the *actual* classes of sections (`IsClassRealization` of EL04: representatives exist,
   lie in the carrier and have the norm of the element; linear; every section of the carrier
   represents an element; the representative determines the element) and the class is the almost
   everywhere class (`ae_rep`).  Completeness is not part of a model: it is claimed in
   `FloerSectionAnalysis`.
5. **Representatives for the operator criterion.**  `IsPatchRep` (the coordinate expression of a
   representative in a patch, a.e.), `HasPatchValue` (a continuous representative with a value at
   a point, as `IsPointValue` of `SobolevBundle`), `FloerChartTransition` and `FloerTransitionLaw`
   (the transition rule between two patches: the expression in the second chart is obtained from
   the first by the derivative of the chart change at `u y`), and the geometric comparison
   `Compares` ("the same section is a representative of `w` and of `e w`") with its uniqueness.
6. **The link with EL04.**  `FloerEL04Dictionary`: a presentation of the cylinder by an actual
   `CylindricalEllipticData` of EL04 — lifts of the *punctured* core charts (the excised discs
   are cut out of the surface: the lifts, their compatibility and injectivity, the cover and the
   collar identifications are stated on `D.puncturedTarget`, `D.puncturedOverlap`,
   `D.puncturedCore`, and the two disjoint end strips meet the lifted core exactly on the collar
   annuli), smooth frames of `u^*TM` (and of the (0,1)-forms) in the cores, and on the ends the
   frames **relative to tubes of the orbits** (`FloerRelativeFrame`, Pardon C.4) with uniformly
   bounded finite-order jets of the change of coordinates and of its inverse
   (`HasUniformJetBound`) — and `FloerEL04Bridge`: the realizations `Xs`, `Xt` of EL04 are
   canonically isomorphic to the Floer models.  *Only in the presence of such a presentation*
   (smooth frames, smooth lifts): a rough `u` has no smooth atlas in general.
7. **The statement.**  `FloerSectionAnalysis`.

## Scope

Nothing here is a theorem of analysis: completeness, existence of models, independence of
choices, the transition law and the bridge are conjuncts of the `Prop` `FloerSectionAnalysis`,
to be proved.  Only the formal consequences of the definitions (`rel_injective`, uniqueness of
comparisons, `isFloerTail_iff_bound`) are proved.  The operator itself (the linearization) and
Fredholmness are *not* defined here.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.AN MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

section Along

variable (X : FloerCylinderInput)

/-- A section of `u^*TM` over the lifted cylinder `ℝ²`, by its values in the fibres
`TangentSpace I (u y) = E`, where `u y` is the lifted map `FloerCylinderInput.liftMap`.  The
geometric meaning is given only through the coordinates of `FloerPatch.expr` and
`FloerCylinderInput.tubeExpr`. -/
abbrev FloerAlong : Type := PlaneCoord → X.target.E

/-- A real `1`-form on the lifted cylinder with values in `u^*TM`: at every point a real linear map
`ℝ² → E`.  The (0,1)-forms are those which are anti-linear for the complex structures
(`AntiLinearForm`). -/
abbrev FloerForms : Type := PlaneCoord → (PlaneCoord →L[ℝ] X.target.E)

/-- `f` is `1`-periodic in `t = y 0`, almost everywhere (a section along the cylinder is a periodic
object on the lift). -/
def IsPeriodicAE {α : Type*} (f : PlaneCoord → α) : Prop :=
  ∀ᵐ y : PlaneCoord, f (y + planeDir 0) = f y

/-- Equality almost everywhere on the plane (the equivalence of representatives). -/
def AEEqOnPlane {α : Type*} (f g : PlaneCoord → α) : Prop := ∀ᵐ y : PlaneCoord, f y = g y

/-- The complex structure `j` of the cylinder in the coordinates `(y 0, y 1) = (t, s)`:
`j ∂_s = ∂_t`, `j ∂_t = -∂_s` (the holomorphic coordinate is `s + i t`). -/
def planeRot (v : PlaneCoord) : PlaneCoord := (v 1) • planeDir 0 - (v 0) • planeDir 1

/-- The reflection `s ↦ -s` on the negative end (`b = false`), so that the outward variable of
both ends is `y 1`, as in `FloerCylinderMap.outward`. -/
def reflectAt (b : Bool) (y : PlaneCoord) : PlaneCoord :=
  if b then y else y - (2 * y 1) • planeDir 1

/-- The lifted cylinder map `(t, s) ↦ u(t, s)` (on the universal cover in `t`; the negative end is
`y 1 = s ≤ 0`). -/
def FloerCylinderInput.liftMap : PlaneCoord → X.target.M := X.map.outward true

/-- A patch of the target: a chart `extChartAt I base`, a frame of the model space, and an open set
of the plane with compact closure which `u` maps into the chart.  All geometric coordinates of
sections are computed in patches; no smooth atlas on the cylinder is assumed. -/
structure FloerPatch where
  base : X.target.M
  dim : ℕ
  frame : X.target.E ≃L[ℝ] (Fin dim → ℝ)
  region : Set PlaneCoord
  isOpen_region : IsOpen region
  isCompact_closure : IsCompact (closure region)
  inPatch : X.map.inPatch base region

variable {X}

/-- The **geometric coordinates** in a patch: the derivative of the chart at `u y` applied to the
vector `f y`, in the chosen frame. -/
def FloerPatch.expr (P : FloerPatch X) (f : FloerAlong X) (y : PlaneCoord) : Fin P.dim → ℝ :=
  P.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I P.base)
    (X.liftMap y) (f y))

/-- Weak derivatives of order `≤ k` in `L²` in **every** patch (weak derivatives in the chart,
`IsChartSobolevVec`), the local condition of `FloerCylinderMap.localW` for sections. -/
def FloerCylinderInput.IsLocalSobolev (X : FloerCylinderInput) (k : ℕ) (f : FloerAlong X) : Prop :=
  ∀ P : FloerPatch X, IsChartSobolevVec P.region k 2 (P.expr f)

/-- The coordinates of a section on the end `b` **relative to the orbit**: the derivative of the
logarithm `log_t` of the smooth tube `A` at `u (t, ±s)` applied to the value of the section, as a
function of the outward variable `y 1`. -/
def FloerCylinderInput.tubeExpr (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (f : FloerAlong X) (y : PlaneCoord) : Fin A.n → ℝ :=
  mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.map.outward b y)
    (f (reflectAt b y))

/-! ### Weighted tails, integrals over one period -/

/-- A jet of weak derivatives of order `≤ k` of the tube expression on the open lifted strip
`y 1 > N` (across every seam of a fundamental domain), periodic and measurable. -/
def FloerTailJet {n : ℕ} (k : ℕ) (N : ℝ) (f : PlaneCoord → Fin n → ℝ)
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) : Prop :=
  ∀ i, ∀ ab ∈ chartMultiIndices k,
    chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (G i ab) ∧
    Function.Periodic (G i ab) (planeDir 0) ∧
    AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N))

/-- The weighted square norm of a jet: the integral over **one period** `[0,1) × [N, ∞)` of
`∑ |G|² e^{2 δ s}`. -/
def floerTailJetPow {n : ℕ} (k : ℕ) (δ N : ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
    ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))

/-- The weighted norm of the tail: the infimum over the jets, `(inf ∑∫ |G|² e^{2δ s})^{1/2}`
(meaningful on `IsFloerTail`). -/
def floerTailNorm {n : ℕ} (k : ℕ) (δ N : ℝ) (f : PlaneCoord → Fin n → ℝ) : ℝ :=
  ((⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet k N f G),
    floerTailJetPow k δ N G) ^ (1 / 2 : ℝ)).toReal

/-- The tail has a jet of finite weighted norm: no free constant (a nonzero constant has infinite
weighted norm because `δ > 0`). -/
def IsFloerTail {n : ℕ} (k : ℕ) (δ N : ℝ) (f : PlaneCoord → Fin n → ℝ) : Prop :=
  ∃ G, FloerTailJet k N f G ∧ floerTailJetPow k δ N G < ⊤

/-- `IsFloerTail` is the finiteness of `FloerTailBound` of `FloerWeightedMaps`. -/
theorem isFloerTail_iff_bound {n : ℕ} (k : ℕ) (δ N : ℝ) (f : PlaneCoord → Fin n → ℝ) :
    IsFloerTail k δ N f ↔ FloerTailBound k δ N f ⊤ :=
  ⟨fun ⟨G, hG, h⟩ => ⟨G, fun i ab hab => hG i ab hab, h⟩,
    fun ⟨G, hG, h⟩ => ⟨G, fun i ab hab => hG i ab hab, h⟩⟩

/-! ### Choices of the norms -/

/-- A choice of the data defining the norms (Pardon p. 142: they are defined up to
commensurability): a cut `N ≥ 0`, one smooth tube for each end which contains the end of `u` beyond
the cut, and finitely many patches whose regions cover the compact part `|s| ≤ N` of one period. -/
structure FloerNormChoice (X : FloerCylinderInput) where
  cut : ℝ
  zero_le_cut : 0 ≤ cut
  tube : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)
  inTube : ∀ b : Bool, X.map.inTube b (tube b) cut
  m : ℕ
  patch : Fin m → FloerPatch X
  covers : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ cut} ⊆ ⋃ j, (patch j).region

variable {X : FloerCylinderInput}

/-- The norm of a function along `u` for the order `k` and the weight `δ`: the sum of the norms of
the geometric coordinates in the patches and of the weighted tail norms on both ends. -/
def FloerNormChoice.alongNorm (c : FloerNormChoice X) (k : ℕ) (δ : ℝ) (f : FloerAlong X) : ℝ :=
  (∑ j, chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr f)) +
    ∑ b : Bool, floerTailNorm k δ c.cut (X.tubeExpr b (c.tube b) f)

/-- A real `1`-form is a (0,1)-form with values in `u^*TM`: it is anti-linear, `η (j v) =
- J_s (η v)` with `J_s` the almost complex structure of the path at the axial coordinate `s` of
the point, `j` the complex structure of the cylinder (`planeRot`). -/
def AntiLinearForm (X : FloerCylinderInput) (η : FloerForms X) : Prop :=
  ∀ᵐ y : PlaneCoord, ∀ v : PlaneCoord,
    η y (planeRot v) = -((X.path.J (y 1)).endo (X.liftMap y) (η y v))

/-- The space of the classes of sections `W^{k,2,δ}(u^*TM)`: periodic, `W^{k,2}_{loc}` in every
patch, a tail of finite weighted norm on each of the two main ends, **no free constant**. -/
def FloerNormChoice.sourceCarrier (c : FloerNormChoice X) : Set (FloerAlong X) :=
  {ξ | IsPeriodicAE ξ ∧ X.IsLocalSobolev X.k ξ ∧
    ∀ b, IsFloerTail X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ)}

/-- The norm of the source. -/
def FloerNormChoice.sourceNorm (c : FloerNormChoice X) (ξ : FloerAlong X) : ℝ :=
  c.alongNorm X.k X.δ ξ

/-- The space of the (0,1)-forms `W^{k-1,2,δ}(Ω^{0,1} ⊗ u^*TM)`: periodic, real anti-linear,
both components (the values on `∂_s` and on `∂_t`) of class `W^{k-1,2}_{loc}` in every patch with
a tail of finite weighted norm for the order `k - 1`. -/
def FloerNormChoice.targetCarrier (c : FloerNormChoice X) : Set (FloerForms X) :=
  {η | IsPeriodicAE η ∧ AntiLinearForm X η ∧ ∀ d : Fin 2,
    X.IsLocalSobolev (X.k - 1) (fun y => η y (planeDir d)) ∧
    ∀ b, IsFloerTail (X.k - 1) X.δ c.cut
      (X.tubeExpr b (c.tube b) (fun y => η y (planeDir d)))}

/-- The norm of the target: the sum of the norms of the two components. -/
def FloerNormChoice.targetNorm (c : FloerNormChoice X) (η : FloerForms X) : ℝ :=
  ∑ d : Fin 2, c.alongNorm (X.k - 1) X.δ (fun y => η y (planeDir d))

/-! ### The models -/

/-- A **realization of the source** by the real normed space `W`: for the data `x`, a norm choice,
and a relation `rel w ξ` ("`ξ` is a representative of `w`") such that `W` realizes the space of
classes of `FloerNormChoice.sourceCarrier` with `sourceNorm` (`IsClassRealization`: existence,
membership, equality of norms, additivity and homogeneity, surjectivity, uniqueness), and the
class of `ξ` is an almost everywhere class (`ae_rep`).  Completeness is not assumed. -/
structure FloerSourceModel (x : FloerOperatorDatum) (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℝ W] : Type 1 where
  choice : FloerNormChoice x.raw
  rel : W → FloerAlong x.raw → Prop
  isRealization : IsClassRealization W rel choice.sourceCarrier choice.sourceNorm
  ae_rep : ∀ w ξ ξ', rel w ξ → AEEqOnPlane ξ ξ' → ξ' ∈ choice.sourceCarrier → rel w ξ'

/-- A **realization of the target** by the real normed space `Y`, as `FloerSourceModel`. -/
structure FloerTargetModel (x : FloerOperatorDatum) (Y : Type) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] : Type 1 where
  choice : FloerNormChoice x.raw
  rel : Y → FloerForms x.raw → Prop
  isRealization : IsClassRealization Y rel choice.targetCarrier choice.targetNorm
  ae_rep : ∀ w η η', rel w η → AEEqOnPlane η η' → η' ∈ choice.targetCarrier → rel w η'

/-! ### Representatives, transitions and the comparison criterion -/

variable {x : FloerOperatorDatum} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `g` is a **local representative** of `w` in the patch `P`: the geometric coordinates in `P`
of a representative of `w`, almost everywhere on the region of `P`. -/
def FloerSourceModel.IsPatchRep (m : FloerSourceModel x W) (w : W) (P : FloerPatch x.raw)
    (g : PlaneCoord → Fin P.dim → ℝ) : Prop :=
  ∃ ξ, m.rel w ξ ∧ g =ᵐ[volume.restrict P.region] P.expr ξ

/-- `v` is the **value** of `w` at `y` in `P`: a representative whose coordinates in `P` agree
almost everywhere on an open neighbourhood `U` of `y` with a function continuous on `U` taking the
value `v` at `y` (the pointwise relation of `IsPointValue`; the value need not exist). -/
def FloerSourceModel.HasPatchValue (m : FloerSourceModel x W) (w : W) (P : FloerPatch x.raw)
    (y : PlaneCoord) (v : Fin P.dim → ℝ) : Prop :=
  ∃ (ξ : FloerAlong x.raw) (F : PlaneCoord → Fin P.dim → ℝ) (U : Set PlaneCoord),
    m.rel w ξ ∧ IsOpen U ∧ y ∈ U ∧ U ⊆ P.region ∧ ContinuousOn F U ∧
      P.expr ξ =ᵐ[volume.restrict U] F ∧ F y = v

/-- The coordinates of any representative are a local representative. -/
theorem FloerSourceModel.isPatchRep_expr (m : FloerSourceModel x W) {w : W}
    {ξ : FloerAlong x.raw} (h : m.rel w ξ) (P : FloerPatch x.raw) :
    m.IsPatchRep w P (P.expr ξ) :=
  ⟨ξ, h, Filter.EventuallyEq.rfl⟩

/-- The same section cannot represent two elements. -/
theorem FloerSourceModel.rel_injective (m : FloerSourceModel x W) {w w' : W}
    {ξ : FloerAlong x.raw} (h : m.rel w ξ) (h' : m.rel w' ξ) : w = w' :=
  m.isRealization.unique w w' ξ h h'

/-- Local representative of the component `d` (`0`: on `∂_t`, `1`: on `∂_s`) of an element of the
target. -/
def FloerTargetModel.IsPatchRep {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) (w : Y) (P : FloerPatch x.raw) (d : Fin 2)
    (g : PlaneCoord → Fin P.dim → ℝ) : Prop :=
  ∃ η, m.rel w η ∧ g =ᵐ[volume.restrict P.region] P.expr (fun y => η y (planeDir d))

/-- Value of the component `d` of an element of the target at a point. -/
def FloerTargetModel.HasPatchValue {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) (w : Y) (P : FloerPatch x.raw) (d : Fin 2)
    (y : PlaneCoord) (v : Fin P.dim → ℝ) : Prop :=
  ∃ (η : FloerForms x.raw) (F : PlaneCoord → Fin P.dim → ℝ) (U : Set PlaneCoord),
    m.rel w η ∧ IsOpen U ∧ y ∈ U ∧ U ⊆ P.region ∧ ContinuousOn F U ∧
      P.expr (fun z => η z (planeDir d)) =ᵐ[volume.restrict U] F ∧ F y = v

/-- The same form cannot represent two elements of the target. -/
theorem FloerTargetModel.rel_injective {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {w w' : Y} {η : FloerForms x.raw}
    (h : m.rel w η) (h' : m.rel w' η) : w = w' :=
  m.isRealization.unique w w' η h h'

/-- The derivative at `extChartAt I x z` of the change of charts from the chart at `x` to the chart
at `x'`. -/
def FloerChartTransition (T : FloerTarget) (x x' z : T.M) : T.E →L[ℝ] T.E :=
  fderivWithin ℝ (extChartAt T.I x' ∘ (extChartAt T.I x).symm) (Set.range T.I)
    (extChartAt T.I x z)

/-- **Transition rule** (statement): wherever `u y` lies in the domains of both charts, the
coordinates of a section in the second patch are those in the first patch transformed by the
derivative of the change of charts (the chain rule for `mfderiv`); in particular the weak
equations of an operator written in patches are compatible. -/
def FloerTransitionLaw : Prop :=
  ∀ (X : FloerCylinderInput) (P P' : FloerPatch X) (ξ : FloerAlong X) (y : PlaneCoord),
    X.liftMap y ∈ (extChartAt X.target.I P.base).source →
    X.liftMap y ∈ (extChartAt X.target.I P'.base).source →
      P'.expr ξ y = P'.frame (FloerChartTransition X.target P.base P'.base (X.liftMap y)
        (P.frame.symm (P.expr ξ y)))

/-- **Geometric comparison criterion**: `e` identifies `m₁` and `m₂` when every representative of
`w` in `m₁` is a representative of `e w` in `m₂` — the same section represents both elements. -/
def FloerSourceModel.Compares {W₂ : Type} [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (m₁ : FloerSourceModel x W) (m₂ : FloerSourceModel x W₂) (e : W ≃L[ℝ] W₂) : Prop :=
  ∀ w ξ, m₁.rel w ξ → m₂.rel (e w) ξ

/-- A comparison is determined by the criterion. -/
theorem FloerSourceModel.Compares.unique {W₂ : Type} [NormedAddCommGroup W₂]
    [NormedSpace ℝ W₂] {m₁ : FloerSourceModel x W} {m₂ : FloerSourceModel x W₂}
    {e e' : W ≃L[ℝ] W₂} (h : m₁.Compares m₂ e) (h' : m₁.Compares m₂ e') : e = e' := by
  ext w
  obtain ⟨ξ, hξ⟩ := m₁.isRealization.exists_rep w
  exact m₂.isRealization.unique _ _ ξ (h w ξ hξ) (h' w ξ hξ)

/-- The comparison criterion for the targets. -/
def FloerTargetModel.Compares {Y Y₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (m₁ : FloerTargetModel x Y) (m₂ : FloerTargetModel x Y₂) (e : Y ≃L[ℝ] Y₂) : Prop :=
  ∀ w η, m₁.rel w η → m₂.rel (e w) η

/-- A comparison of targets is determined by the criterion. -/
theorem FloerTargetModel.Compares.unique {Y Y₂ : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {m₁ : FloerTargetModel x Y} {m₂ : FloerTargetModel x Y₂}
    {e e' : Y ≃L[ℝ] Y₂} (h : m₁.Compares m₂ e) (h' : m₁.Compares m₂ e') : e = e' := by
  ext w
  obtain ⟨η, hη⟩ := m₁.isRealization.exists_rep w
  exact m₂.isRealization.unique _ _ η (h w η hη) (h' w η hη)

end Along

/-! ### Presentation by an EL04 model -/

section Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A field of frames `F y : (ι → ℝ) ≃L E` of `u^*TM` along `pt` over `dom` is smooth if its
coordinates in every patch are `C^∞` functions of `y`. -/
def IsSmoothFrameAlong (X : FloerCylinderInput) (dom : Set PlaneCoord)
    (pt : PlaneCoord → PlaneCoord) (F : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)) : Prop :=
  ∀ (P : FloerPatch X) (v : ι → ℝ),
    ContDiffOn ℝ ∞ (fun y => P.frame (mfderiv X.target.I 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base) (X.liftMap (pt y)) (F y v)))
      {y | y ∈ dom ∧ X.liftMap (pt y) ∈ (extChartAt X.target.I P.base).source}

/-- All derivatives of order `≤ k` of `f` are uniformly bounded on `U` (`U` is open in the
applications, so the derivatives are taken inside `U`).  Multiplication by a coefficient with this
property is bounded on the `W^{k,2}` of one period; this is the bounded-jet condition of Pardon
B.4.3–(B.4.7) for the frames relative to the orbit of C.4. -/
def HasUniformJetBound (k : ℕ) (U : Set PlaneCoord) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : PlaneCoord → V) : Prop :=
  ∃ C : ℝ, ∀ y ∈ U, ∀ n ≤ k, ‖iteratedFDeriv ℝ n f y‖ ≤ C

/-- The collar annulus `e.change '' e.collar` of the end `e`, viewed as a subset of `Surf`: the
part of the punctured core which the strip of the end also describes. -/
def CylindricalEnd.collarSurf {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S) :
    Set Surf :=
  (S.chart e.chartIdx).symm '' (e.change '' e.collar)

/-- A **local branch of a lift modulo the period `ℤ • planeDir 0`**: on the open set `V`,
the values `lift z` agree with a smooth map `f z` up to an integer multiple of the period.
A global single-valued representative of a map to the cylinder `ℝ² / ℤ·planeDir 0` need not
be continuous; the local branches are its smooth local sections. -/
def IsLiftBranchModPeriod (lift : PlaneCoord → PlaneCoord) (y : PlaneCoord)
    (V : Set PlaneCoord) (f : PlaneCoord → PlaneCoord) : Prop :=
  IsOpen V ∧ y ∈ V ∧ ContDiffOn ℝ ∞ f V ∧
    ∀ z ∈ V, ∃ m : ℤ, lift z = f z + (m : ℝ) • planeDir 0

/-- **Smoothness of a lift modulo the period**: every point of `U` has an open neighbourhood
on which `lift` agrees modulo the period with a smooth branch, and the derivative of every
such branch at the point is `dlift y`.  This replaces the impossible single-valued smoothness
on a full-period collar annulus (Pardon C.4, C.13.2). -/
def IsSmoothLiftModPeriod (U : Set PlaneCoord) (lift : PlaneCoord → PlaneCoord)
    (dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)) : Prop :=
  ∀ y ∈ U, ∃ (V : Set PlaneCoord) (f : PlaneCoord → PlaneCoord),
    IsLiftBranchModPeriod lift y V f ∧ V ⊆ U ∧ fderiv ℝ f y = dlift y

/-- A **frame relative to a tube** of the orbit (Pardon C.4, pp. 172–174: the frame *of the
orbit*, not an arbitrary smooth frame of `u^*TM`): a periodic frame `frame` of `u^*TM` on the
strip, the tube `A` of the orbit, and the change of coordinates `toTube y` from the frame
`frame y` to the tube frame, read through the derivative of the tube logarithm at the actual
point `X.liftMap y`: `mfderiv (A.log (y 0)) (X.liftMap y) (frame y v) = toTube y v`,
with its inverse `ofTube y`; both are smooth, periodic, and have all derivatives of order `≤ k`
uniformly bounded on the strip.  (The comparison is made in the tube coordinates at the actual
point, not in the model space at the orbit point.)  A free smooth frame may be multiplied by `exp(s²)` on the far
end: the `D`-coordinates of a section of Floer norm `≈ 1` supported near `s = n` would then have
norm `≤ poly(n) e^{-n² + O(n)}`, and no linear homeomorphism could identify the two spaces.
The uniform bounds are exactly what excludes this. -/
structure FloerRelativeFrame (X : FloerCylinderInput) {p : FloerEnd X.target}
    (A : FloerTube p) (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (strip : Set PlaneCoord) :
    Type 1 where
  frame : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)
  toTube : PlaneCoord → ((ι → ℝ) →L[ℝ] (Fin A.n → ℝ))
  ofTube : PlaneCoord → ((Fin A.n → ℝ) →L[ℝ] (ι → ℝ))
  frame_rel : ∀ y ∈ strip, ∀ v,
    mfderiv X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (X.liftMap y)
      (frame y v) = toTube y v
  left_inv : ∀ y ∈ strip, ∀ v, ofTube y (toTube y v) = v
  right_inv : ∀ y ∈ strip, ∀ v, toTube y (ofTube y v) = v
  periodic_frame : ∀ y, frame (y + planeDir 0) = frame y
  periodic_toTube : ∀ y, toTube (y + planeDir 0) = toTube y
  periodic_ofTube : ∀ y, ofTube (y + planeDir 0) = ofTube y
  smooth_toTube : ∀ m : ℕ, ContDiffOn ℝ m toTube strip
  smooth_ofTube : ∀ m : ℕ, ContDiffOn ℝ m ofTube strip
  bound_toTube : HasUniformJetBound k strip toTube
  bound_ofTube : HasUniformJetBound k strip ofTube

/-- A **presentation of the Floer cylinder by the model `D` of EL04**: the finite chart system of
`D` parametrizes (modulo the period) the *punctured* core `D.coreSurf` (the compactification
with the excised discs of the two ends removed) by smooth maps with invertible derivative
(`lift`, on the punctured chart targets `D.puncturedTarget a`, compatible and injective modulo
the period on the punctured overlaps `D.puncturedOverlap a b`); `D` has exactly the two *main*
ends (`endIdx`, positive and negative), whose strips are disjoint and never meet the lifted
punctured core except on the actual collar annuli (`collar_lift`, `collar_exact`); every point of
the lifted cylinder lies in a lifted punctured core `D.puncturedCore a` or in a strip (`cover`),
so that core, collars and strips present the same periodic quotient surface; the bundles of `D`
are given by smooth frames of `u^*TM` in the cores (`srcFrame`, `tgtFrame`) and on the ends by
frames **relative to tubes of the orbits** (`endSrc`, `endTgt`, of order `k` and `k - 1`), the
tubes containing the ends of `u` (`inTube`); the lifts of the punctured core charts are smooth
modulo the period `ℤ • planeDir 0` with a well-defined local branch derivative `liftDeriv`; on the collars the frame changes of `D` are those of
the frames; and the cocycles of `D` express the compatibility of the expressions of **every**
periodic section and of **every** periodic anti-linear form on the punctured core.  In the core as
on the ends a form is recorded by its value on `∂₀` of the cylinder (the global frame of
`Λ^{0,1}`); the dependence on the chart is carried by `tgtFrame`.  This structure only exists when the pull-back of the bundle admits smooth frames: it is not a property
of every `u` of class `W^{k,2}`. -/
structure FloerEL04Dictionary (X : FloerCylinderInput) (D : CylindricalEllipticData ι) :
    Type 1 where
  endIdx : Bool ≃ D.E
  positive_end : (D.endData (endIdx true)).direction = EndDirection.positive
  negative_end : (D.endData (endIdx false)).direction = EndDirection.negative
  main_ends : ∀ b, (D.endData (endIdx b)).spectral.isMain
  tube : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)
  inTube : ∀ b, ∀ y ∈ (D.endData (endIdx b)).region.strip,
    X.liftMap y ∈ (tube b).image (y 0 : FloerTime)
  endSrc : ∀ b, FloerRelativeFrame X (tube b) ι X.k (D.endData (endIdx b)).region.strip
  endTgt : ∀ b, FloerRelativeFrame X (tube b) ι (X.k - 1) (D.endData (endIdx b)).region.strip
  lift : D.A → PlaneCoord → PlaneCoord
  /-- The derivative of every local branch of `lift a` (well-defined modulo the period). -/
  liftDeriv : D.A → PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)
  srcFrame : D.A → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)
  tgtFrame : D.A → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)
  smooth_lift : ∀ a, IsSmoothLiftModPeriod (D.puncturedTarget a) (lift a) (liftDeriv a)
  lift_diffeo : ∀ a, ∀ y ∈ D.puncturedTarget a, Function.Bijective (liftDeriv a y)
  smooth_srcFrame : ∀ a, IsSmoothFrameAlong X (D.puncturedTarget a) (lift a) (srcFrame a)
  smooth_tgtFrame : ∀ a, IsSmoothFrameAlong X (D.puncturedTarget a) (lift a) (tgtFrame a)
  smooth_endSrcFrame : ∀ b, IsSmoothFrameAlong X (D.endData (endIdx b)).region.strip id
    (endSrc b).frame
  smooth_endTgtFrame : ∀ b, IsSmoothFrameAlong X (D.endData (endIdx b)).region.strip id
    (endTgt b).frame
  lift_compat : ∀ a b, ∀ y ∈ D.puncturedOverlap a b, ∃ m : ℤ,
    lift b (D.S.change a b y) = lift a y + (m : ℝ) • planeDir 0
  lift_inj : ∀ a b, ∀ y ∈ D.puncturedTarget a, ∀ y' ∈ D.puncturedTarget b,
    (∃ m : ℤ, lift a y = lift b y' + (m : ℝ) • planeDir 0) →
      (D.S.chart a).symm y = (D.S.chart b).symm y'
  disjoint_strips : Disjoint (D.endData (endIdx true)).region.strip
    (D.endData (endIdx false)).region.strip
  cover : ∀ y : PlaneCoord, ∃ m : ℤ,
    (∃ a, ∃ z ∈ D.puncturedCore a, lift a z = y + (m : ℝ) • planeDir 0) ∨
      ∃ b, y + (m : ℝ) • planeDir 0 ∈ (D.endData (endIdx b)).region.strip
  collar_lift : ∀ b, ∀ y ∈ (D.endData (endIdx b)).collar, ∃ m : ℤ,
    lift (D.endData (endIdx b)).chartIdx ((D.endData (endIdx b)).change y) =
      y + (m : ℝ) • planeDir 0
  collar_exact : ∀ a b, ∀ z ∈ D.puncturedTarget a,
    lift a z ∈ (D.endData (endIdx b)).region.strip →
      (D.S.chart a).symm z ∈ (D.endData (endIdx b)).collarSurf
  collar_src : ∀ b, ∀ y ∈ (D.endData (endIdx b)).collar, ∀ v : ι → ℝ,
    (srcFrame (D.endData (endIdx b)).chartIdx ((D.endData (endIdx b)).change y)).symm
        ((endSrc b).frame y v) = ((D.endData (endIdx b)).srcFrame y).mulVec v
  collar_tgt : ∀ b, ∀ y ∈ (D.endData (endIdx b)).collar, ∀ v : ι → ℝ,
    (tgtFrame (D.endData (endIdx b)).chartIdx ((D.endData (endIdx b)).change y)).symm
        ((endTgt b).frame y v) = ((D.endData (endIdx b)).tgtFrame y).mulVec v
  src_compat : ∀ ξ : FloerAlong X, IsPeriodicAE ξ →
    D.IsPuncturedCompatible D.src (fun a y => (srcFrame a y).symm (ξ (lift a y)))
  tgt_compat : ∀ η : FloerForms X, IsPeriodicAE η → AntiLinearForm X η →
    D.IsPuncturedCompatible D.tgt
      (fun a y => (tgtFrame a y).symm (η (lift a y) (planeDir 0)))

variable {X : FloerCylinderInput} {D : CylindricalEllipticData ι}

/-- The frame of the source on the end `b`: the frame of the relative frame datum. -/
def FloerEL04Dictionary.endSrcFrame (dict : FloerEL04Dictionary X D) (b : Bool) :=
  (dict.endSrc b).frame

/-- The frame of the target on the end `b`: the frame of the relative frame datum. -/
def FloerEL04Dictionary.endTgtFrame (dict : FloerEL04Dictionary X D) (b : Bool) :=
  (dict.endTgt b).frame

/-- The tuple `s` of EL04 (expressions in the punctured core charts, constants and remainders on
the ends) and the section `ξ` along `u` describe the same section: in every punctured core chart
the expression is the coordinate of `ξ` in the frame — only the punctured target is tested, since
the expressions of `D` are those of sections of the punctured core `D.coreSurf` and the excised
discs are not part of the surface — and on every end the expression `srcEndExpr` (constant plus
`e^{-δ·distance} ·` remainder) is the coordinate of `ξ` in the end frame relative to the orbit. -/
def FloerEL04Dictionary.SrcCorr (dict : FloerEL04Dictionary X D) (δb δm : ℝ)
    (ξ : FloerAlong X) (s : SrcTuple D) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)),
    s.1 a y = (dict.srcFrame a y).symm (ξ (dict.lift a y))) ∧
  ∀ b, ∀ᵐ y ∂(volume.restrict (D.endData (dict.endIdx b)).region.strip),
    srcEndExpr D δb δm s (dict.endIdx b) y = (dict.endSrcFrame b y).symm (ξ y)

/-- The tuple `η` of EL04 and the form `ζ` describe the same (0,1)-form: the expression in a
punctured core chart is the coordinate, in the frame `tgtFrame`, of the value of `ζ` on `∂₀` of
the cylinder at the lifted point, and the expression on an end is the coordinate of the value of
`ζ` on `∂₀` of the cylinder (the unweighted expression: the weight is `tgtWeighted`).  In both
places the vector is `∂₀` of the cylinder, not the image of `∂₀` of the chart: this is the
convention of `collar_tgt`, and the factor between the two is absorbed by `tgtFrame`. -/
def FloerEL04Dictionary.TgtCorr (dict : FloerEL04Dictionary X D)
    (ζ : FloerForms X) (η : TgtTuple D) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)),
    η.1 a y = (dict.tgtFrame a y).symm
      (ζ (dict.lift a y) (planeDir 0))) ∧
  ∀ b, ∀ᵐ y ∂(volume.restrict (D.endData (dict.endIdx b)).region.strip),
    η.2 (dict.endIdx b) y = (dict.endTgtFrame b y).symm (ζ y (planeDir 0))

end Bridge

/-! ### The statement -/

section Analysis

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.normedT
  CylindricalFredholmRealization.spaceT

/-- **The link with EL04** (statement): for an admissible smooth presentation `dict` of the cylinder
by `D`, every EL04 realization of `D` (order `k = x.raw.k`, main weight `δ`) and every Floer model,
the Banach spaces of EL04 and of the Floer models are identified by a unique isomorphism of
topological vector spaces compatible with the representatives: a tuple `s` and a section `ξ` which
`SrcCorr`-correspond represent corresponding elements; the same for the targets. -/
def FloerEL04Bridge : Prop :=
  ∀ (x : FloerOperatorDatum) (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (dict : FloerEL04Dictionary x.raw D) (δb : ℝ)
    (_ : D.Admissible x.raw.k δb x.raw.δ)
    (r : CylindricalFredholmRealization D x.raw.k δb x.raw.δ)
    (Ws Wt : Type) [NormedAddCommGroup Ws] [NormedSpace ℝ Ws]
    [NormedAddCommGroup Wt] [NormedSpace ℝ Wt]
    (ms : FloerSourceModel x Ws) (mt : FloerTargetModel x Wt),
    (∃! e : r.Xs ≃L[ℝ] Ws, ∀ w s ξ, r.relS w s → dict.SrcCorr δb x.raw.δ ξ s →
        ξ ∈ ms.choice.sourceCarrier → ms.rel (e w) ξ) ∧
    (∃! e : r.Xt ≃L[ℝ] Wt, ∀ w η ζ, r.relT w η → dict.TgtCorr ζ η →
        ζ ∈ mt.choice.targetCarrier → mt.rel (e w) ζ)

/-- **Statement** (to be proved; Pardon C.1.6, C.4, B.4, B.5): the weighted section spaces along
the cylinder of every operator datum are Banach spaces realized by the models above, independently
of the choices:

1. every operator datum admits a choice of the norm data (a finite cover of the compact part by
   patches, tubes containing the ends);
2. for every datum and every choice there are *complete* normed spaces and models of the source and
   of the target realizing it;
3. any two models of the same datum are identified by a unique isomorphism of topological vector
   spaces by the geometric criterion `Compares` (this includes the independence of the tubes, of
   the cut, of the patches and of the frame relative to the orbit);
4. the transition rule between patches;
5. the link with the actual EL04 section models for every smooth presentation.

The statement claims nothing about the operator, nor that `u` has a smooth pull-back atlas. -/
def FloerSectionAnalysis : Prop :=
  (∀ x : FloerOperatorDatum, Nonempty (FloerNormChoice x.raw)) ∧
  (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
      ∃ m : FloerSourceModel x W, m.choice = c) ∧
  (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace Y ∧
      ∃ m : FloerTargetModel x Y, m.choice = c) ∧
  (∀ (x : FloerOperatorDatum) (W₁ W₂ : Type) [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (m₁ : FloerSourceModel x W₁) (m₂ : FloerSourceModel x W₂),
    ∃! e : W₁ ≃L[ℝ] W₂, m₁.Compares m₂ e) ∧
  (∀ (x : FloerOperatorDatum) (Y₁ Y₂ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (m₁ : FloerTargetModel x Y₁) (m₂ : FloerTargetModel x Y₂),
    ∃! e : Y₁ ≃L[ℝ] Y₂, m₁.Compares m₂ e) ∧
  FloerTransitionLaw ∧ FloerEL04Bridge

end Analysis

end ImplicitAtlas.Full.EL
end

