import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative

noncomputable section
namespace ImplicitAtlas.Full.EL.FixDraft
open ImplicitAtlas.Full.AN MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

section Bridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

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
periodic section and of **every** periodic anti-linear form on the punctured core.  This
structure only exists when the pull-back of the bundle admits smooth frames: it is not a property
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
punctured core chart is the coordinate of the value of `ζ` on the image of `∂₀` under the chart,
and the expression on an end is the coordinate of the value of `ζ` on `∂₀` of the cylinder (the
unweighted expression: the weight is `tgtWeighted`); the derivative of the lift on `∂₀` is its
well-defined local branch derivative `liftDeriv`. -/
def FloerEL04Dictionary.TgtCorr (dict : FloerEL04Dictionary X D)
    (ζ : FloerForms X) (η : TgtTuple D) : Prop :=
  (∀ a, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)),
    η.1 a y = (dict.tgtFrame a y).symm
      (ζ (dict.lift a y) (planeDir 0))) ∧
  ∀ b, ∀ᵐ y ∂(volume.restrict (D.endData (dict.endIdx b)).region.strip),
    η.2 (dict.endIdx b) y = (dict.endTgtFrame b y).symm (ζ y (planeDir 0))


end Bridge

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


end Analysis

section Cylindrical
variable {F : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In target coordinates an affine vector field has arbitrary value and
first derivative at the chosen point. Pull it back into the source frame
of the EL04 chart *before* differentiating, to include the frame derivative.
Evaluate the result on the image of the first coordinate vector, as in
`FloerEL04Dictionary.TgtCorr`. -/
def FloerLocalCoefficients (C : FloerConnectionData F) (U : Set PlaneCoord)
    (lift : PlaneCoord → PlaneCoord)
    (dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord))
    (S T : PlaneCoord → ((ι → ℝ) ≃L[ℝ] F.target.E)) (L : ChartFirstOrder ι) : Prop :=
  ∀ z ∈ U, ∀ P : FloerPatch F, lift z ∈ P.region →
    ∀ (v : F.target.E) (A : (ℝ × ℝ) →L[ℝ] F.target.E),
      let y := floerTS (lift z)
      let test := fun b => (S b).symm (F.fromCoords P.base (P.uCoord (lift b))
        (v + A (floerTS (dlift z (b - z)))))
      F.toCoords P.base (F.liftMap (lift z)) (T z (L.applySmooth test z)) =
        floerPrincipalValue C .trajectory P.base y v (fderiv ℝ (F.localMap P.base) y) A
          (floerTS (planeDir 0))

/-- Smooth presentations only. The axes of the two ends use the same
signed s-coordinate as the dictionary, so the lift on each end is id.
The core coefficients are tested on the punctured chart targets, where the
expressions of `D` live (the excised discs are not part of the surface).
No smooth coefficient hypothesis occurs in the general derivative. -/
def FloerEL04Dictionary.MatchesDerivative {D : CylindricalEllipticData ι}
    (d : FloerEL04Dictionary F D) (C : FloerConnectionData F) : Prop :=
  (∀ P : FloerPatch F, ContDiffOn ℝ ∞ P.uCoord P.region) ∧
  (∀ a, FloerLocalCoefficients C (D.puncturedTarget a) (d.lift a) (d.liftDeriv a)
    (d.srcFrame a) (d.tgtFrame a) (D.op a)) ∧
  ∀ b, FloerLocalCoefficients C (D.endData (d.endIdx b)).region.strip id
    (fun _ => ContinuousLinearMap.id ℝ PlaneCoord)
    (d.endSrcFrame b) (d.endTgtFrame b) (D.endData (d.endIdx b)).op


/-- Under the EL04 smoothness, ellipticity, convergence, spectral, and
weight hypotheses and agreement on affine jets, compare the two weak
equations. This does not ask for a smooth dictionary for a rough map.
The internal parameter δb does not affect the two main ends. -/
def FloerDerivativeWeakBridge : Prop :=
  ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (d : FloerEL04Dictionary x.raw D) (δb : ℝ),
    D.Admissible x.raw.k δb x.raw.δ → d.MatchesDerivative C →
    ∀ (cs ct : FloerNormChoice x.raw)
      (ξ : FloerAlong x.raw) (η : FloerForms x.raw)
      (s : SrcTuple D) (t : TgtTuple D),
      ξ ∈ cs.sourceCarrier → η ∈ ct.targetCarrier →
      s ∈ srcSections D x.raw.k δb x.raw.δ → t ∈ tgtSections D x.raw.k δb x.raw.δ →
      d.SrcCorr δb x.raw.δ ξ s → d.TgtCorr η t →
      (FloerWeakEquation C .trajectory ξ η ↔ IsWeakImage D δb x.raw.δ s t)


end Cylindrical

/-! ### Positive regression: on the collar the core expression of a form is the target frame
change of the end applied to the end expression. -/
section Regression
variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι}

theorem FloerEL04Dictionary.collar_tgtCorr (dict : FloerEL04Dictionary X D) (ζ : FloerForms X)
    (hζ : Function.Periodic ζ (planeDir 0)) (b : Bool) (y : PlaneCoord)
    (hy : y ∈ (D.endData (dict.endIdx b)).collar) :
    (dict.tgtFrame (D.endData (dict.endIdx b)).chartIdx
        ((D.endData (dict.endIdx b)).change y)).symm
        (ζ (dict.lift (D.endData (dict.endIdx b)).chartIdx
          ((D.endData (dict.endIdx b)).change y)) (planeDir 0)) =
      ((D.endData (dict.endIdx b)).tgtFrame y).mulVec
        ((dict.endTgtFrame b y).symm (ζ y (planeDir 0))) := by
  obtain ⟨m, hm⟩ := dict.collar_lift b y hy
  have hper : ζ (y + (m : ℝ) • planeDir 0) = ζ y := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact hζ.zsmul m y
  rw [hm, hper]
  have h := dict.collar_tgt b y hy ((dict.endTgtFrame b y).symm (ζ y (planeDir 0)))
  have h2 : (dict.endTgt b).frame y ((dict.endTgtFrame b y).symm (ζ y (planeDir 0))) =
      ζ y (planeDir 0) := (dict.endTgtFrame b y).apply_symm_apply _
  rw [h2] at h
  exact h

end Regression

set_option pp.fullNames true
#print FloerEL04Dictionary.TgtCorr
#print FloerLocalCoefficients
#print FloerEL04Dictionary.MatchesDerivative
#print FloerDerivativeWeakBridge
#print FloerEL04Bridge
#check @FloerEL04Dictionary.tgt_compat
#print axioms FloerEL04Dictionary.collar_tgtCorr

end ImplicitAtlas.Full.EL.FixDraft
end
