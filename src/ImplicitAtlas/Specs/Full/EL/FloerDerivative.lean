import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Specs.Full.EL.EllipticFredholm

/-!
# The unthickened derivative on representatives

Pardon, Appendix C, (C.1.8–9), (C.5.4–5), proof of C.11.1 and (C.13.4).
Use the ordered pair (positive p, negative q), the period-one lift, and the
axial variable without a change of scale. The statement of Fredholmness below
uses only the convention of the trajectory equation in the proof on p. 188.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped Manifold ContDiff

variable {F : FloerCylinderInput}

/-- Pass from the Euclidean plane of the weak charts to the product used
for the pointwise formula. The order is time, then axial distance. -/
def floerTS (y : PlaneCoord) : ℝ × ℝ := (y 0, y 1)

theorem floerTS_time : floerTS (planeDir 0) = (1, 0) := by
  simp [floerTS, planeDir, EuclideanSpace.single_apply]

theorem floerTS_axis : floerTS (planeDir 1) = (0, 1) := by
  simp [floerTS, planeDir, EuclideanSpace.single_apply]

/-- Two columns of weak first derivatives, with values in the model space
of the target chart. No derivative of a measurable representative is taken
in the classical sense. -/
abbrev FloerColumns (F : FloerCylinderInput) :=
  Fin 2 → PlaneCoord → F.target.E

def FloerColumns.atPoint (G : FloerColumns F) (y : PlaneCoord) :
    (ℝ × ℝ) →L[ℝ] F.target.E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (G 0 y) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (G 1 y)

/-- The same finite frame tests all columns by integration by parts. -/
def FloerPatch.WeakColumns (P : FloerPatch F) (f : PlaneCoord → F.target.E)
    (G : FloerColumns F) : Prop :=
  ∀ d, chartWeakDerivVec P.region (planeDir d) (fun y => P.frame (f y))
    (fun y => P.frame (G d y))

def FloerPatch.uCoord (P : FloerPatch F) (y : PlaneCoord) :=
  F.localMap P.base (floerTS y)

def FloerPatch.vCoord (P : FloerPatch F) (ξ : FloerAlong F) (y : PlaneCoord) :=
  F.toCoords P.base (F.liftMap y) (ξ y)

theorem FloerPatch.uCoord_frame (P : FloerPatch F) (y : PlaneCoord) :
    P.frame (P.uCoord y) = F.map.coord P.base P.frame y := rfl

theorem FloerPatch.vCoord_frame (P : FloerPatch F) (ξ : FloerAlong F) (y : PlaneCoord) :
    P.frame (P.vCoord ξ y) = P.expr ξ y := rfl

/-- The left and right columns come respectively from u and the actual
coordinate expression d(chart) ξ. In particular this differentiates the
change of frame as well as the field. -/
def FloerPatch.IsFirstJet (P : FloerPatch F) (ξ : FloerAlong F)
    (U V : FloerColumns F) : Prop :=
  P.WeakColumns P.uCoord U ∧ P.WeakColumns (P.vCoord ξ) V

/-- In a patch substitute weak columns in the covariant derivative, torsion,
and spatial derivative of the Hamiltonian field. Project their sum once. -/
def FloerPatch.DerivativeFormula (P : FloerPatch F) (C : FloerConnectionData F)
    (mode : FloerHamiltonianConvention) (ξ : FloerAlong F) (η : FloerForms F)
    (U V : FloerColumns F) : Prop :=
  ∀ᵐ y ∂(volume.restrict P.region), ∀ v : PlaneCoord,
    F.toCoords P.base (F.liftMap y) (η y v) =
      floerPrincipalValue C mode P.base (floerTS y) (P.vCoord ξ y)
        (FloerColumns.atPoint (F := F) U y) (FloerColumns.atPoint (F := F) V y) (floerTS v)

/-- Existence as well as testing against every weak jet avoids vacuous
equations on an ill-defined representative. Patches range over the lifted
plane, including the seams and the two unbounded tails. -/
def FloerWeakEquation (C : FloerConnectionData F) (mode : FloerHamiltonianConvention)
    (ξ : FloerAlong F) (η : FloerForms F) : Prop :=
  ∀ P : FloerPatch F, (∃ U V, P.IsFirstJet ξ U V) ∧
    ∀ U V, P.IsFirstJet ξ U V → P.DerivativeFormula C mode ξ η U V

/-- At fixed time coordinate and fixed X the printed coefficient contributes
+2 times the covariant Hamiltonian term, and the trajectory coefficient −1.
Only the latter is used on the spectral side. -/
theorem floerPrincipalTensor_shift (C : FloerConnectionData F) (a : F.target.M)
    (z : ℝ × ℝ) (y ξ : F.target.E) (U V : (ℝ × ℝ) →L[ℝ] F.target.E)
    (v : ℝ × ℝ) :
    floerPrincipalTensor C .printed a z y ξ U V v -
      floerPrincipalTensor C .trajectory a z y ξ U V v =
    (3 : ℝ) • (v.1 • (fderiv ℝ (F.fieldAt z a) y ξ +
      C.corrected z.2 a y ξ (F.fieldAt z a y))) := by
  simp only [floerPrincipalTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    FloerHamiltonianConvention.coeff]
  module

/-- Twice the output on the axial basis vector is the axial term plus
J times the time term, with the derivative of X subtracted. -/
theorem FloerPatch.DerivativeFormula.axis {P : FloerPatch F} {C : FloerConnectionData F}
    {ξ : FloerAlong F} {η : FloerForms F} {U V : FloerColumns F}
    (h : P.DerivativeFormula C .trajectory ξ η U V) :
    ∀ᵐ y ∂(volume.restrict P.region),
      let L := floerPrincipalTensor C .trajectory P.base (floerTS y) (P.uCoord y)
        (P.vCoord ξ y) (FloerColumns.atPoint (F := F) U y) (FloerColumns.atPoint (F := F) V y)
      (2 : ℝ) • F.toCoords P.base (F.liftMap y) (η y (planeDir 1)) =
        L (0,1) + F.complexAt (floerTS y).2 P.base (P.uCoord y) (L (1,0)) := by
  filter_upwards [h] with y hy
  have hr : cylinderRotation (0,1) = (1,0) := by
    change ((1 : ℝ), -(0 : ℝ)) = (1,0)
    rw [neg_zero]
  dsimp only
  rw [hy, floerTS_axis]
  simp only [floerPrincipalValue, cylinderProject, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, hr, smul_smul,
    FloerPatch.uCoord]
  norm_num

section Realization
variable {x : FloerOperatorDatum}
  {W Y W' Y' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Equality of graphs on carrier representatives. The data of the canonical
connection must exist, and the formula is independent of its presentation.
There is no surjectivity or Fredholm requirement. -/
def RealizesFloerDerivativeOn (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (D : W →L[ℝ] Y) : Prop :=
  Nonempty (FloerConnectionData x.raw) ∧
  ∀ (C : FloerConnectionData x.raw) w ξ, ms.rel w ξ →
    ∀ η ∈ mt.choice.targetCarrier,
      mt.rel (D w) η ↔ FloerWeakEquation C .trajectory ξ η

/-- (C.13.4) in some complete weighted models of the given two spaces. -/
def RealizesFloerDerivative (x : FloerOperatorDatum) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) : Prop :=
  CompleteSpace W ∧ CompleteSpace Y ∧
    ∃ (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y),
      RealizesFloerDerivativeOn ms mt D

namespace RealizesFloerDerivativeOn
variable {ms : FloerSourceModel x W} {mt : FloerTargetModel x Y} {D : W →L[ℝ] Y}
  {ms' : FloerSourceModel x W'} {mt' : FloerTargetModel x Y'} {D' : W' →L[ℝ] Y'}

theorem weak (h : RealizesFloerDerivativeOn ms mt D) (C : FloerConnectionData x.raw)
    {w : W} {ξ : FloerAlong x.raw} {η : FloerForms x.raw} (hs : ms.rel w ξ)
    (ht : mt.rel (D w) η) : FloerWeakEquation C .trajectory ξ η :=
  (h.2 C w ξ hs η (mt.isRealization.rep_mem _ _ ht)).mp ht

/-- Commutation follows from the representative relations alone. -/
theorem commutes (h : RealizesFloerDerivativeOn ms mt D)
    (h' : RealizesFloerDerivativeOn ms' mt' D') {e : W ≃L[ℝ] W'} {f : Y ≃L[ℝ] Y'}
    (he : ms.Compares ms' e) (hf : mt.Compares mt' f) (w : W) :
    f (D w) = D' (e w) := by
  obtain ⟨C⟩ := h.1
  obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
  obtain ⟨η, hη⟩ := mt.isRealization.exists_rep (D w)
  have ht := hf _ _ hη
  exact mt'.rel_injective ht ((h'.2 C _ _ (he _ _ hξ) _
    (mt'.isRealization.rep_mem _ _ ht)).mpr (h.weak C hξ hη))

theorem unique (h : RealizesFloerDerivativeOn ms mt D) {D₂ : W →L[ℝ] Y}
    (h₂ : RealizesFloerDerivativeOn ms mt D₂) : D = D₂ := by
  ext w
  exact h.commutes h₂ (e := ContinuousLinearEquiv.refl ℝ W)
    (f := ContinuousLinearEquiv.refl ℝ Y) (fun _ _ a => a) (fun _ _ a => a) w

end RealizesFloerDerivativeOn
end Realization

/-! ### Comparison with the cylindrical weak equations of EL04

A dictionary only compares bundles. It does not force the two first-order
systems to have the same coefficients. We test these coefficients on all
affine first jets before asking for the distributional comparison. -/
section Cylindrical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In target coordinates an affine vector field has arbitrary value and
first derivative at the chosen point. Pull it back into the source frame
of the EL04 chart *before* differentiating, to include the frame derivative.
Evaluate the result on `∂₀` of the cylinder, as in `FloerEL04Dictionary.TgtCorr`; the factor
between `∂₀` of the cylinder and `∂₀` of the chart is absorbed by the target frame `T`. -/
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

/-- Reading off the actual operator graph in a smooth presentation.
In particular the target tuple can be tested without first choosing
a Banach space for the cylindrical row. -/
theorem RealizesFloerDerivativeOn.weakImage_iff
    {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel x W} {mt : FloerTargetModel x Y}
    {A : W →L[ℝ] Y} (h : RealizesFloerDerivativeOn ms mt A)
    (bridge : FloerDerivativeWeakBridge)
    {C : FloerConnectionData x.raw} {D : CylindricalEllipticData ι}
    {d : FloerEL04Dictionary x.raw D} {δb : ℝ}
    (ha : D.Admissible x.raw.k δb x.raw.δ) (hc : d.MatchesDerivative C)
    {w : W} {ξ : FloerAlong x.raw} {η : FloerForms x.raw}
    {s : SrcTuple D} {t : TgtTuple D}
    (hx : ms.rel w ξ) (hy : η ∈ mt.choice.targetCarrier)
    (hs : s ∈ srcSections D x.raw.k δb x.raw.δ)
    (ht : t ∈ tgtSections D x.raw.k δb x.raw.δ)
    (hxs : d.SrcCorr δb x.raw.δ ξ s) (hyt : d.TgtCorr η t) :
    IsWeakImage D δb x.raw.δ s t ↔ mt.rel (A w) η :=
  ((h.2 C w ξ hx η hy).trans (bridge x C ι D d δb ha hc ms.choice mt.choice ξ η s t
    (ms.isRealization.rep_mem w ξ hx) hy hs ht hxs hyt)).symm

end Cylindrical

/-! ### Unconditional statements of the analytic obligations -/

/-- Existence on every legal input of (C.13.4). A solution of the nonlinear
equation, a choice of charts on the whole pullback, and a spectral theorem
are not part of the hypotheses. -/
def FloerDerivativeExistence : Prop :=
  ∀ x : FloerOperatorDatum,
    ∃ (W Y : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (A : W →L[ℝ] Y),
      RealizesFloerDerivative x A

/-- For each specified pair of models, not just the existential pair,
the graph gives a bounded Fredholm operator. -/
def FloerDerivativeOnModels : Prop :=
  ∀ (x : FloerOperatorDatum) (W Y : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y),
    CompleteSpace W ∧ CompleteSpace Y ∧
      ∃ A : W →L[ℝ] Y, RealizesFloerDerivativeOn ms mt A ∧ fredholmCondition A

/-- Fredholmness is a conclusion for every realization. -/
def FloerDerivativeFredholm : Prop :=
  ∀ (x : FloerOperatorDatum) (W Y : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : W →L[ℝ] Y), RealizesFloerDerivative x A → fredholmCondition A

theorem FloerDerivativeOnModels.fredholm (h : FloerDerivativeOnModels) :
    FloerDerivativeFredholm := by
  rintro x W Y _ _ _ _ A ⟨_, _, ms, mt, ha⟩
  obtain ⟨B, hb, hf⟩ := (h x W Y ms mt).2.2
  rw [ha.unique hb]
  exact hf

/-- Change of models by the same representatives. Both isomorphisms and
commutativity are conclusions. Uniqueness of these isomorphisms follows
separately from the two `Compares.unique` lemmas. -/
def FloerDerivativeComparison : Prop :=
  ∀ (x : FloerOperatorDatum) (W Y V Z : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (ns : FloerSourceModel x V) (nt : FloerTargetModel x Z)
    (A : W →L[ℝ] Y) (B : V →L[ℝ] Z),
    RealizesFloerDerivativeOn ms mt A → RealizesFloerDerivativeOn ns nt B →
    ∃ (e : W ≃L[ℝ] V) (f : Y ≃L[ℝ] Z),
      ms.Compares ns e ∧ mt.Compares nt f ∧ ∀ w, f (A w) = B (e w)

theorem FloerSectionAnalysis.derivativeComparison (h : FloerSectionAnalysis) :
    FloerDerivativeComparison := by
  intro x W Y V Z _ _ _ _ _ _ _ _ ms mt ns nt A B ha hb
  obtain ⟨e, he, _⟩ := h.2.2.2.1 x W V ms ns
  obtain ⟨f, hf, _⟩ := h.2.2.2.2.1 x Y Z mt nt
  exact ⟨e, f, he, hf, ha.commutes hb he hf⟩

/-- (C.13.4), with the normalization of the proof of C.11.1. The printed
convention is not identified with this one or assigned its gap. -/
def FloerDerivativeAnalysis : Prop :=
  FloerDerivativeExistence ∧ FloerDerivativeOnModels ∧ FloerDerivativeFredholm ∧
    FloerDerivativeComparison ∧ FloerDerivativeWeakBridge

end ImplicitAtlas.Full.EL
end
