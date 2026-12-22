import ImplicitAtlas.Specs.Full.EL.FloerEnds

/-!
The pointwise, unthickened operator in Pardon C.5.1 and C.13.2.
Coordinates are (time in turns, axial distance). Spatial derivatives of the
connection always hold the axial parameter fixed.
-/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

namespace FloerCylinderInput

variable (F : FloerCylinderInput)

/-- The metric at axial parameter s. -/
def floerMetric (s : ℝ) (x : F.target.M) (v w : TangentSpace F.target.I x) : ℝ :=
  F.target.σ.omega x v ((F.path.J s).endo x w)

theorem floerMetric_pos (s : ℝ) (x : F.target.M) (v : TangentSpace F.target.I x)
    (hv : v ≠ 0) : 0 < F.floerMetric s x v v :=
  (F.path.compatible s).1 x v hv

theorem floerMetric_symm (s : ℝ) (x : F.target.M) (v w : TangentSpace F.target.I x) :
    F.floerMetric s x v w = F.floerMetric s x w v := by
  unfold floerMetric
  rw [← (F.path.compatible s).2 x v ((F.path.J s).endo x w),
    (F.path.J s).sq, map_neg, F.target.σ.skew x w]

abbrev localChart (a : F.target.M) := extChartAt F.target.I a

/-- Pull tangent vectors back from coordinates. -/
def fromCoords (a : F.target.M) (y : F.target.E) :
    F.target.E →L[ℝ] TangentSpace F.target.I ((F.localChart a).symm y) :=
  mfderiv 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm y

def toCoords (a x : F.target.M) : TangentSpace F.target.I x →L[ℝ] F.target.E :=
  mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart a) x

def metricAt (s : ℝ) (a : F.target.M) (y v w : F.target.E) : ℝ :=
  F.floerMetric s ((F.localChart a).symm y) (F.fromCoords a y v) (F.fromCoords a y w)

def complexAt (s : ℝ) (a : F.target.M) (y : F.target.E) : F.target.E →L[ℝ] F.target.E :=
  let x := (F.localChart a).symm y
  (F.toCoords a x).comp (((F.path.J s).endo x).comp (F.fromCoords a y))

/-- The field is computed using the symplectic form and the spatial
differential of the actual Hamiltonian, with time held fixed. -/
def fieldAt (z : ℝ × ℝ) (a : F.target.M) (y : F.target.E) : F.target.E :=
  let x := (F.localChart a).symm y
  F.toCoords a x (hamiltonianField F.target.σ (fun m => F.path.H z.2 m z.1) x)

abbrev Symbols := ℝ → F.target.M → F.target.E →
  F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E

def SmoothSymbols (G : F.Symbols) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => G p.1 a p.2)
    (Set.univ ×ˢ (F.localChart a).target)

/-- Christoffel transformation, including the Hessian term. -/
def ChangesCoordinates (G : F.Symbols) : Prop :=
  ∀ s a b y, y ∈ (F.localChart a).target → (F.localChart a).symm y ∈ (F.localChart b).source →
    let f := (F.localChart b) ∘ (F.localChart a).symm
    let A := fderiv ℝ f y
    ∀ v w, A (G s a y v w) = fderiv ℝ (fderiv ℝ f) y v w + G s b (f y) (A v) (A w)

end FloerCylinderInput

/-- Levi-Civita on every chart. All conditions are local on the actual
coordinate domain. No specification is imposed on values outside it. -/
structure FloerConnectionData (F : FloerCylinderInput) where
  lc : F.Symbols
  smooth : F.SmoothSymbols lc
  changes : F.ChangesCoordinates lc
  symmetric : ∀ s a y, y ∈ (F.localChart a).target → ∀ v w, lc s a y v w = lc s a y w v
  metric : ∀ s a y, y ∈ (F.localChart a).target → ∀ u v w,
    fderiv ℝ (fun z => F.metricAt s a z v w) y u =
      F.metricAt s a y (lc s a y u v) w + F.metricAt s a y v (lc s a y u w)

namespace FloerConnectionData

variable {F : FloerCylinderInput} (C : FloerConnectionData F)

/-- Spatial Christoffel symbols of the J-linear connection of p. 193. -/
def corrected : F.Symbols := fun s a y =>
  let J := F.complexAt s a y
  let A := C.lc s a y
  let dJ := fderiv ℝ (F.complexAt s a) y
  (1 / 2 : ℝ) • (A - ((J.postcomp F.target.E).comp
    (dJ + (J.precomp F.target.E).comp A)))

theorem corrected_apply (s : ℝ) (a : F.target.M) (y v w : F.target.E) :
    C.corrected s a y v w =
      (1 / 2 : ℝ) • (C.lc s a y v w - F.complexAt s a y
        (fderiv ℝ (F.complexAt s a) y v w + C.lc s a y v (F.complexAt s a y w))) := rfl

/-- The derivative slot is dY(v). The second Levi-Civita term uses the
product rule on JY, so only the zeroth-order part is corrected. -/
theorem covariant_formula (s : ℝ) (a : F.target.M) (y v w dw : F.target.E)
    (sq : ∀ e, F.complexAt s a y (F.complexAt s a y e) = -e) :
    dw + C.corrected s a y v w =
      (1 / 2 : ℝ) • ((dw + C.lc s a y v w) - F.complexAt s a y
        (fderiv ℝ (F.complexAt s a) y v w + F.complexAt s a y dw +
          C.lc s a y v (F.complexAt s a y w))) := by
  simp only [corrected_apply, map_add, sq]
  module

/-- The two hypotheses are the pointwise complex identity and its differential.
Existence of such chart identities is stated on the original geometry below. -/
theorem covariant_complex (s : ℝ) (a : F.target.M) (y v w dw : F.target.E)
    (sq : ∀ e, F.complexAt s a y (F.complexAt s a y e) = -e)
    (diff : fderiv ℝ (F.complexAt s a) y v (F.complexAt s a y w) =
      -F.complexAt s a y (fderiv ℝ (F.complexAt s a) y v w)) :
    fderiv ℝ (F.complexAt s a) y v w + F.complexAt s a y dw +
        C.corrected s a y v (F.complexAt s a y w) =
      F.complexAt s a y (dw + C.corrected s a y v w) := by
  simp only [corrected_apply, diff, map_add, map_sub, map_smul, sq, map_neg]
  module

/-- In coordinate vector fields the bracket vanishes. -/
def torsion (s : ℝ) (a : F.target.M) (y : F.target.E) :=
  C.corrected s a y - (C.corrected s a y).flip

theorem torsion_apply (s : ℝ) (a : F.target.M) (y v w : F.target.E) :
    C.torsion s a y v w = C.corrected s a y v w - C.corrected s a y w v := rfl

theorem torsion_skew (s : ℝ) (a : F.target.M) (y v w : F.target.E) :
    C.torsion s a y v w = -C.torsion s a y w v := by
  rw [torsion_apply, torsion_apply, neg_sub]

/-- The torsion term interchanges the two arguments even at a non-solution. -/
theorem exchange (s : ℝ) (a : F.target.M) (y v w dw : F.target.E) :
    dw + C.corrected s a y v w + C.torsion s a y w v =
      dw + C.corrected s a y w v := by
  rw [torsion_apply]
  abel

end FloerConnectionData

/-- j(∂s) = ∂t in (t,s) coordinates. -/
def cylinderRotation : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem cylinderRotation_sq (v : ℝ × ℝ) : cylinderRotation (cylinderRotation v) = -v := rfl

inductive FloerHamiltonianConvention
  | printed
  | trajectory

def FloerHamiltonianConvention.coeff : FloerHamiltonianConvention → ℝ
  | .printed => 2
  | .trajectory => -1

variable {F : FloerCylinderInput}

/-- Coordinates of the actual (periodically lifted) map. -/
def FloerCylinderInput.localMap (F : FloerCylinderInput) (a : F.target.M) (z : ℝ × ℝ) :=
  F.localChart a (F.map.u (z.1, z.2))

/-- Projection to (0,1) of a real cotangent tensor. -/
def cylinderProject {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (L : (ℝ × ℝ) →L[ℝ] E) : (ℝ × ℝ) →L[ℝ] E :=
  (1 / 2 : ℝ) • (L + J.comp (L.comp cylinderRotation))

theorem cylinderProject_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (L : (ℝ × ℝ) →L[ℝ] E) (v : ℝ × ℝ) :
    cylinderProject J L v = antilinearPart cylinderRotation J L v := rfl

theorem cylinderProject_type {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (sq : ∀ w, J (J w) = -w) (L : (ℝ × ℝ) →L[ℝ] E) :
    IsAntilinear cylinderRotation J (cylinderProject J L) :=
  isAntilinear_antilinearPart J.toLinearMap sq L
    (fun v => by rw [cylinderRotation_sq, map_neg])

/-- Unprojected (C.5.4–5). du and dξ are coordinate first derivatives,
so these slots can also be filled by weak representatives. -/
def floerPrincipalTensor (C : FloerConnectionData F) (mode : FloerHamiltonianConvention)
    (a : F.target.M) (z : ℝ × ℝ) (y ξ : F.target.E)
    (du dξ : (ℝ × ℝ) →L[ℝ] F.target.E) : (ℝ × ℝ) →L[ℝ] F.target.E :=
  let A := C.corrected z.2 a y
  let gradX := fderiv ℝ (F.fieldAt z a) y ξ + A ξ (F.fieldAt z a y)
  dξ + (A.flip ξ).comp du + (C.torsion z.2 a y ξ).comp du +
    mode.coeff • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight gradX

/-- No thickening terms. Evaluate at the actual point of the cylinder map. -/
def floerPrincipalValue (C : FloerConnectionData F) (mode : FloerHamiltonianConvention)
    (a : F.target.M) (z : ℝ × ℝ) (ξ : F.target.E)
    (du dξ : (ℝ × ℝ) →L[ℝ] F.target.E) : (ℝ × ℝ) →L[ℝ] F.target.E :=
  let y := F.localMap a z
  cylinderProject (F.complexAt z.2 a y) (floerPrincipalTensor C mode a z y ξ du dξ)

/-- Coordinate form of the nonlinear unthickened residual. -/
def floerJetResidual (F : FloerCylinderInput) (mode : FloerHamiltonianConvention)
    (a : F.target.M) (z : ℝ × ℝ) (y : F.target.E)
    (D : (ℝ × ℝ) →L[ℝ] F.target.E) : (ℝ × ℝ) →L[ℝ] F.target.E :=
  cylinderProject (F.complexAt z.2 a y)
    (D + mode.coeff • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (F.fieldAt z a y))

theorem floerJetResidual_printed (a : F.target.M) (z : ℝ × ℝ)
    (y : F.target.E) (D : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerJetResidual F .printed a z y D v =
      floerResidual cylinderRotation (F.complexAt z.2 a y) D (fun _ => 0)
        Prod.fst (F.fieldAt z a y) v := by
  simp only [floerJetResidual, cylinderProject_apply, floerResidual, antilinearPart,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul,
    add_zero, FloerHamiltonianConvention.coeff]
  rfl

/-- Twice the axial component, as used in the proof on p. 188. -/
theorem floerJetResidual_trajectory (a : F.target.M) (z : ℝ × ℝ)
    (y : F.target.E) (D : (ℝ × ℝ) →L[ℝ] F.target.E) :
    (2 : ℝ) • floerJetResidual F .trajectory a z y D (0,1) =
      D (0,1) + F.complexAt z.2 a y (D (1,0) - F.fieldAt z a y) := by
  have h : cylinderRotation (0,1) = (1,0) := by
    change ((1 : ℝ), -(0 : ℝ)) = (1,0)
    rw [neg_zero]
  simp only [floerJetResidual, cylinderProject_apply, antilinearPart, h,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    FloerHamiltonianConvention.coeff, smul_smul, mul_zero, mul_one, zero_smul,
    add_zero, neg_smul, one_smul, ← sub_eq_add_neg]
  norm_num [sub_eq_add_neg]

/-- The full coordinate derivative, without assuming the base map solves the equation. -/
theorem floerPrincipalTensor_apply (C : FloerConnectionData F)
    (mode : FloerHamiltonianConvention) (a : F.target.M) (z : ℝ × ℝ)
    (y ξ : F.target.E) (D dD : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalTensor C mode a z y ξ D dD v =
      (dD v + mode.coeff • (v.1 • fderiv ℝ (F.fieldAt z a) y ξ)) +
      C.corrected z.2 a y ξ (D v + mode.coeff • (v.1 • F.fieldAt z a y)) := by
  change dD v + C.corrected z.2 a y (D v) ξ + C.torsion z.2 a y ξ (D v) +
    mode.coeff • (v.1 • (fderiv ℝ (F.fieldAt z a) y ξ +
      C.corrected z.2 a y ξ (F.fieldAt z a y))) = _
  rw [C.exchange]
  simp only [smul_add, map_add, map_smul]
  abel

namespace FloerConnectionData

variable (C : FloerConnectionData F)

/-- The ordinary derivative of J along a chart direction, in the
coordinate form of the identity ∇J = 0. -/
def PreservesJ (s : ℝ) (a : F.target.M) (y : F.target.E) : Prop :=
  ∀ v w, fderiv ℝ (F.complexAt s a) y v w + C.corrected s a y v (F.complexAt s a y w) =
      F.complexAt s a y (C.corrected s a y v w)

theorem preservesJ_of_identities (s : ℝ) (a : F.target.M) (y : F.target.E)
    (sq : ∀ e, F.complexAt s a y (F.complexAt s a y e) = -e)
    (diff : ∀ v w, fderiv ℝ (F.complexAt s a) y v (F.complexAt s a y w) =
      -F.complexAt s a y (fderiv ℝ (F.complexAt s a) y v w)) :
    C.PreservesJ s a y := by
  intro v w
  simpa only [map_zero, add_zero, zero_add] using
    C.covariant_complex s a y v w 0 sq (diff v w)

/-- Differentiate a path of first jets in a fixed chart, including
the connection term on the output. This check works away from the zero
set of the equation. -/
theorem jet_derivative (mode : FloerHamiltonianConvention) (a : F.target.M)
    (z : ℝ × ℝ) (Y : ℝ → F.target.E) (D : ℝ → (ℝ × ℝ) →L[ℝ] F.target.E)
    (ξ : F.target.E) (dD : (ℝ × ℝ) →L[ℝ] F.target.E)
    (hY : HasDerivAt Y ξ 0) (hD : HasDerivAt D dD 0)
    (hJ : DifferentiableAt ℝ (F.complexAt z.2 a) (Y 0))
    (hX : DifferentiableAt ℝ (F.fieldAt z a) (Y 0))
    (h : C.PreservesJ z.2 a (Y 0)) (v : ℝ × ℝ) :
    HasDerivAt (fun r => floerJetResidual F mode a z (Y r) (D r) v)
      (cylinderProject (F.complexAt z.2 a (Y 0))
        (floerPrincipalTensor C mode a z (Y 0) ξ (D 0) dD) v -
        C.corrected z.2 a (Y 0) ξ (floerJetResidual F mode a z (Y 0) (D 0) v)) 0 := by
  let W := fun (w : ℝ × ℝ) r => D r w + mode.coeff • (w.1 • F.fieldAt z a (Y r))
  have hW : ∀ w : ℝ × ℝ, HasDerivAt (W w)
      (dD w + mode.coeff • (w.1 • fderiv ℝ (F.fieldAt z a) (Y 0) ξ)) 0 := by
    intro w
    have hd : HasDerivAt (fun r => D r w) (dD w) 0 := by
      simpa only [map_zero, add_zero] using hD.clm_apply (hasDerivAt_const (0 : ℝ) w)
    exact hd.add (((hX.hasFDerivAt.comp_hasDerivAt 0 hY).const_smul w.1).const_smul mode.coeff)
  have hj := hJ.hasFDerivAt.comp_hasDerivAt 0 hY
  refine (((hW v).add (hj.clm_apply (hW (cylinderRotation v)))).const_smul (1 / 2 : ℝ)).congr_deriv ?_
  have hh := h ξ (W (cylinderRotation v) 0)
  rw [cylinderProject_apply, floerJetResidual, cylinderProject_apply]
  simp only [antilinearPart, floerPrincipalTensor_apply, Function.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  change _ = (1 / 2 : ℝ) • ((dD v + mode.coeff • (v.1 • fderiv ℝ (F.fieldAt z a) (Y 0) ξ)) +
     C.corrected z.2 a (Y 0) ξ (W v 0) + F.complexAt z.2 a (Y 0)
     ((dD (cylinderRotation v) + mode.coeff • ((cylinderRotation v).1 •
       fderiv ℝ (F.fieldAt z a) (Y 0) ξ)) +
       C.corrected z.2 a (Y 0) ξ (W (cylinderRotation v) 0))) -
     C.corrected z.2 a (Y 0) ξ ((1 / 2 : ℝ) • (W v 0 +
        F.complexAt z.2 a (Y 0) (W (cylinderRotation v) 0)))
  rw [map_add (F.complexAt z.2 a (Y 0)) _ (C.corrected z.2 a (Y 0) ξ (W (cylinderRotation v) 0)),
    ← hh, map_smul (C.corrected z.2 a (Y 0) ξ), map_add (C.corrected z.2 a (Y 0) ξ) (W v 0) (F.complexAt z.2 a (Y 0) (W (cylinderRotation v) 0)),
    ← smul_sub]
  apply congrArg (fun e : F.target.E => (1 / 2 : ℝ) • e)
  abel

end FloerConnectionData

/-- Local validity of the canonical connection, with uniqueness of the
Levi-Civita coefficients on their actual domains. -/
def FloerConnectionLegality (F : FloerCylinderInput) : Prop :=
  Nonempty (FloerConnectionData F) ∧
  (∀ C C' : FloerConnectionData F, ∀ s a y, y ∈ (F.localChart a).target →
    C.lc s a y = C'.lc s a y) ∧
  (∀ C : FloerConnectionData F, F.SmoothSymbols C.corrected ∧
    F.ChangesCoordinates C.corrected ∧
    ∀ (z : ℝ × ℝ) a y, y ∈ (F.localChart a).target →
      DifferentiableAt ℝ (F.fieldAt z a) y ∧ DifferentiableAt ℝ (F.complexAt z.2 a) y ∧
      (∀ w, F.complexAt z.2 a y (F.complexAt z.2 a y w) = -w) ∧
      C.PreservesJ z.2 a y)

/-- The local C² first variation of an actual cylinder representative.
r varies the map, not its domain, Hamiltonian or almost complex structure.
The derivative of the residual in coordinates must be corrected by the
target connection. The resulting covariant derivative is the projected
tensor even for a nonzero residual. -/
def FloerVariationCorrespondence (F : FloerCylinderInput) : Prop :=
  ∀ (C : FloerConnectionData F) (mode : FloerHamiltonianConvention)
    (a : F.target.M) (z : ℝ × ℝ), F.map.u (z.1, z.2) ∈ (F.localChart a).source →
    ∀ U : ℝ → ℝ × ℝ → F.target.E,
      ContDiffAt ℝ 2 (Function.uncurry U) (0,z) →
      U 0 =ᶠ[𝓝 z] F.localMap a →
      let Y := fun w => deriv (fun r => U r w) 0
      let R := fun r => floerJetResidual F mode a z (U r z) (fderiv ℝ (U r) z)
      ∀ v, HasDerivAt (fun r => R r v)
        (floerPrincipalValue C mode a z (Y z) (fderiv ℝ (F.localMap a) z) (fderiv ℝ Y z) v -
         C.corrected z.2 a (F.localMap a z) (Y z) (R 0 v)) 0

/-- Pointwise geometric obligations for (C.13.4). Banach realizations
and the Fredholm assertion are separate analytic statements. -/
def FloerConnectionAnalysis : Prop :=
  ∀ F : FloerCylinderInput, FloerConnectionLegality F ∧ FloerVariationCorrespondence F

end ImplicitAtlas.Full.EL
end
