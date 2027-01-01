import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexFormulaParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Frame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.ComplexJ

/-!
# Definitions and chart/holomorphy helpers for `OperatorCompare`

Sets up chart-coordinate maps, holomorphic tangent directions, and the smooth-frame hypothesis
`SmoothFrame B`. All accesses to `B : BundleData` use named field projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

/-- Smoothness of the pullback bundle frame `B.e` on every chart source. -/
def SmoothFrame {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) : Prop :=
  letI := I.J.ac.manifold
  ∀ (a : B.A) (v : Fin (Module.finrank ℝ I.V) → ℝ),
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun z : (fibCurve g p).N =>
        (⟨fibMap g p ((fibCurve g p).ν z), B.e a z v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (B.bundle.S.chart a).source

/-- The point of `g.D.C p` under a point of the abstract normalization `(fibCurve g p).N`. -/
def point {I : Context} (g : G I) (p : g.D.P) (z : (fibCurve g p).N) : g.D.C p :=
  g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z)

/-- The image of `z : (fibCurve g p).N` in the normalizing Riemann surface `g.D.Riem p`. -/
def toRiem {I : Context} (g : G I) (p : g.D.P) (z : (fibCurve g p).N) : g.D.Riem p :=
  g.D.S.P.norm (g.D.base p) z

/-- Coordinate chart map `PlaneCoord → g.D.Riem p` induced by chart `a` of `B`. -/
def chartMap {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : g.D.Riem p :=
  toRiem g p ((B.bundle.S.chart a).symm y)

/-- Pushforward of `planeDir 0` along `chartMap B a` at `y`. -/
def chartDir {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : ℂ :=
  mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y (planeDir 0)

/-- The base map `u_p ∘ ν ∘ chart_a⁻¹ : PlaneCoord → I.X`. -/
def baseMap {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : I.X :=
  fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y))

/-- Local expression of a weighted `(0,1)`-form `η : (w.f p).H` in chart `a` and frame `B.e`. -/
def formVal {I : Context} {g : G I} (w : W g) {p : g.D.P} (B : BundleData I g p)
    (η : (w.f p).H) (a : B.A) (y : PlaneCoord) : Fin (Module.finrank ℝ I.V) → ℝ :=
  (B.e a ((B.bundle.S.chart a).symm y)).symm (w.form p η (chartMap B a y) (chartDir B a y))

/-- Local expression of a weighted vector field `ξ : (w.f p).X` in chart `a` and frame `B.e`. -/
def localFld {I : Context} {g : G I} (w : W g) {p : g.D.P} (B : BundleData I g p)
    (ξ : (w.f p).X) (a : B.A) (y : PlaneCoord) : Fin (Module.finrank ℝ I.V) → ℝ :=
  (B.e a ((B.bundle.S.chart a).symm y)).symm
    (w.fld p ξ (point g p ((B.bundle.S.chart a).symm y)))

/-- The standard `ℝ`-linear equivalence `PlaneCoord ≃L[ℝ] ℂ`. -/
def planeToComplex : PlaneCoord ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I
      invFun := fun w => ![w.re, w.im]
      map_add' := fun x y => by simp [PiLp.add_apply]; ring
      map_smul' := fun r x => by simp [PiLp.smul_apply, Complex.real_smul]; ring
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun w => by apply Complex.ext <;> simp }

lemma planeToComplex_apply (y : PlaneCoord) :
    planeToComplex y = ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := rfl

lemma planeToComplex_symm_apply (w : ℂ) :
    planeToComplex.symm w = (![w.re, w.im] : PlaneCoord) := rfl

@[simp] lemma planeToComplex_dir0 : planeToComplex (planeDir 0) = 1 := by
  simp [planeToComplex_apply, planeDir]

@[simp] lemma planeToComplex_dir1 : planeToComplex (planeDir 1) = Complex.I := by
  simp [planeToComplex_apply, planeDir]

lemma point_eq_norm_ν {I : Context} (g : G I) (p : g.D.P) (z : (fibCurve g p).N) :
    point g p z = (g.D.norm p).ν (toRiem g p z) :=
  g.D.S.P.descent (g.D.base p) z

lemma fibMap_ν_eq_u_point {I : Context} (g : G I) (p : g.D.P) (z : (fibCurve g p).N) :
    fibMap g p ((fibCurve g p).ν z) = g.u p (point g p z) := rfl

/-- Only finitely many points of `(fibCurve g p).N` map outside `g.D.reg`. -/
lemma finite_singular {I : Context} (g : G I) (p : g.D.P) :
    {z : (fibCurve g p).N | (point g p z).val ∉ g.D.reg}.Finite := by
  have hsub : {z : (fibCurve g p).N | (point g p z).val ∉ g.D.reg} ⊆
      (fibCurve g p).ν ⁻¹' (fibCurve g p).nodes := by
    intro z hz
    have hz' : ((g.D.norm p).ν (toRiem g p z)).val ∉ g.D.reg := by
      rw [← congrArg Subtype.val (point_eq_norm_ν g p z)]; exact hz
    obtain ⟨x, y, hxy, hfib⟩ := (g.D.norm p).two_lifts _ hz'
    have key : ∀ t, (g.D.norm p).ν t = (g.D.norm p).ν (toRiem g p z) →
        (fibCurve g p).ν ((g.D.S.P.norm (g.D.base p)).symm t) = (fibCurve g p).ν z := by
      intro t ht
      apply (g.D.S.P.realise (g.D.base p)).injective
      change point g p ((g.D.S.P.norm (g.D.base p)).symm t) = point g p z
      rw [point_eq_norm_ν, point_eq_norm_ν, toRiem, toRiem,
        (g.D.S.P.norm (g.D.base p)).apply_symm_apply, ht]
      rfl
    refine ⟨(g.D.S.P.norm (g.D.base p)).symm x, (g.D.S.P.norm (g.D.base p)).symm y,
      fun h => hxy ((g.D.S.P.norm (g.D.base p)).symm.injective h),
      key x ((hfib x).2 (Or.inl rfl)), key y ((hfib y).2 (Or.inr rfl))⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage' (fibCurve g p).nodes_finite fun c hc => ?_
  obtain ⟨a, b, hab, ha, hb⟩ := hc
  refine Set.Finite.subset ((Set.finite_singleton b).insert a) fun z hz => ?_
  have hz' : (fibCurve g p).ν z = c := hz
  rcases (fibCurve g p).fibre_le_two a b z (ha.trans hb.symm) (ha.trans hz'.symm) with
    h | h | h
  · exact absurd h hab
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma finite_singular_chart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    {y : PlaneCoord | y ∈ (B.bundle.S.chart a).target ∧
      (point g p ((B.bundle.S.chart a).symm y)).val ∉ g.D.reg}.Finite := by
  refine Set.Finite.of_finite_image (f := (B.bundle.S.chart a).symm) ?_ ?_
  · exact (finite_singular g p).subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
  · exact (B.bundle.S.chart a).symm.injOn.mono fun y hy => hy.1


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
