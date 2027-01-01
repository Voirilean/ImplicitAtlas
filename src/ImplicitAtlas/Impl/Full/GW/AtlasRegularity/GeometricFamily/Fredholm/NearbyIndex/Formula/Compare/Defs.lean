import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.CoreDefs

/-!
# Holomorphy and nonvanishing of normalized chart maps

Proves smoothness and holomorphy of `chartMap B a`, the Cauchy–Riemann identity
`chartMap_mfderiv_j`, and `chartDir_ne_zero`.
All accesses to `B : BundleData` use named field projections only.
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

/-- The complexified inverse chart `w ↦ chartMap B a (planeToComplex.symm w)` is holomorphic. -/
lemma chartMap_holo {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => chartMap B a (planeToComplex.symm w))
      {w : ℂ | planeToComplex.symm w ∈ (B.bundle.S.chart a).target} :=
  (g.D.S.P.norm (g.D.base p)).contMDiff.comp_contMDiffOn (B.chart_holo a).2.2

/-- Real smoothness of `(B.bundle.S.chart a).symm` on `(B.bundle.S.chart a).target`. -/
lemma chartSymm_contMDiffOn {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (B.bundle.S.chart a).symm (B.bundle.S.chart a).target := by
  intro y hy
  set U : Set ℂ := {w : ℂ | planeToComplex.symm w ∈ (B.bundle.S.chart a).target}
  have hU : IsOpen U := (B.bundle.S.isOpen_target a).preimage planeToComplex.symm.continuous
  have hwU : planeToComplex y ∈ U := by
    show planeToComplex.symm (planeToComplex y) ∈ (B.bundle.S.chart a).target
    rwa [planeToComplex.symm_apply_apply]
  have hhol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => (B.bundle.S.chart a).symm (planeToComplex.symm w)) (planeToComplex y) :=
    (B.chart_holo a).2.2.contMDiffAt (hU.mem_nhds hwU)
  have hreal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ => (B.bundle.S.chart a).symm (planeToComplex.symm w)) (planeToComplex y) := by
    rw [contMDiffAt_iff] at hhol ⊢
    refine ⟨hhol.1, ?_⟩
    have h3 : ContDiffAt ℂ ω _ _ := hhol.2.contDiffAt (by simp)
    exact ((h3.restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  have hcomp := hreal.comp y planeToComplex.contDiff.contDiffAt.contMDiffAt
  have heq : ((fun w : ℂ => (B.bundle.S.chart a).symm (planeToComplex.symm w)) ∘
      ⇑planeToComplex) = (B.bundle.S.chart a).symm := by
    funext u; simp
  rw [heq] at hcomp
  exact hcomp.contMDiffWithinAt

/-- Real smoothness of `chartMap B a` on `(B.bundle.S.chart a).target`. -/
lemma chartMap_contMDiffOn {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (chartMap B a) (B.bundle.S.chart a).target :=
  (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).contMDiff).comp_contMDiffOn
    (chartSymm_contMDiffOn B a)

/-- Complex linearity of `mfderiv (chartMap B a) y`:
`d(chartMap)(planeDir 1) = j (d(chartMap)(planeDir 0))`. -/
lemma chartMap_mfderiv_j {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y (planeDir 1) =
      (g.D.norm p).surface.j (chartMap B a y) (chartDir B a y) := by
  set f : ℂ → g.D.Riem p := fun w => chartMap B a (planeToComplex.symm w)
  set U : Set ℂ := {w : ℂ | planeToComplex.symm w ∈ (B.bundle.S.chart a).target}
  have hU : IsOpen U := (B.bundle.S.isOpen_target a).preimage planeToComplex.symm.continuous
  have hwU : planeToComplex y ∈ U := by
    show planeToComplex.symm (planeToComplex y) ∈ (B.bundle.S.chart a).target
    rwa [planeToComplex.symm_apply_apply]
  have hf_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (planeToComplex y) :=
    (chartMap_holo B a).contMDiffAt (hU.mem_nhds hwU)
  have hf_cdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (planeToComplex y) :=
    hf_hol.mdifferentiableAt (by simp)
  have hcm_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (chartMap B a)
      (planeToComplex.symm (planeToComplex y)) := by
    rw [planeToComplex.symm_apply_apply]
    exact (chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)
  have hf_rdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (planeToComplex y) :=
    (hcm_at.comp (planeToComplex y) planeToComplex.symm.contDiff.contDiffAt.contMDiffAt).mdifferentiableAt
      (by simp)
  have hp_diff : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (⇑planeToComplex) y :=
    planeToComplex.differentiableAt.mdifferentiableAt
  have hchain : ∀ v : PlaneCoord,
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (planeToComplex y) (planeToComplex v) := by
    intro v
    have heq : chartMap B a = f ∘ ⇑planeToComplex := by funext u; simp [f]
    rw [heq, mfderiv_comp y hf_rdiff hp_diff]
    simp [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hreal_eq_complex : ∀ z : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (planeToComplex y) z =
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (planeToComplex y) z := by
    intro z
    have h1 := hf_cdiff.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (planeToComplex y)
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (planeToComplex y)).restrictScalars ℝ) :=
      ⟨h1.1, h1.2.restrictScalars ℝ⟩
    simpa using congrArg (fun L => L z) h2.mfderiv
  rw [hchain (planeDir 1), chartDir, hchain (planeDir 0),
    planeToComplex_dir1, planeToComplex_dir0, hreal_eq_complex, hreal_eq_complex]
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (planeToComplex y)
  have hI : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
  have hL : L Complex.I = Complex.I * L 1 := by
    conv_lhs => rw [hI]
    rw [map_smul, smul_eq_mul]
  simpa [NormalizingSurface.j, L] using hL

/-- `mfderiv (chartMap B a) y` is injective (hence `chartDir B a y ≠ 0`). -/
lemma chartDir_ne_zero {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) :
    chartDir B a y ≠ 0 := by
  let ginv : g.D.Riem p → PlaneCoord :=
    fun r => B.bundle.S.chart a ((g.D.S.P.norm (g.D.base p)).symm r)
  have hmem : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy
  have hch_real : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a)
      ((B.bundle.S.chart a).symm y) := by
    have hhol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : (fibCurve g p).N => planeToComplex (B.bundle.S.chart a z))
        ((B.bundle.S.chart a).symm y) :=
      (B.chart_holo a).2.1.contMDiffAt ((B.chart_holo a).1.mem_nhds hmem)
    have hreal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : (fibCurve g p).N => planeToComplex (B.bundle.S.chart a z))
        ((B.bundle.S.chart a).symm y) := by
      rw [contMDiffAt_iff] at hhol ⊢
      refine ⟨hhol.1, ?_⟩
      have h3 : ContDiffAt ℂ ω _ _ := hhol.2.contDiffAt (by simp)
      exact ((h3.restrict_scalars ℝ).of_le le_top).contDiffWithinAt
    have hcomp := planeToComplex.symm.contDiff.contDiffAt.contMDiffAt.comp
      ((B.bundle.S.chart a).symm y) hreal
    have heq : (⇑planeToComplex.symm ∘
        fun z => planeToComplex (B.bundle.S.chart a z)) = B.bundle.S.chart a := by
      funext z; simp
    rwa [heq] at hcomp
  have hginv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ginv (chartMap B a y) := by
    have hns : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g.D.S.P.norm (g.D.base p)).symm (chartMap B a y) :=
      (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).symm.contMDiff).contMDiffAt
    have hch_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a)
        ((g.D.S.P.norm (g.D.base p)).symm (chartMap B a y)) := by
      simpa [chartMap, toRiem] using hch_real
    exact (hch_at.comp (chartMap B a y) hns).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y :=
    ((chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hcomp_id : (ginv ∘ chartMap B a) =ᶠ[𝓝 y] id := by
    filter_upwards [(B.bundle.S.isOpen_target a).mem_nhds hy] with u hu
    simp [ginv, chartMap, toRiem, (B.bundle.S.chart a).right_inv hu]
  have hder := mfderiv_comp y hginv hf
  rw [hcomp_id.mfderiv_eq, mfderiv_id] at hder
  intro h0
  have h1 : planeDir 0 = 0 := by
    have h := congrArg (fun L => L (planeDir 0)) hder
    change planeDir 0 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ginv (chartMap B a y) (chartDir B a y) at h
    rw [h0, map_zero] at h
    exact h
  have h2 : (planeDir 0) 0 = (0 : PlaneCoord) 0 := congrArg (fun v : PlaneCoord => v 0) h1
  simp [planeDir] at h2

/-- Chartwise frame transition identity on `B.bundle.S.overlap a b`. -/
lemma e_trans_chart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (a b : B.A) {y : PlaneCoord} (hy : y ∈ B.bundle.S.overlap a b) (v : I.R) :
    (B.e b ((B.bundle.S.chart b).symm (B.bundle.S.change a b y))
      ((B.bundle.T.trans a b ((B.bundle.S.chart a).symm y)).mulVec v) : I.V) =
    (B.e a ((B.bundle.S.chart a).symm y) v : I.V) := by
  have hza : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy.1
  have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hy.2
  have hsymm : (B.bundle.S.chart b).symm (B.bundle.S.change a b y) = (B.bundle.S.chart a).symm y :=
    (B.bundle.S.chart b).left_inv hzb
  have hcongr : ∀ (z₁ z₂ : (fibCurve g p).N) (w : I.R), z₁ = z₂ →
      (B.e b z₁ w : I.V) = (B.e b z₂ w : I.V) := by
    rintro z₁ _ w rfl; rfl
  exact (hcongr _ _ _ hsymm).trans (B.e_trans a b _ hza hzb v)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
