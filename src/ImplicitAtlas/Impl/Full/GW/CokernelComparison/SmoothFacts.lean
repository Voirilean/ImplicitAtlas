import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.SourceInclusion
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetTransition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarOp

/-!
# Basic smoothness and Sobolev properties for `CokernelComparison`

Proves cover-independence of `SmoothDirection` and `SmoothForm`, inclusion of smooth sections into
`SobolevDirection`/`SobolevForm` for any admissible exponents, and vanishing of sections with zero
Sobolev norm.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem admissible_isSobolevExponent {k : ℕ} {p : ℝ} (hadm : AdmissibleExponents k p) :
    IsSobolevExponent (ENNReal.ofReal p) :=
  ⟨ENNReal.one_lt_ofReal.2 hadm.2.1, ENNReal.ofReal_lt_top⟩

theorem admissible_pointwise {k : ℕ} {p : ℝ} (hadm : AdmissibleExponents k p) :
    ChartSobolevPointwiseCondition k 0 (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hadm.2.1
  show (2 : ℝ) < ((k : ℝ) - ((0 : ℕ) : ℝ)) * (ENNReal.ofReal p).toReal
  rw [ENNReal.toReal_ofReal hp0.le, Nat.cast_zero, sub_zero]
  exact hadm.2.2

theorem core_relCompact_chartDomain (H : Cover a) (i : Fin H.count) :
    IsChartRelCompact (H.core i) (chartDomain H i) :=
  ⟨(H.compact i).1, fun y hy => ⟨(H.compact i).2 hy, H.fits i y hy⟩⟩

/-- Smooth directions are `C^∞` on `chartDomain H i` for every cover `H`. -/
theorem smoothDirection_contDiffOn {v : Directions a} (hv : SmoothDirection a v)
    (H : Cover a) (i : Fin H.count) (j : Fin H.dim) :
    ContDiffOn ℝ ∞ (H.source v i j) (chartDomain H i) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨H₀, hH₀⟩ := hv
  have hsmooth_u : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  intro y hy
  have hy_tgt : y ∈ (H.coord i).target := hy.1
  have hy_src : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source := hy.2
  set z := (H.coord i).symm y
  obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H₀.covers z
  have hfit₀ : a.u (a.domain.curve.ν z) ∈ (chartAt V (H₀.center i₀)).source := by
    have h := H₀.fits i₀ (H₀.coord i₀ z) (subset_closure hz_core₀)
    rwa [(H₀.coord i₀).left_inv hz_src₀] at h
  let φ : PlaneCoord → PlaneCoord := fun y' => H₀.coord i₀ ((H.coord i).symm y')
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H₀.coord i₀) z :=
      (H₀.smooth i₀).contMDiffAt ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  let g : PlaneCoord → V := fun y' =>
    chartAt V (H₀.center i₀) (a.u (a.domain.curve.ν ((H.coord i).symm y')))
  have hg_cd : ContDiffAt ℝ ∞ g y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) z := hsmooth_u.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H₀.center i₀)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (H := V) (x := H₀.center i₀)).contMDiffAt
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  let T : V → V := (chartAt V (H.center i)) ∘ (chartAt V (H₀.center i₀)).symm
  have hA_cd : ContDiffAt ℝ ∞ (fun y' => fderiv ℝ T (g y')) y :=
    (chartTrans_contDiffAt hfit₀ hy_src).fderiv_right le_rfl |>.comp y hg_cd
  let w : PlaneCoord → V := fun y' =>
    H₀.frame.symm (fun j₀ => H₀.source v i₀ j₀ (φ y'))
  have hw_cd : ContDiffAt ℝ ∞ w y := by
    have hpi : ContDiffAt ℝ ∞ (fun y' j₀ => H₀.source v i₀ j₀ (φ y')) y :=
      contDiffAt_pi.2 fun j₀ =>
        ((hH₀ i₀ j₀).contDiffAt ((H₀.isOpen i₀).mem_nhds hz_core₀)).comp y hφ_cd
    exact H₀.frame.symm.contDiff.contDiffAt.comp y hpi
  have hprod_cd : ContDiffAt ℝ ∞ (fun y' => H.frame (fderiv ℝ T (g y') (w y')) j) y :=
    (contDiffAt_pi.1 (H.frame.contDiff.contDiffAt.comp y (hA_cd.clm_apply hw_cd))) j
  have hev : (fun y' => H.source v i j y') =ᶠ[𝓝 y]
      (fun y' => H.frame (fderiv ℝ T (g y') (w y')) j) := by
    have hmem1 : {y' | (H.coord i).symm y' ∈ (H₀.coord i₀).source} ∈ 𝓝 y :=
      ((H.coord i).continuousOn_symm.continuousAt
        ((H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
        ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    have hmem2 : {y' | a.u (a.domain.curve.ν ((H.coord i).symm y')) ∈
        (chartAt V (H₀.center i₀)).source} ∈ 𝓝 y :=
      (hsmooth_u.continuous.continuousAt.comp
        ((H.coord i).continuousOn_symm.continuousAt
          ((H.coord i).open_target.mem_nhds hy_tgt))).preimage_mem_nhds
        ((chartAt V (H₀.center i₀)).open_source.mem_nhds hfit₀)
    filter_upwards [(isOpen_chartDomain H i).mem_nhds hy, hmem1, hmem2] with y' hy'D hy'src₀ hy'fit₀
    have htr := mfderiv_chartAt_eq_fderiv_trans hy'fit₀ hy'D.2 (v (a.domain.curve.ν ((H.coord i).symm y')))
    have hw_eq : w y' = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H₀.center i₀))
        (a.u (a.domain.curve.ν ((H.coord i).symm y'))) (v (a.domain.curve.ν ((H.coord i).symm y'))) := by
      dsimp only [w, Cover.source, Cover.components, φ]
      rw [(H₀.coord i₀).left_inv hy'src₀]
      exact H₀.frame.symm_apply_apply _
    dsimp only [Cover.source, Cover.components]
    rw [hw_eq, ← htr]
  exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every smooth direction lies in `SobolevDirection H k p` for every cover `H` and `1 < p`. -/
theorem smoothDirection_sobolev {v : Directions a} (hv : SmoothDirection a v)
    (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    SobolevDirection H k p v := fun i j =>
  isChartSobolev_of_contDiffOn (isOpen_chartDomain H i) (H.isOpen i)
    (core_relCompact_chartDomain H i) ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
    ((smoothDirection_contDiffOn hv H i j).of_le (by exact_mod_cast le_top))

/-- Smooth forms are `C^∞` on `chartDomain H i` for every cover `H`. -/
theorem smoothForm_contDiffOn {η : NormalizedSections J a.domain a.u} (hη : SmoothForm a η)
    (H : Cover a) (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) :
    ContDiffOn ℝ ∞ (H.target η l i j) (chartDomain H i) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨hform, H₀, hH₀⟩ := hη
  intro y hy
  set z := (H.coord i).symm y
  obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H₀.covers z
  have hy_ov : y ∈ overlapDomain H₀ H i₀ i := ⟨hy.1, hz_src₀, hz_core₀, hy.2⟩
  let φ : PlaneCoord → PlaneCoord := fun y' => H₀.coord i₀ ((H.coord i).symm y')
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H₀.coord i₀) z :=
      (H₀.smooth i₀).contMDiffAt ((H₀.coord i₀).open_source.mem_nhds hz_src₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  have hsum_cd : ContDiffAt ℝ ∞ (fun y' =>
      ∑ q : Fin 2 × Fin H₀.dim,
        targetTransMatrix H₀ H i₀ i y' (l, j) q * H₀.target η q.1 i₀ q.2 (φ y')) y :=
    ContDiffAt.sum fun q _ =>
      ((targetTransMatrix_contDiffOn H₀ H i₀ i (l, j) q).contDiffAt
        ((isOpen_overlapDomain H₀ H i₀ i).mem_nhds hy_ov)).mul
        (ContDiffAt.comp (g := H₀.target η q.1 i₀ q.2) y
          ((hH₀ q.1 i₀ q.2).contDiffAt ((H₀.isOpen i₀).mem_nhds hz_core₀)) hφ_cd)
  have hev : (fun y' => H.target η l i j y') =ᶠ[𝓝 y]
      (fun y' => ∑ q : Fin 2 × Fin H₀.dim,
        targetTransMatrix H₀ H i₀ i y' (l, j) q * H₀.target η q.1 i₀ q.2 (φ y')) := by
    filter_upwards [(isOpen_overlapDomain H₀ H i₀ i).mem_nhds hy_ov] with y' hy'
    exact target_eq_mulVec H₀ H i₀ i (fun z' => (hform z').1) hy' l j
  exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every smooth form lies in `SobolevForm H k p` for every cover `H` and `1 < p`. -/
theorem smoothForm_sobolev {η : NormalizedSections J a.domain a.u} (hη : SmoothForm a η)
    (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p) :
    SobolevForm H k p η :=
  ⟨hη.1, fun l i j =>
    (isChartSobolev_of_contDiffOn (isOpen_chartDomain H i) (H.isOpen i)
      (core_relCompact_chartDomain H i) ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
      ((smoothForm_contDiffOn hη H l i j).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((k - 1 : ℕ) : ℕ∞) ≤ ⊤)))).1⟩

theorem smoothDirection_zero (H : Cover a) : SmoothDirection a 0 :=
  ⟨H, fun i j => by rw [show H.source (0 : Directions a) i j = fun _ => 0 from funext (components_zero H i j)]; exact contDiffOn_const⟩

theorem smoothDirection_add (H : Cover a) {v w : Directions a}
    (hv : SmoothDirection a v) (hw : SmoothDirection a w) : SmoothDirection a (v + w) :=
  ⟨H, fun i j => by
    rw [show H.source (v + w) i j = fun y => H.source v i j y + H.source w i j y from funext (components_add H _ _ i j)]
    exact ((smoothDirection_contDiffOn hv H i j).add (smoothDirection_contDiffOn hw H i j)).mono
      (subset_closure.trans (core_relCompact_chartDomain H i).2)⟩

theorem smoothDirection_smul (H : Cover a) (r : ℝ) {v : Directions a}
    (hv : SmoothDirection a v) : SmoothDirection a (r • v) :=
  ⟨H, fun i j => by
    rw [show H.source (r • v) i j = fun y => r * H.source v i j y from funext (components_smul H r _ i j)]
    exact (contDiffOn_const.mul (smoothDirection_contDiffOn hv H i j)).mono
      (subset_closure.trans (core_relCompact_chartDomain H i).2)⟩

theorem smoothDirection_sub (H : Cover a) {v w : Directions a}
    (hv : SmoothDirection a v) (hw : SmoothDirection a w) : SmoothDirection a (v - w) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w]; exact smoothDirection_add H hv (smoothDirection_smul H (-1) hw)

theorem smoothForm_zero (H : Cover a) : SmoothForm a 0 :=
  ⟨form_zero, H, fun l i j => by rw [show H.target (0 : NormalizedSections J a.domain a.u) l i j = fun _ => 0 by rw [target_zero]]; exact contDiffOn_const⟩

theorem smoothForm_add (H : Cover a) {η θ : NormalizedSections J a.domain a.u}
    (hη : SmoothForm a η) (hθ : SmoothForm a θ) : SmoothForm a (η + θ) :=
  ⟨form_add hη.1 hθ.1, H, fun l i j => by
    rw [show H.target (η + θ) l i j = fun y => H.target η l i j y + H.target θ l i j y by rw [target_add]]
    exact ((smoothForm_contDiffOn hη H l i j).add (smoothForm_contDiffOn hθ H l i j)).mono
      (subset_closure.trans (core_relCompact_chartDomain H i).2)⟩

theorem smoothForm_smul (H : Cover a) (r : ℝ) {η : NormalizedSections J a.domain a.u}
    (hη : SmoothForm a η) : SmoothForm a (r • η) :=
  ⟨form_smul r hη.1, H, fun l i j => by
    rw [show H.target (r • η) l i j = fun y => r * H.target η l i j y by rw [target_smul]]
    exact (contDiffOn_const.mul (smoothForm_contDiffOn hη H l i j)).mono
      (subset_closure.trans (core_relCompact_chartDomain H i).2)⟩

theorem smoothForm_sub (H : Cover a) {η θ : NormalizedSections J a.domain a.u}
    (hη : SmoothForm a η) (hθ : SmoothForm a θ) : SmoothForm a (η - θ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ θ]; exact smoothForm_add H hη (smoothForm_smul H (-1) hθ)

/-- A Sobolev direction with zero norm vanishes identically. -/
theorem eq_zero_of_directionNorm_eq_zero (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {v : Directions a} (hv : SobolevDirection H k p v) (h0 : directionNorm H k p v = 0) :
    v = 0 := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  have hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  letI := (sourceFamily H k p hp).group
  let u : Source H k p hp := sourceMk H k p hp v hv
  have hnorm : ‖u‖ = directionNorm H k p v :=
    Fintype.sum_prod_type (fun c : Fin H.count × Fin H.dim =>
      chartSobolevNorm (H.core c.1) k (ENNReal.ofReal p) (H.source v c.1 c.2))
  exact (congrArg (sourceVal H k p hp) (norm_eq_zero.mp (hnorm.trans h0))).trans (map_zero _)

/-- A smooth form with zero Sobolev norm vanishes identically. -/
theorem eq_zero_of_formNorm_eq_zero_smooth (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {η : NormalizedSections J a.domain a.u} (hη : SmoothForm a η) (h0 : formNorm H k p η = 0) :
    η = 0 := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  have hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have hsob : ∀ l, H.sobolev (k - 1) p (H.target η l) := fun l i j =>
    isChartSobolev_of_contDiffOn (isOpen_chartDomain H i) (H.isOpen i)
      (core_relCompact_chartDomain H i) hp
      ((smoothForm_contDiffOn hη H l i j).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((k - 1 : ℕ) : ℕ∞) ≤ ⊤)))
  letI := (targetFamily H k p hp).group
  let y : Target H k p hp := targetMk H k p hp η ⟨hη.1, hsob⟩
  have hnorm : ‖y‖ = formNorm H k p η := by
    change ∑ c : Fin 2 × Fin H.count × Fin H.dim,
        chartSobolevNorm (H.core c.2.1) (k - 1) (ENNReal.ofReal p) (H.target η c.1 c.2.1 c.2.2) =
      ∑ l : Fin 2, ∑ i : Fin H.count, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) (k - 1) (ENNReal.ofReal p) (H.target η l i j)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => Fintype.sum_prod_type _
  exact (congrArg (targetVal H k p hp) (norm_eq_zero.mp (hnorm.trans h0))).trans (map_zero _)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
