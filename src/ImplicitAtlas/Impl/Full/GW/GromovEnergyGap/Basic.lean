import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Local

/-! The energy gap for nonconstant holomorphic maps from compact Riemann surfaces, proved by a
monotonicity formula at one image point. -/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface
open ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Local
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

/-! ### The cutoff -/

def chi (s : ℝ) : ℝ := expNegInvGlue (1 - s)

theorem expNegInvGlue_mono : Monotone expNegInvGlue := by
  intro a b h
  rcases le_or_lt a 0 with ha | ha
  · rw [expNegInvGlue.zero_of_nonpos ha]
    exact expNegInvGlue.nonneg b
  · have hb : 0 < b := lt_of_lt_of_le ha h
    simp only [expNegInvGlue, if_neg (not_le.2 ha), if_neg (not_le.2 hb)]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le ha h

theorem chi_anti : Antitone chi := fun _ _ h => expNegInvGlue_mono (by linarith)

theorem chi_smooth : ContDiff ℝ ∞ chi :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem chi_nonneg (s : ℝ) : 0 ≤ chi s := expNegInvGlue.nonneg _

theorem chi_le_one {s : ℝ} (hs : 0 ≤ s) : chi s ≤ 1 := by
  refine (chi_anti hs).trans ?_
  unfold chi expNegInvGlue
  rw [if_neg (by norm_num)]
  exact Real.exp_le_one_iff.2 (by norm_num)

theorem chi_zero {s : ℝ} (hs : 1 ≤ s) : chi s = 0 := expNegInvGlue.zero_of_nonpos (by linarith)

theorem chi_pos {s : ℝ} (hs : s < 1) : 0 < chi s := expNegInvGlue.pos_of_pos (by linarith)

theorem dchi_nonpos (s : ℝ) : deriv chi s ≤ 0 := by
  have h := ((chi_smooth.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h) (Filter.Eventually.of_forall fun y => ?_)
  rw [slope_def_field]
  rcases le_total s y with hsy | hsy
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (chi_anti hsy)) (sub_nonneg.2 hsy)
  · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (chi_anti hsy)) (sub_nonpos.2 hsy)

theorem dchi_zero {s : ℝ} (hs : 1 ≤ s) : deriv chi s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  rw [chi_zero hs]
  exact chi_nonneg x

theorem dchi_cont : Continuous (deriv chi) :=
  chi_smooth.continuous_deriv (by exact_mod_cast le_top)

theorem dchi_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, 0 ≤ s → |deriv chi s * s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((dchi_cont.mul continuous_id).continuousOn)
  refine ⟨max B 0, le_max_right _ _, fun s hs => ?_⟩
  rcases le_or_lt s 1 with h | h
  · exact (hB s ⟨hs, h⟩).trans (le_max_left _ _)
  · rw [dchi_zero h.le, zero_mul, abs_zero]
    exact le_max_right _ _

/-! ### Differentials of charts -/

section Target

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

theorem symm_mdiff (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
  ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)

def symmD (x₀ : X) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y

theorem symm_chartD (x₀ : X) {x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : E) :
    symmD x₀ (extChartAt 𝓘(ℝ, E) x₀ x) (chartD x₀ x v) = v := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  have hψ := symm_mdiff x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_source hx)
  have hev : ((extChartAt 𝓘(ℝ, E) x₀).symm ∘ extChartAt 𝓘(ℝ, E) x₀) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
    exact (extChartAt 𝓘(ℝ, E) x₀).left_inv hz
  have h1 := mfderiv_comp x hψ hφ
  have h2 := hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_id] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) v

theorem chartD_symm (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    chartD x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) (symmD x₀ y v) = v := by
  have hx := (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
      ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  have hψ := symm_mdiff x₀ hy
  have hev : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with z hz
    exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  have h1 := mfderiv_comp y hφ hψ
  have h2 := hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_id] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) v

end Target

/-! ### Holomorphy of the surface charts -/

theorem holo_trans (S : AN.NormalizingSurface) (x y : S.carrier) :
    DifferentiableOn ℂ (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) := by
  haveI : IsManifold 𝓘(ℂ, ℂ) 1 S.carrier := IsManifold.of_le (n := ω) le_top
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := y)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).mono inter_subset_left)
      (fun w hw => hw.2)
  exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_rfl

theorem mfderiv_symm_mul (S : AN.NormalizingSurface) (x : S.carrier) {w : ℂ}
    (hw : w ∈ (chartAt ℂ x).target) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm w v) =
      deriv (chartAt ℂ ((chartAt ℂ x).symm w) ∘ (chartAt ℂ x).symm) w * v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm w :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hw
  have ho : IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹'
      (chartAt ℂ ((chartAt ℂ x).symm w)).source) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ _).open_source
  have hτ : DifferentiableAt ℂ (chartAt ℂ ((chartAt ℂ x).symm w) ∘ (chartAt ℂ x).symm) w :=
    (holo_trans S x _).differentiableAt (ho.mem_nhds ⟨hw, mem_chart_source ℂ _⟩)
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm w =
      fderiv ℝ (chartAt ℂ ((chartAt ℂ x).symm w) ∘ (chartAt ℂ x).symm) w := by
    rw [hmd.mfderiv]
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [h, (hasFDerivAt_real hτ).fderiv]
  rfl

/-! ### Nonconstant maps have a point of nonzero differential -/

theorem exists_mfderiv_ne {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (S : AN.NormalizingSurface) (f : S.carrier → X) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f)
    (A : Set S.carrier) (hA : IsClopen A) (hAc : IsConnected A)
    (hne : ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) :
    ∃ z ∈ A, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  set g : S.carrier → X := fun z => if z ∈ A then f z else f x with hg
  have hloc : ∀ z ∈ A, ∀ᶠ z' in 𝓝 z, f z' = f z := by
    intro z hz
    set c := chartAt ℂ z with hc
    set φ := extChartAt 𝓘(ℝ, E) (f z) with hφ
    set V : Set ℂ := c.target ∩ c.symm ⁻¹' (A ∩ f ⁻¹' φ.source) with hV
    have hVo : IsOpen V := c.isOpen_inter_preimage_symm
      (hA.isOpen.inter ((isOpen_extChartAt_source (f z)).preimage hf.continuous))
    have hzV : c z ∈ V := by
      refine ⟨mem_chart_target ℂ z, ?_⟩
      rw [mem_preimage, hc, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
      exact ⟨hz, mem_extChartAt_source (f z)⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hVo _ hzV
    set U : ℂ → E := fun w => φ (f (c.symm w)) with hU
    have hd : ∀ w ∈ V, HasFDerivAt U (0 : ℂ →L[ℝ] E) w := by
      intro w hw
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm w :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z) hw.1
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (c.symm w) :=
        (hf.contMDiffAt).mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f (c.symm w)) :=
        mdifferentiableAt_extChartAt (by
          have := hw.2.2
          rwa [mem_preimage, hφ, extChartAt_source] at this)
      have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U w
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f (c.symm w))).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (c.symm w)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm w))) :=
        h3.hasMFDerivAt.comp w (h2.hasMFDerivAt.comp w h1.hasMFDerivAt)
      rw [hcon _ hw.2.1, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h4
      exact hasMFDerivAt_iff_hasFDerivAt.1 h4
    have hconst : ∀ w ∈ Metric.ball (c z) ρ, U w = U (c z) := by
      intro w hw
      refine (convex_ball (c z) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun a ha => (hd a (hball ha)).differentiableAt.differentiableWithinAt)
        (fun a ha => ?_) hw (Metric.mem_ball_self hρ)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball ha]
      exact (hd a (hball ha)).fderiv
    have hnb : c.source ∩ c ⁻¹' Metric.ball (c z) ρ ∈ 𝓝 z :=
      (c.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ z, Metric.mem_ball_self hρ⟩
    filter_upwards [hnb] with z' hz'
    have h1 := hconst _ hz'.2
    have h2 := (hball hz'.2).2.2
    have h3 := (hball (Metric.mem_ball_self hρ)).2.2
    rw [mem_preimage, c.left_inv hz'.1] at h2
    rw [mem_preimage, hc, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h3
    have h4 : φ (f z') = φ (f z) := by
      simp only [hU] at h1
      rw [c.left_inv hz'.1] at h1
      rw [h1, hc, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
    exact φ.injOn h2 h3 h4
  have hlc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun z => ?_
    by_cases hz : z ∈ A
    · filter_upwards [hA.isOpen.mem_nhds hz, hloc z hz] with z' hz' h
      simp only [hg, if_pos hz', if_pos hz, h]
    · filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hz] with z' hz'
      simp only [hg, if_neg hz, if_neg (show z' ∉ A from hz')]
  have := hlc.apply_eq_of_isPreconnected hAc.isPreconnected hx hy
  simp only [hg, if_pos hx, if_pos hy] at this
  exact hxy this

/-! ### The gap near one point of the target -/

def endoE {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) (x : X) : E →L[ℝ] E :=
  J.ac.endo x

set_option maxHeartbeats 2000000 in
theorem local_gap {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M) (x₀ : X) :
    ∃ Ux : Set X, IsOpen Ux ∧ x₀ ∈ Ux ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
        IsHolomorphicOnNormalization J S (id : S.carrier → S.carrier) f →
        ∀ A : Set S.carrier, IsClopen A → ∀ z₀ ∈ A, f z₀ ∈ Ux →
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z₀ ≠ 0 →
          ENNReal.ofReal δ ≤ surfaceEnergy J S f A := by
  classical
  haveI := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  haveI := M.hausdorff
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set T := φ.target with hTdef
  have hT : IsOpen T := isOpen_extChartAt_target x₀
  set v₁ := φ x₀ with hv₁
  obtain ⟨r₁, hr₁, hKT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.mem_nhds (mem_extChartAt_target x₀ : v₁ ∈ T))
  set K : Set E := Metric.closedBall v₁ r₁ with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hv₁K : v₁ ∈ K := Metric.mem_closedBall_self hr₁.le
  set Jc : E → E →L[ℝ] E := chartRep (fun x => J.ac.endo x) x₀ with hJc
  have hJs : ContDiffOn ℝ ∞ Jc T := contDiffOn_chartRep (fun x => J.ac.endo x) J.smooth x₀
  set D : E → E →L[ℝ] E := symmD x₀ with hD
  have hDD : ∀ y ∈ T, ∀ u : E, D y (chartD x₀ (φ.symm y) u) = u := by
    intro y hy u
    have h := symm_chartD x₀ (φ.map_target hy) u
    rw [← hφ, φ.right_inv hy] at h
    exact h
  have hJapp : ∀ y v, Jc y v = chartD x₀ (φ.symm y) (endoE J (φ.symm y) (D y v)) :=
    fun y v => rfl
  have hJ2 : ∀ y ∈ T, ∀ v, Jc y (Jc y v) = -v := by
    intro y hy v
    rw [hJapp, hJapp y v, hDD y hy]
    have h1 : endoE J (φ.symm y) (endoE J (φ.symm y) (D y v)) = -(D y v) := J.ac.sq _ _
    rw [h1]
    refine (map_neg (chartD x₀ (φ.symm y)) _).trans (congrArg Neg.neg ?_)
    exact chartD_symm x₀ hy v
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn (hJs.continuousOn.mono hKT)
  obtain ⟨M', hM⟩ := hKc.exists_bound_of_continuousOn
    ((hJs.continuousOn_fderiv_of_isOpen hT (by exact_mod_cast le_top)).mono hKT)
  have hN0 : 0 ≤ N := (ContinuousLinearMap.opNorm_nonneg _).trans (hN v₁ hv₁K)
  have hM0 : 0 ≤ M' := (ContinuousLinearMap.opNorm_nonneg _).trans (hM v₁ hv₁K)
  set L := toEuclidean (E := E) with hL
  set Lc : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := L.toContinuousLinearMap with hLc
  set CI : ℝ := ‖L.symm.toContinuousLinearMap‖ with hCIdef
  have hCI0 : 0 ≤ CI := ContinuousLinearMap.opNorm_nonneg _
  have hCI : ∀ v, ‖v‖ ≤ CI * ‖Lc v‖ := by
    intro v
    have h := L.symm.toContinuousLinearMap.le_opNorm (L v)
    have h' : L.symm.toContinuousLinearMap (L v) = v := L.symm_apply_apply v
    rwa [h'] at h
  set CL : ℝ := ‖Lc‖ * (1 + N) with hCL
  have hCL0 : 0 ≤ CL := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by linarith)
  set C : ℝ := ‖Lc‖ * (1 + N) * M' * CI ^ 2 * (2 * N + 1) + 1 with hCdef
  have hC1 : 1 ≤ C := by
    have h : 0 ≤ ‖Lc‖ * (1 + N) * M' * CI ^ 2 * (2 * N + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hM0) (sq_nonneg _)) (by linarith)
    linarith
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  -- the taming form in this chart
  set Om : E → E → E → ℝ := AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ with hOm
  set Bf : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ := fun y =>
    LinearMap.compl₁₂ (show E →ₗ[ℝ] E →ₗ[ℝ] ℝ from M.symp.omega (φ.symm y))
      (D y).toLinearMap (D y).toLinearMap with hBf
  have hOmB : ∀ y ∈ T, ∀ a b, Om y a b = Bf y a b := by
    intro y hy a b
    simp only [hOm, AN.chartTwoForm]
    rw [← hφ, ← hTdef, mfderivWithin_of_isOpen hT hy]
    rfl
  set bs := Module.finBasis ℝ E with hbs
  have hexp : ∀ y a b, Bf y a b = ∑ i, ∑ j, bs.repr a i * bs.repr b j * Bf y (bs i) (bs j) := by
    intro y a b
    have h1 : Bf y a b = ∑ i, bs.repr a i * Bf y (bs i) b := by
      conv_lhs => rw [← bs.sum_repr a]
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← bs.sum_repr b]
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, smul_eq_mul]; ring
  set gq : E × E → ℝ := fun p =>
    ∑ i, ∑ j, bs.repr p.2 i * bs.repr (Jc p.1 p.2) j * Om p.1 (bs i) (bs j) with hgq
  have hgqB : ∀ y ∈ T, ∀ v, gq (y, v) = Bf y v (Jc y v) := by
    intro y hy v
    rw [hexp y v (Jc y v)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hOmB y hy]
  have hgqc : ContinuousOn gq (K ×ˢ Metric.sphere (0 : E) 1) := by
    have hfst : MapsTo Prod.fst (K ×ˢ Metric.sphere (0 : E) 1) T := fun p hp => hKT hp.1
    have hcoord : ∀ i, Continuous fun v : E => bs.repr v i := fun i =>
      (bs.coord i).continuous_of_finiteDimensional
    have hJv : ContinuousOn (fun p : E × E => Jc p.1 p.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
      (hJs.continuousOn.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    refine ((((hcoord i).comp continuous_snd).continuousOn).mul
      ((hcoord j).comp_continuousOn hJv)).mul ?_
    exact ((M.symp.smooth x₀ (bs i) (bs j)).continuousOn).comp continuousOn_fst hfst
  have hgqpos : ∀ p ∈ K ×ˢ Metric.sphere (0 : E) 1, (0 : ℝ) < gq p := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    have hyT : y ∈ T := hKT hy
    rw [hgqB y hyT]
    have hDv : D y v ≠ 0 := by
      intro h
      have h1 : chartD x₀ (φ.symm y) (D y v) = v := chartD_symm x₀ hyT v
      rw [h, map_zero] at h1
      have hv' : ‖v‖ = 1 := by simpa using hv
      rw [← h1, norm_zero] at hv'
      exact zero_ne_one hv'
    have h2 : D y (Jc y v) = endoE J (φ.symm y) (D y v) := by
      rw [hJapp]
      exact hDD y hyT _
    show 0 < M.symp.omega (φ.symm y) (D y v) (D y (Jc y v))
    rw [h2]
    exact J.tame (φ.symm y) (D y v : E) hDv
  obtain ⟨c₀, hc₀, hc₀le⟩ := (hKc.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hgqc hgqpos
  have hlow : ∀ y ∈ K, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Om y v (Jc y v) := by
    intro y hy v
    have hyT : y ∈ T := hKT hy
    rw [hOmB y hyT]
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u := ‖v‖⁻¹ • v with hu
    have hus : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h := hc₀le (y, u) ⟨hy, hus⟩
    rw [hgqB y hyT] at h
    have hvu : v = ‖v‖ • u := by rw [hu, smul_inv_smul₀ hn.ne']
    have h2 : Bf y v (Jc y v) = ‖v‖ ^ 2 * Bf y u (Jc y u) := by
      conv_lhs => rw [hvu]
      simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [h2, mul_comm c₀]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hOmx : ∀ y, ∀ x ∈ φ.source, φ x = y → ∀ a b : E,
      Om y (chartD x₀ x a) (chartD x₀ x b) = (M.symp.omega x : E → E →ₗ[ℝ] ℝ) a b := by
    intro y x hx hxy a b
    have hyT : y ∈ T := hxy ▸ φ.map_source hx
    have hsy : φ.symm y = x := by rw [← hxy, φ.left_inv hx]
    rw [hOmB y hyT]
    show (M.symp.omega (φ.symm y) : E → E →ₗ[ℝ] ℝ) (D y (chartD x₀ x a)) (D y (chartD x₀ x b)) = _
    rw [← hsy, hDD y hyT, hDD y hyT]
  -- constants
  set ρ : ℝ := r₁ / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr₁
  set t₀ : ℝ := min (ρ / (2 * (CI + 1))) (1 / (16 * C)) with ht₀def
  have ht₀ : 0 < t₀ :=
    lt_min (div_pos hρ0 (by linarith)) (div_pos one_pos (by linarith))
  have ht₀C : C * t₀ ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ρ / (2 * (CI + 1))) (1 / (16 * C))) hC0.le
    rw [← ht₀def] at h
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have ht₀I : CI * t₀ ≤ ρ / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (ρ / (2 * (CI + 1))) (1 / (16 * C)))
      (by linarith : (0 : ℝ) ≤ CI + 1)
    rw [← ht₀def] at h
    have h' : (CI + 1) * (ρ / (2 * (CI + 1))) = ρ / 2 := by
      have : CI + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h'] at h
    exact (mul_le_mul_of_nonneg_right (by linarith) ht₀.le).trans h
  set C₁ : ℝ := 20 * C with hC₁
  set κ : ℝ := chi (1 / 4) * Real.pi / 18 with hκdef
  have hchi4 : 0 < chi (1 / 4) := chi_pos (by norm_num)
  have hκ : 0 < κ := div_pos (mul_pos hchi4 Real.pi_pos) (by norm_num)
  set KE : ℝ := CL ^ 2 * (1 + N ^ 2) / c₀ + 1 with hKEdef
  have hKE : 0 < KE := by
    have : 0 ≤ CL ^ 2 * (1 + N ^ 2) / c₀ :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hc₀.le
    rw [hKEdef]
    linarith
  set t₁ : ℝ := t₀ / 2 with ht₁def
  have ht₁ : 0 < t₁ := half_pos ht₀
  have ht₁t₀ : t₁ < t₀ := half_lt_self ht₀
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball v₁ (r₁ / 2), ?_, ?_,
    κ * t₁ ^ 2 * Real.exp (-(C₁ * t₁)) / KE, ?_, ?_⟩
  · exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos hr₁)⟩
  · exact div_pos (mul_pos (mul_pos hκ (pow_pos ht₁ 2)) (Real.exp_pos _)) hKE
  intro S f hol A hA z₀ hz₀ hzU hdf
  obtain ⟨At, k, hk⟩ := exists_atlas S z₀
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f := hol.1
  have hJf : ∀ (z : S.carrier) (v : ℂ),
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (Complex.I * v) : E) =
        endoE J (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z v : E) := by
    intro z v
    set a : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z v with ha
    set b : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (Complex.I * v) with hb
    have h : (1 / 2 : ℝ) • (a + endoE J (f z) b) = 0 := hol.2 z v
    have h1 := (smul_eq_zero.1 h).resolve_left (by norm_num)
    have h2 := congrArg (endoE J (f z)) h1
    have h3 : endoE J (f z) (endoE J (f z) b) = -b := J.ac.sq _ _
    rw [map_add, map_zero, h3, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2.symm
  set v₀ := φ (f z₀) with hv₀def
  have hv₀b : v₀ ∈ Metric.ball v₁ (r₁ / 2) := hzU.2
  have hballK : Metric.closedBall v₀ ρ ⊆ K := by
    refine Metric.closedBall_subset_closedBall' ?_
    have := (Metric.mem_ball.1 hv₀b).le
    rw [hρ]
    linarith
  have hv₀K : v₀ ∈ K := hballK (Metric.mem_closedBall_self hρ0.le)
  set Λ := lam Lc (Jc v₀) with hΛ
  set O : Set S.carrier := A ∩ f ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball v₀ ρ) with hOdef
  have hO : IsOpen O := hA.isOpen.inter
    (((continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball).preimage hf.continuous)
  set F : S.carrier → ℝ := fun z => ‖Λ (φ (f z) - v₀)‖ ^ 2 with hFdef
  have hφf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (φ ∘ f) O :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp hf.contMDiffOn
      (fun z hz => by
        have := hz.2.1
        rwa [hφ, extChartAt_source] at this)
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F O := by
    have h2 : ContDiff ℝ ∞ (fun y : E => ‖Λ (y - v₀)‖ ^ 2) :=
      (Λ.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
    exact h2.contMDiff.comp_contMDiffOn hφf
  have hF0 : ∀ z, 0 ≤ F z := fun z => sq_nonneg _
  set h : ℝ → S.carrier → ℝ := fun t z => if z ∈ O then chi (F z / t ^ 2) else 0 with hh
  have hh0 : ∀ t z, 0 ≤ h t z := by
    intro t z
    simp only [hh]
    split
    · exact chi_nonneg _
    · exact le_rfl
  have hh1 : ∀ t z, h t z ≤ 1 := by
    intro t z
    simp only [hh]
    split
    · exact chi_le_one (div_nonneg (hF0 z) (sq_nonneg _))
    · exact zero_le_one
  have hne : ∀ t z, 0 < t → h t z ≠ 0 → z ∈ O ∧ F z < t ^ 2 := by
    intro t z ht hz
    have hzO : z ∈ O := by
      by_contra hn
      exact hz (by simp [hh, hn])
    refine ⟨hzO, ?_⟩
    by_contra hn
    refine hz ?_
    simp only [hh, if_pos hzO]
    refine chi_zero ?_
    rw [one_le_div (pow_pos ht 2)]
    exact not_lt.1 hn
  set Cset : ℝ → Set S.carrier := fun t => A ∩ f ⁻¹' (φ.symm '' Metric.closedBall v₀ (CI * t))
    with hCset
  have hsmallball : ∀ t, t ≤ t₀ → Metric.closedBall v₀ (CI * t) ⊆ Metric.ball v₀ ρ := by
    intro t ht
    refine Metric.closedBall_subset_ball ?_
    have := (mul_le_mul_of_nonneg_left ht hCI0).trans ht₀I
    linarith
  have hsmallT : ∀ t, t ≤ t₀ → Metric.closedBall v₀ (CI * t) ⊆ T := fun t ht =>
    ((hsmallball t ht).trans (Metric.ball_subset_closedBall.trans hballK)).trans hKT
  have hCc : ∀ t, t ≤ t₀ → IsClosed (Cset t) := by
    intro t ht
    exact hA.isClosed.inter ((((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono (hsmallT t ht))).isClosed).preimage hf.continuous)
  have hCO : ∀ t, t ≤ t₀ → Cset t ⊆ O := by
    rintro t ht z ⟨hzA, y, hy, hyz⟩
    have hyT : y ∈ T := hsmallT t ht hy
    refine ⟨hzA, ?_, ?_⟩
    · rw [← hyz]
      exact φ.map_target hyT
    · rw [mem_preimage, ← hyz, φ.right_inv hyT]
      exact hsmallball t ht hy
  have hWC : ∀ t z, 0 ≤ t → z ∈ O → F z ≤ t ^ 2 → z ∈ Cset t := by
    intro t z ht hz hFz
    refine ⟨hz.1, φ (f z), ?_, φ.left_inv hz.2.1⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖Λ (φ (f z) - v₀)‖ ≤ t := le_of_pow_le_pow_left₀ two_ne_zero ht hFz
    exact (le_lam Lc (Jc v₀) CI hCI0 hCI _).trans (mul_le_mul_of_nonneg_left h1 hCI0)
  have hts : ∀ t, 0 < t → t ≤ t₀ → tsupport (h t) ⊆ Cset t := by
    intro t ht htt
    refine closure_minimal (fun z hz => ?_) (hCc t htt)
    obtain ⟨hzO, hlt⟩ := hne t z ht hz
    exact hWC t z ht.le hzO hlt.le
  have htsO : ∀ t, 0 < t → t ≤ t₀ → tsupport (h t) ⊆ O := fun t ht htt =>
    (hts t ht htt).trans (hCO t htt)
  have hhs : ∀ t, 0 < t → t ≤ t₀ → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (h t) := by
    intro t ht htt z
    by_cases hz : z ∈ O
    · have hψ : ContDiff ℝ ∞ (fun s : ℝ => chi (s / t ^ 2)) :=
        chi_smooth.comp (contDiff_id.div_const _)
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ((fun s : ℝ => chi (s / t ^ 2)) ∘ F) z :=
        hψ.contMDiff.contMDiffAt.comp z (hF.contMDiffAt (hO.mem_nhds hz))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hz] with x hx
      simp only [hh, if_pos hx, Function.comp_apply]
    · have hzn : z ∉ tsupport (h t) := fun h' => hz (htsO t ht htt h')
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (h t)).isOpen_compl.mem_nhds hzn] with x hx
      exact image_eq_zero_of_nmem_tsupport hx
  -- chart data
  set U : Fin At.n → ℂ → E := fun i w => φ (f ((At.c i).symm w)) with hUdef
  set W : Fin At.n → ℂ → Dbl (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    fun i w => Λ (U i w - v₀) with hWdef
  set e : Fin At.n → ℂ → ℝ := fun i w =>
    (‖fderiv ℝ (W i) w 1‖ ^ 2 + ‖fderiv ℝ (W i) w Complex.I‖ ^ 2) / 2 with hedef
  have he0 : ∀ i w, 0 ≤ e i w := fun i w => by positivity
  set Oc : Fin At.n → Set ℂ := fun i => (At.c i).target ∩ (At.c i).symm ⁻¹' O with hOc
  have hOco : ∀ i, IsOpen (Oc i) := fun i => (At.c i).isOpen_inter_preimage_symm hO
  have hUs : ∀ i, ContDiffOn ℝ ∞ (U i) (Oc i) := fun i =>
    contMDiffOn_iff_contDiffOn.1
      (hφf.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := At.p i)).mono inter_subset_left)
        (fun _ hw => hw.2))
  have hUK : ∀ i, ∀ w ∈ Oc i, U i w ∈ K := fun i w hw =>
    hballK (Metric.ball_subset_closedBall hw.2.2.2)
  have hWs : ∀ i, ContDiffOn ℝ ∞ (W i) (Oc i) := fun i =>
    Λ.contDiff.comp_contDiffOn ((hUs i).sub contDiffOn_const)
  have hUd : ∀ i, ∀ w ∈ Oc i, HasFDerivAt (U i) (fderiv ℝ (U i) w) w := fun i w hw =>
    (((hUs i).contDiffAt ((hOco i).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hWv : ∀ i, ∀ w ∈ Oc i, ∀ v, fderiv ℝ (W i) w v = Λ (fderiv ℝ (U i) w v) := by
    intro i w hw v
    have h1 : HasFDerivAt (W i) (Λ.comp (fderiv ℝ (U i) w)) w :=
      Λ.hasFDerivAt.comp w ((hUd i w hw).sub_const v₀)
    rw [h1.fderiv]
    rfl
  have hfmd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z := fun z =>
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : ∀ i, ∀ w ∈ (At.c i).target, ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w v : E) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c i).symm w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c i).symm w v) := by
    intro i w hw v
    rw [mfderiv_comp w (hfmd _) (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hw)]
    rfl
  have hchain : ∀ i, ∀ w ∈ Oc i, ∀ v : ℂ, fderiv ℝ (U i) w v =
      chartD x₀ (f ((At.c i).symm w))
        (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w v) := by
    intro i w hw v
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f ((At.c i).symm w)) :=
      mdifferentiableAt_extChartAt (by
        have := hw.2.2.1
        rwa [hφ, extChartAt_source] at this)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w :=
      (hfmd _).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hw.1)
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (f ∘ (At.c i).symm)) w =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f ((At.c i).symm w))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w) := mfderiv_comp w h1 h2
    rw [← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h3 v
  have hhol : ∀ i, ∀ w ∈ Oc i, fderiv ℝ (U i) w Complex.I = Jc (U i w) (fderiv ℝ (U i) w 1) := by
    intro i w hw
    rw [hchain i w hw, hchain i w hw]
    have hsymm : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c i).symm w v) =
        deriv (chartAt ℂ ((At.c i).symm w) ∘ (At.c i).symm) w * v :=
      fun v => mfderiv_symm_mul S (At.p i) hw.1 v
    have h1 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c i).symm w Complex.I) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c i).symm w (1 : ℂ)) := by
      rw [hsymm, hsymm]
      ring
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w Complex.I : E) =
        endoE J (f ((At.c i).symm w))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w (1 : ℂ) : E) := by
      rw [hcomp i w hw.1, hcomp i w hw.1]
      refine Eq.trans ?_ (hJf _ _)
      exact congrArg (fun a : ℂ => (show E from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c i).symm w) a)) h1
    rw [h2]
    exact chartRep_apply (fun x => J.ac.endo x) x₀ hw.2.2.1 _
  have hed : ∀ i, ∀ w ∈ Oc i, e i w ≤ KE * energyDensity J (f ∘ (At.c i).symm) w := by
    intro i w hw
    set z := (At.c i).symm w with hz
    set a : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ (At.c i).symm) w (1 : ℂ) with ha
    set P := fderiv ℝ (U i) w 1 with hP
    have hPa : P = chartD x₀ (f z) a := hchain i w hw 1
    have hED : energyDensity J (f ∘ (At.c i).symm) w =
        Om (U i w) P (Jc (U i w) P) := by
      have hJP : Jc (U i w) P = chartD x₀ (f z) (endoE J (f z) a) := by
        rw [hPa]
        exact (chartRep_apply (fun x => J.ac.endo x) x₀ hw.2.2.1 _).symm
      rw [hJP, hPa, hOmx (U i w) (f z) hw.2.2.1 rfl]
      rfl
    have h1 : c₀ * ‖P‖ ^ 2 ≤ energyDensity J (f ∘ (At.c i).symm) w := by
      rw [hED]
      exact hlow _ (hUK i w hw) P
    have h2 : ‖fderiv ℝ (W i) w 1‖ ≤ CL * ‖P‖ := by
      rw [hWv i w hw]
      exact lam_le Lc (Jc v₀) N (hN v₀ hv₀K) _
    have h3 : ‖fderiv ℝ (W i) w Complex.I‖ ≤ CL * (N * ‖P‖) := by
      rw [hWv i w hw]
      refine (lam_le Lc (Jc v₀) N (hN v₀ hv₀K) _).trans (mul_le_mul_of_nonneg_left ?_ hCL0)
      rw [hhol i w hw]
      exact ((Jc (U i w)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hN _ (hUK i w hw)) (norm_nonneg _))
    have h4 : e i w ≤ CL ^ 2 * (1 + N ^ 2) * ‖P‖ ^ 2 := by
      have a1 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have a3 : 0 ≤ CL ^ 2 * (1 + N ^ 2) * ‖P‖ ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)
      have a4 : (CL * ‖P‖) ^ 2 + (CL * (N * ‖P‖)) ^ 2 = CL ^ 2 * (1 + N ^ 2) * ‖P‖ ^ 2 := by ring
      simp only [hedef]
      linarith only [a1, a2, a3, a4]
    have h5 : CL ^ 2 * (1 + N ^ 2) * ‖P‖ ^ 2 ≤
        CL ^ 2 * (1 + N ^ 2) / c₀ * energyDensity J (f ∘ (At.c i).symm) w := by
      have a1 : CL ^ 2 * (1 + N ^ 2) * ‖P‖ ^ 2 =
          CL ^ 2 * (1 + N ^ 2) / c₀ * (c₀ * ‖P‖ ^ 2) := by
        field_simp
        ring
      rw [a1]
      exact mul_le_mul_of_nonneg_left h1
        (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hc₀.le)
    have h6 : 0 ≤ energyDensity J (f ∘ (At.c i).symm) w :=
      le_trans (mul_nonneg hc₀.le (sq_nonneg _)) h1
    refine h4.trans (h5.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h6
  have hec : ∀ i, ContinuousOn (e i) (Oc i) := by
    intro i
    have h1 := (hWs i).continuousOn_fderiv_of_isOpen (hOco i) (by exact_mod_cast le_top)
    exact (((h1.clm_apply continuousOn_const).norm.pow 2).add
      ((h1.clm_apply continuousOn_const).norm.pow 2)).div_const 2
  -- densities
  set dens : ℝ → Fin At.n → ℂ → ℝ := fun t i w => h t ((At.c i).symm w) * e i w with hdens
  set kf : ℝ → S.carrier → ℝ := fun t z =>
    if z ∈ O then deriv chi (F z / t ^ 2) * (F z / t ^ 2) else 0 with hkf
  set kd : ℝ → Fin At.n → ℂ → ℝ := fun t i w => kf t ((At.c i).symm w) * e i w with hkd
  have hkh : ∀ t z, 0 < t → h t z = 0 → kf t z = 0 := by
    intro t z _ hz
    simp only [hkf]
    split
    case isTrue hzO =>
      simp only [hh, if_pos hzO] at hz
      have : 1 ≤ F z / t ^ 2 := by
        by_contra hn
        exact (chi_pos (not_le.1 hn)).ne' hz
      rw [dchi_zero this, zero_mul]
    case isFalse => rfl
  have hFc : ContinuousOn F O := hF.continuousOn
  have hdc : ∀ t, 0 < t → t ≤ t₀ → At.Cont (dens t) := by
    intro t ht htt i
    refine At.glue_cont (h t) O hO (htsO t ht htt) i ?_ (fun w _ hn => ?_)
    · have h1 : ContinuousOn (fun w => h t ((At.c i).symm w)) (Oc i) :=
        ((hhs t ht htt).continuous.comp_continuousOn
          ((At.c i).continuousOn_symm.mono inter_subset_left))
      exact h1.mul (hec i)
    · simp only [hdens, image_eq_zero_of_nmem_tsupport hn, zero_mul]
  have hkc : ∀ t, 0 < t → t ≤ t₀ → At.Cont (kd t) := by
    intro t ht htt i
    refine At.glue_cont (h t) O hO (htsO t ht htt) i ?_ (fun w _ hn => ?_)
    · have hFs : ContinuousOn (fun w => F ((At.c i).symm w) / t ^ 2) (Oc i) :=
        (hFc.comp ((At.c i).continuousOn_symm.mono inter_subset_left)
          (fun _ hw => hw.2)).div_const _
      have h1 : ContinuousOn (fun w => deriv chi (F ((At.c i).symm w) / t ^ 2) *
          (F ((At.c i).symm w) / t ^ 2)) (Oc i) :=
        (dchi_cont.comp_continuousOn hFs).mul hFs
      refine (h1.mul (hec i)).congr fun w hw => ?_
      simp only [hkd, hkf, if_pos (show (At.c i).symm w ∈ O from hw.2), Pi.mul_apply]
    · simp only [hkd, hkh t _ ht (image_eq_zero_of_nmem_tsupport hn), zero_mul]
  -- conformality
  have hzW : ∀ i j, ∀ w ∈ At.W i j, (At.c j).symm (At.tr i j w) = (At.c i).symm w :=
    fun i j w hw => (At.c j).left_inv hw.2
  have hec' : ∀ i j, ∀ w ∈ At.W i j, (At.c i).symm w ∈ O →
      e i w = Complex.normSq (deriv (At.tr i j) w) * e j (At.tr i j w) := by
    intro i j w hw hwO
    have hτ : DifferentiableAt ℂ (At.tr i j) w :=
      (At.tr_diff i j).differentiableAt ((At.W_open i j).mem_nhds hw)
    have hj : At.tr i j w ∈ Oc j := by
      refine ⟨(At.c j).map_source hw.2, ?_⟩
      rw [mem_preimage, hzW i j w hw]
      exact hwO
    have hWj : DifferentiableAt ℝ (W j) (At.tr i j w) :=
      ((hWs j).contDiffAt ((hOco j).mem_nhds hj)).differentiableAt (by simp)
    have hev : W i =ᶠ[𝓝 w] W j ∘ At.tr i j := by
      filter_upwards [(At.W_open i j).mem_nhds hw] with x hx
      simp only [hWdef, hUdef, Function.comp_apply, hzW i j x hx]
    have hd : ∀ v, fderiv ℝ (W i) w v =
        fderiv ℝ (W j) (At.tr i j w) (deriv (At.tr i j) w * v) := by
      intro v
      rw [hev.fderiv_eq]
      exact fderiv_comp_holo hWj hτ v
    have key := conf_norm (fderiv ℝ (W j) (At.tr i j w)) (deriv (At.tr i j) w)
    simp only [hedef, hd, mul_one]
    rw [key]
    ring
  have hdconf : ∀ t, 0 < t → At.Conf (dens t) := by
    intro t ht i j w hw
    simp only [hdens, hzW i j w hw]
    by_cases hz : h t ((At.c i).symm w) = 0
    · simp [hz]
    · rw [hec' i j w hw (hne t _ ht hz).1]
      ring
  have hkconf : ∀ t, 0 < t → At.Conf (kd t) := by
    intro t ht i j w hw
    simp only [hkd, hzW i j w hw]
    by_cases hz : h t ((At.c i).symm w) = 0
    · simp [hkh t _ ht hz]
    · rw [hec' i j w hw (hne t _ ht hz).1]
      ring
  set G : ℝ → ℝ := fun t => At.I (dens t) with hG
  have hdpos : ∀ t i w, 0 ≤ dens t i w := fun t i w => mul_nonneg (hh0 _ _) (he0 _ _)
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    Finset.sum_nonneg fun i _ => setIntegral_nonneg (At.Q_meas i) fun w _ => hdpos t i w
  -- derivative of `G`
  obtain ⟨Bc, hBc0, hBc⟩ := dchi_bound
  have hGd : ∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt G (-2 / t * At.I (kd t)) t := by
    intro t ht
    have hsum : -2 / t * At.I (kd t) = ∑ i, ∫ w in At.Q i, -2 / t * kd t i w := by
      unfold Atlas.I
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (integral_mul_left _ _).symm
    rw [hsum]
    refine HasDerivAt.sum fun i _ => ?_
    set ε := min (t / 2) (t₀ - t) with hε
    have hε0 : 0 < ε := lt_min (half_pos ht.1) (sub_pos.2 ht.2)
    have hball : ∀ s ∈ Metric.ball t ε, t / 2 < s ∧ s < t₀ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have h1 := min_le_left (t / 2) (t₀ - t)
      have h2 := min_le_right (t / 2) (t₀ - t)
      rw [← hε] at h1 h2
      constructor <;> linarith [hs.1, hs.2]
    have hKcomp : IsCompact (At.B i ∩ (At.c i).symm ⁻¹' Cset t₀) :=
      (At.B_compact i).of_isClosed_subset
        (((At.c i).continuousOn_symm.mono (At.B_sub i)).preimage_isClosed_of_isClosed
          (At.B_compact i).isClosed (hCc t₀ le_rfl)) inter_subset_left
    obtain ⟨Em, hEm⟩ := hKcomp.exists_bound_of_continuousOn
      ((hec i).mono fun w hw => ⟨At.B_sub i hw.1, hCO t₀ le_rfl hw.2⟩)
    have hmeas : ∀ d : Fin At.n → ℂ → ℝ, At.Cont d →
        AEStronglyMeasurable (d i) (volume.restrict (At.Q i)) := fun d hd =>
      (At.integrable_Q hd i).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (At.Q i))
      (F := fun s w => dens s i w) (F' := fun s w => -2 / s * kd s i w) (x₀ := t)
      (bound := fun _ => 4 / t * (Bc * max Em 0)) hε0 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hε0] with s hs
      obtain ⟨h1, h2⟩ := hball s hs
      exact hmeas _ (hdc s (lt_trans (half_pos ht.1) h1) h2.le)
    · exact At.integrable_Q (hdc t ht.1 ht.2.le) i
    · exact (hmeas _ (hkc t ht.1 ht.2.le)).const_mul _
    · refine (ae_restrict_iff' (At.Q_meas i)).2 (Eventually.of_forall fun w hw s hs => ?_)
      obtain ⟨h1, h2⟩ := hball s hs
      have hs0 : 0 < s := lt_trans (half_pos ht.1) h1
      have hbnd : |kd s i w| ≤ Bc * max Em 0 := by
        by_cases hz : h s ((At.c i).symm w) = 0
        · simp only [hkd, hkh s _ hs0 hz, zero_mul, abs_zero]
          exact mul_nonneg hBc0 (le_max_right _ _)
        obtain ⟨hzO, hlt⟩ := hne s _ hs0 hz
        have hzC : (At.c i).symm w ∈ Cset t₀ :=
          hWC t₀ _ ht₀.le hzO (hlt.le.trans (pow_le_pow_left₀ hs0.le h2.le 2))
        have he : e i w ≤ max Em 0 := by
          have := hEm w ⟨At.Q_sub i hw, hzC⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (he0 i w)] at this
          exact this.trans (le_max_left _ _)
        simp only [hkd, hkf, if_pos hzO, abs_mul (_ * _), abs_of_nonneg (he0 i w)]
        exact mul_le_mul (hBc _ (div_nonneg (hF0 _) (sq_nonneg _))) he (he0 i w) hBc0
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_two, abs_of_pos hs0]
      refine mul_le_mul ?_ hbnd (abs_nonneg _) (div_nonneg (by norm_num) ht.1.le)
      rw [div_le_div_iff₀ hs0 ht.1]
      linarith
    · exact integrable_const_iff.2 (Or.inr ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (At.Q_sub i)) (At.B_compact i).measure_lt_top⟩)
    · refine (ae_restrict_iff' (At.Q_meas i)).2 (Eventually.of_forall fun w _ s hs => ?_)
      obtain ⟨h1, _⟩ := hball s hs
      have hs0 : 0 < s := lt_trans (half_pos ht.1) h1
      by_cases hzO : (At.c i).symm w ∈ O
      · set a := F ((At.c i).symm w) with ha
        have hq : HasDerivAt (fun s : ℝ => a / s ^ 2) (-2 / s * (a / s ^ 2)) s := by
          have h3 := (hasDerivAt_const s a).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs0.ne')
          refine h3.congr_deriv ?_
          have := hs0.ne'
          field_simp
          ring
        have hcq : HasDerivAt (fun s : ℝ => chi (a / s ^ 2))
            (deriv chi (a / s ^ 2) * (-2 / s * (a / s ^ 2))) s :=
          ((chi_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp s hq
        have h4 := hcq.mul_const (e i w)
        have hev : (fun s => dens s i w) = fun s => chi (a / s ^ 2) * e i w := by
          funext s'
          simp only [hdens, hh, if_pos hzO, ← ha]
        rw [hev]
        refine h4.congr_deriv ?_
        simp only [hkd, hkf, if_pos hzO, ← ha]
        ring
      · have hev : (fun s => dens s i w) = fun _ => (0 : ℝ) := by
          funext s'
          simp only [hdens, hh, if_neg hzO, zero_mul]
        have hk0 : -2 / s * kd s i w = 0 := by
          simp only [hkd, hkf, if_neg hzO, zero_mul, mul_zero]
        show HasDerivAt (fun s => dens s i w) (-2 / s * kd s i w) s
        rw [hev, hk0]
        exact hasDerivAt_const s 0
  -- differential inequality
  have hineq : ∀ t ∈ Ioo (0 : ℝ) t₀, (2 - C₁ * t) * G t ≤ t * (-2 / t * At.I (kd t)) := by
    intro t ht
    obtain ⟨c1, c2, hgreen⟩ := At.green (h t) F O hO (hhs t ht.1 ht.2.le) hF (htsO t ht.1 ht.2.le)
    have hCt : C * t ≤ 1 / 16 := (mul_le_mul_of_nonneg_left ht.2.le hC0.le).trans ht₀C
    have hsmall : ∀ i, ∀ w ∈ Oc i, ‖W i w‖ ≤ t →
        (4 - 8 * C * ‖W i w‖) * e i w ≤ lap (F ∘ (At.c i).symm) w ∧
        (fderiv ℝ (F ∘ (At.c i).symm) w 1) ^ 2 +
            (fderiv ℝ (F ∘ (At.c i).symm) w Complex.I) ^ 2 ≤
          4 * ‖W i w‖ ^ 2 * (1 + 8 * C * ‖W i w‖) * e i w := by
      intro i w hw hWt
      have hCW : C * ‖W i w‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hWt hC0.le).trans (hCt.trans (by norm_num))
      exact chart_ineq Jc T hT hJs hJ2 K (convex_closedBall _ _) hKT N M' hN hM Lc CI hCI0 hCI
        v₀ hv₀K (U i) (Oc i) (hOco i) (hUs i) (hUK i) (hhol i) C
        (le_add_of_nonneg_right zero_le_one) w hw (W i) rfl hCW
    have hWF : ∀ i w, F ((At.c i).symm w) = ‖W i w‖ ^ 2 := fun i w => rfl
    have hWlt : ∀ i w, ‖W i w‖ ^ 2 ≤ t ^ 2 → ‖W i w‖ ≤ t := fun i w h' =>
      le_of_pow_le_pow_left₀ two_ne_zero ht.1.le h'
    have p1 : ∀ i, ∀ w ∈ (At.c i).target, (4 - 8 * C * t) * dens t i w ≤
        h t ((At.c i).symm w) * lap (F ∘ (At.c i).symm) w := by
      intro i w hw
      by_cases hz : h t ((At.c i).symm w) = 0
      · simp only [hdens, hz, zero_mul, mul_zero, le_refl]
      obtain ⟨hzO, hlt⟩ := hne t _ ht.1 hz
      rw [hWF] at hlt
      have hWt := hWlt i w hlt.le
      have h1 := (hsmall i w ⟨hw, hzO⟩ hWt).1
      have h2 : (4 - 8 * C * t) * e i w ≤ lap (F ∘ (At.c i).symm) w := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (he0 i w)) h1
        have := mul_le_mul_of_nonneg_left hWt (by linarith : (0 : ℝ) ≤ 8 * C)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (hh0 t ((At.c i).symm w))
      refine le_trans (le_of_eq ?_) h3
      simp only [hdens]
      ring
    have p2 : ∀ i, ∀ w ∈ (At.c i).target, 4 * (1 + 8 * C * t) * kd t i w ≤
        grad (h t ∘ (At.c i).symm) (F ∘ (At.c i).symm) w := by
      intro i w hw
      by_cases hzO : (At.c i).symm w ∈ O
      swap
      · have hn : (At.c i).symm w ∉ tsupport (h t) := fun h' => hzO (htsO t ht.1 ht.2.le h')
        have h1 : fderiv ℝ (h t ∘ (At.c i).symm) w = 0 := by
          rw [(At.vanish_near (h t) i hw hn).fderiv_eq]
          simp
        have h2 : kd t i w = 0 := by
          simp only [hkd, hkf, if_neg hzO, zero_mul]
        simp [grad, h1, h2]
      have hwOc : w ∈ Oc i := ⟨hw, hzO⟩
      set a := ‖W i w‖ ^ 2 / t ^ 2 with ha
      have hFat : DifferentiableAt ℝ (F ∘ (At.c i).symm) w :=
        (((hWs i).contDiffAt ((hOco i).mem_nhds hwOc)).norm_sq ℝ).differentiableAt (by simp)
      have hev : (h t ∘ (At.c i).symm) =ᶠ[𝓝 w]
          ((fun s : ℝ => chi (s / t ^ 2)) ∘ (F ∘ (At.c i).symm)) := by
        filter_upwards [(hOco i).mem_nhds hwOc] with x hx
        simp only [Function.comp_apply, hh, if_pos (show (At.c i).symm x ∈ O from hx.2)]
      have hψ : HasDerivAt (fun s : ℝ => chi (s / t ^ 2)) (deriv chi a * (1 / t ^ 2))
          ((F ∘ (At.c i).symm) w) :=
        ((chi_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp
          ((F ∘ (At.c i).symm) w) ((hasDerivAt_id _).div_const _)
      have hd : fderiv ℝ (h t ∘ (At.c i).symm) w =
          (deriv chi a * (1 / t ^ 2)) • fderiv ℝ (F ∘ (At.c i).symm) w := by
        rw [hev.fderiv_eq]
        exact (hψ.comp_hasFDerivAt w hFat.hasFDerivAt).fderiv
      have hgr : grad (h t ∘ (At.c i).symm) (F ∘ (At.c i).symm) w =
          (deriv chi a * (1 / t ^ 2)) * ((fderiv ℝ (F ∘ (At.c i).symm) w 1) ^ 2 +
            (fderiv ℝ (F ∘ (At.c i).symm) w Complex.I) ^ 2) := by
        simp only [grad, hd, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        ring
      have hkv : kd t i w = deriv chi a * a * e i w := by
        simp only [hkd, hkf, if_pos hzO, hWF, ← ha]
      rw [hgr, hkv]
      by_cases h0 : deriv chi a = 0
      · simp [h0]
      have ha1 : a ≤ 1 := by
        by_contra hn
        exact h0 (dchi_zero (not_le.1 hn).le)
      have hWt : ‖W i w‖ ≤ t := by
        rw [ha, div_le_one (pow_pos ht.1 2)] at ha1
        exact hWlt i w ha1
      have h1 := (hsmall i w hwOc hWt).2
      have h2 : (fderiv ℝ (F ∘ (At.c i).symm) w 1) ^ 2 +
          (fderiv ℝ (F ∘ (At.c i).symm) w Complex.I) ^ 2 ≤
          4 * ‖W i w‖ ^ 2 * (1 + 8 * C * t) * e i w := by
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) (he0 i w))
        · have := mul_le_mul_of_nonneg_left hWt (by linarith : (0 : ℝ) ≤ 8 * C)
          linarith
        · positivity
      have h3 : deriv chi a * (1 / t ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (dchi_nonpos a) (by positivity)
      have h4 := mul_le_mul_of_nonpos_left h2 h3
      refine le_trans (le_of_eq ?_) h4
      rw [ha]
      ring
    have q1 : (4 - 8 * C * t) * G t ≤
        At.I (fun i w => h t ((At.c i).symm w) * lap (F ∘ (At.c i).symm) w) := by
      have h1 := At.I_mono (d := fun i w => (4 - 8 * C * t) * dens t i w)
        (fun i => continuousOn_const.mul (hdc t ht.1 ht.2.le i)) c1 p1
      rwa [At.I_smul] at h1
    have q2 : 4 * (1 + 8 * C * t) * At.I (kd t) ≤
        At.I (fun i w => grad (h t ∘ (At.c i).symm) (F ∘ (At.c i).symm) w) := by
      have h1 := At.I_mono (d := fun i w => 4 * (1 + 8 * C * t) * kd t i w)
        (fun i => continuousOn_const.mul (hkc t ht.1 ht.2.le i)) c2 p2
      rwa [At.I_smul] at h1
    have htk : t * (-2 / t * At.I (kd t)) = -2 * At.I (kd t) := by
      have := ht.1.ne'
      field_simp
      ring
    rw [htk]
    set k' := At.I (kd t) with hk'
    set x := 8 * C * t with hx
    have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (by norm_num) hC0.le) ht.1.le
    have hCx : C₁ * t = 5 / 2 * x := by rw [hC₁, hx]; ring
    have h1 : (4 - x) * G t + 4 * (1 + x) * k' ≤ 0 := by linarith only [q1, q2, hgreen]
    have h2 : 2 * (1 + x) * ((2 - C₁ * t) * G t) ≤ (4 - x) * G t := by
      have h3 : 2 * (1 + x) * ((2 - C₁ * t) * G t) = (4 - x) * G t - 5 * (x ^ 2 * G t) := by
        rw [hCx]; ring
      have h4 : 0 ≤ x ^ 2 * G t := mul_nonneg (sq_nonneg _) (hG0 t)
      linarith only [h3, h4]
    have h5 : 2 * (1 + x) * ((2 - C₁ * t) * G t) ≤ 2 * (1 + x) * (-2 * k') := by
      have h6 : 2 * (1 + x) * (-2 * k') = -(4 * (1 + x) * k') := by ring
      linarith only [h1, h2, h6]
    exact le_of_mul_le_mul_left h5 (by linarith)
  -- monotonicity
  set g : ℝ → ℝ := fun s => G s * Real.exp (C₁ * s) / s ^ 2 with hg
  have hgd : ∀ s ∈ Ioo (0 : ℝ) t₀, ∃ d, 0 ≤ d ∧ HasDerivAt g d s := by
    intro s hs
    have h1 := hGd s hs
    set G' := -2 / s * At.I (kd s) with hG'
    have h2 : HasDerivAt (fun s => Real.exp (C₁ * s)) (Real.exp (C₁ * s) * C₁) s := by
      have := ((hasDerivAt_id s).const_mul C₁).exp
      simpa using this
    have h3 := (h1.mul h2).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.1.ne')
    refine ⟨_, ?_, h3⟩
    refine div_nonneg ?_ (sq_nonneg _)
    have h4 := hineq s hs
    have h5 : (G' * Real.exp (C₁ * s) + G s * (Real.exp (C₁ * s) * C₁)) * s ^ 2 -
        G s * Real.exp (C₁ * s) * ((2 : ℕ) * s ^ (2 - 1)) =
        Real.exp (C₁ * s) * s * (s * G' - (2 - C₁ * s) * G s) := by
      norm_num
      ring
    rw [h5]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hs.1.le) (sub_nonneg.2 h4)
  have hmono : MonotoneOn g (Ioo 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_)
    · obtain ⟨d, _, hd⟩ := hgd s hs
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨d, _, hd⟩ := hgd s hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨d, hd0, hd⟩ := hgd s hs
      rw [hd.deriv]
      exact hd0
  -- lower density at `z₀`
  have hlower : ∃ η > 0, ∀ s, 0 < s → s < η → s < t₀ → κ * s ^ 2 ≤ G s := by
    have hck : At.c k = chartAt ℂ z₀ := by
      show chartAt ℂ (At.p k) = chartAt ℂ z₀
      rw [hk]
    set w₀ := chartAt ℂ z₀ z₀ with hw₀
    have hw₀t : w₀ ∈ (At.c k).target := by
      rw [hck]; exact mem_chart_target ℂ z₀
    have hw₀z : (At.c k).symm w₀ = z₀ := by
      rw [hck, hw₀]; exact (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
    have hz₀O : z₀ ∈ O :=
      ⟨hz₀, hzU.1, by rw [mem_preimage, ← hv₀def]; exact Metric.mem_ball_self hρ0⟩
    have hw₀O : w₀ ∈ Oc k := ⟨hw₀t, by rw [mem_preimage, hw₀z]; exact hz₀O⟩
    have hUw₀ : U k w₀ = v₀ := by simp only [hUdef, hw₀z, ← hv₀def]
    have hWw₀ : W k w₀ = 0 := by simp only [hWdef, hUw₀, sub_self, map_zero]
    set DW := fderiv ℝ (W k) w₀ with hDW
    have hWd : HasFDerivAt (W k) DW w₀ :=
      (((hWs k).contDiffAt ((hOco k).mem_nhds hw₀O)).differentiableAt (by simp)).hasFDerivAt
    set P := fderiv ℝ (U k) w₀ 1 with hP
    set a := DW 1 with hadef
    have haP : a = Λ P := hWv k w₀ hw₀O 1
    have hb : DW Complex.I = rot a := by
      rw [hDW, hWv k w₀ hw₀O, hhol k w₀ hw₀O, hUw₀, ← hP, haP, hΛ,
        lam_rot Lc (Jc v₀) P (hJ2 _ (hKT hv₀K) P)]
    have ha0 : a ≠ 0 := by
      intro h0
      have hP0 : P = 0 := by
        have h1 := le_lam Lc (Jc v₀) CI hCI0 hCI P
        rw [← hΛ, ← haP, h0, norm_zero, mul_zero] at h1
        exact norm_le_zero_iff.1 h1
      have hQ0 : fderiv ℝ (U k) w₀ Complex.I = 0 := by
        rw [hhol k w₀ hw₀O, ← hP, hP0, map_zero]
      have hU0 : ∀ v : ℂ, fderiv ℝ (U k) w₀ v = 0 := by
        intro v
        have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
          apply Complex.ext <;> simp
        rw [hv, map_add, _root_.map_smul, _root_.map_smul, ← hP, hP0, hQ0, smul_zero, smul_zero,
          add_zero]
      have hsymm : ∀ v : ℂ, (show ℂ from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c k).symm w₀ v) = v := by
        intro v
        have h1 := mfderiv_symm_mul S (At.p k) hw₀t v
        have h2 : (chartAt ℂ ((At.c k).symm w₀) ∘ (At.c k).symm) =ᶠ[𝓝 w₀] id := by
          rw [hw₀z, ← hck]
          filter_upwards [(At.c k).open_target.mem_nhds hw₀t] with x hx
          exact (At.c k).right_inv hx
        have h3 : deriv (chartAt ℂ ((At.c k).symm w₀) ∘ (At.c k).symm) w₀ = 1 := by
          rw [h2.deriv_eq, deriv_id]
        change (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c k).symm w₀ v) =
          deriv (chartAt ℂ ((At.c k).symm w₀) ∘ (At.c k).symm) w₀ * v at h1
        rw [h1, h3, one_mul]
      have hdf0 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c k).symm w₀) v : E) = 0 := by
        intro v
        have h1 := hchain k w₀ hw₀O v
        rw [hU0 v, hcomp k w₀ hw₀t] at h1
        have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c k).symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c k).symm w₀ v) : E) = 0 := by
          have h3 := symm_chartD x₀ hw₀O.2.2.1 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c k).symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (At.c k).symm w₀ v))
          rw [← h1, map_zero] at h3
          exact h3.symm
        refine Eq.trans ?_ h2
        exact congrArg (fun u : ℂ => (show E from
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ((At.c k).symm w₀) u)) (hsymm v).symm
      apply hdf
      have h4 : (At.c k).symm w₀ = z₀ := hw₀z
      rw [h4] at hdf0
      exact ContinuousLinearMap.ext fun v => hdf0 v
    have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hDWn : ∀ u : ℂ, ‖DW u‖ = ‖u‖ * ‖a‖ := by
      intro u
      have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
        apply Complex.ext <;> simp
      have h1 : DW u = u.re • a + u.im • rot a := by
        conv_lhs => rw [hu]
        rw [map_add, _root_.map_smul, _root_.map_smul, hb]
      have h2 : ‖DW u‖ ^ 2 = (‖u‖ * ‖a‖) ^ 2 := by
        rw [h1, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_rot,
          norm_smul, norm_smul, norm_rot, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
        ring
      have h3 := (sq_eq_sq_iff_abs_eq_abs _ _).1 h2
      rwa [abs_norm, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h3
    have he₀ : e k w₀ = ‖a‖ ^ 2 := by
      simp only [hedef, ← hDW, ← hadef, hb, norm_rot]
      ring
    have hev1 : ∀ᶠ x in 𝓝 w₀, ‖W k x - W k w₀ - DW (x - w₀)‖ ≤ ‖a‖ / 2 * ‖x - w₀‖ :=
      hWd.isLittleO.def (half_pos han)
    have hev2 : ∀ᶠ x in 𝓝 w₀, ‖a‖ ^ 2 / 2 < e k x := by
      refine ((hec k).continuousAt ((hOco k).mem_nhds hw₀O)).eventually (lt_mem_nhds ?_)
      rw [he₀]
      exact half_lt_self (pow_pos han 2)
    have hev3 : ∀ᶠ x in 𝓝 w₀, x ∈ Oc k := (hOco k).mem_nhds hw₀O
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hev1.and (hev2.and hev3))
    refine ⟨3 * ‖a‖ * ρ₀, mul_pos (mul_pos (by norm_num) han) hρ₀, fun s hs hsη hst => ?_⟩
    set rr := s / (3 * ‖a‖) with hrr
    have hrr0 : 0 < rr := div_pos hs (mul_pos (by norm_num) han)
    have hrrρ : rr ≤ ρ₀ := by
      rw [hrr, div_le_iff₀ (mul_pos (by norm_num) han)]
      linarith
    have hD : Metric.ball w₀ rr ⊆ Metric.closedBall w₀ ρ₀ :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrrρ)
    have hDt : Metric.closedBall w₀ ρ₀ ⊆ (At.c k).target := fun x hx => (hsub hx).2.2.1
    have hint : IntegrableOn (dens s k) (Metric.ball w₀ rr) :=
      (((hdc s hs hst.le k).mono hDt).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set hD
    have h1 := At.chart_le_I (hdconf s hs) (hdc s hs hst.le) (fun i w _ => hdpos s i w) k
      (Metric.ball w₀ rr) Metric.isOpen_ball (hD.trans hDt) hint
    have h2 : ∀ x ∈ Metric.ball w₀ rr, chi (1 / 4) * (‖a‖ ^ 2 / 2) ≤ dens s k x := by
      intro x hx
      obtain ⟨b1, b2, b3⟩ := hsub (hD hx)
      have hxr : ‖x - w₀‖ ≤ rr := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le
      rw [hWw₀, sub_zero] at b1
      have hWx : ‖W k x‖ ≤ s / 2 := by
        have h3 : ‖W k x‖ ≤ ‖W k x - DW (x - w₀)‖ + ‖DW (x - w₀)‖ := by
          have h4 := norm_add_le (W k x - DW (x - w₀)) (DW (x - w₀))
          rwa [sub_add_cancel] at h4
        have h5 : ‖a‖ * rr = s / 3 := by
          rw [hrr]
          have := han.ne'
          field_simp
          ring
        rw [hDWn] at h3
        have h6 := mul_le_mul_of_nonneg_left hxr (norm_nonneg a)
        rw [h5] at h6
        have h7 : ‖x - w₀‖ * ‖a‖ = ‖a‖ * ‖x - w₀‖ := mul_comm _ _
        have h8 : ‖a‖ / 2 * ‖x - w₀‖ = ‖a‖ * ‖x - w₀‖ / 2 := by ring
        rw [h7] at h3
        rw [h8] at b1
        linarith only [h3, h6, b1]
      have hFx : F ((At.c k).symm x) / s ^ 2 ≤ 1 / 4 := by
        have h3 : F ((At.c k).symm x) = ‖W k x‖ ^ 2 := rfl
        rw [h3, div_le_iff₀ (pow_pos hs 2)]
        have h4 := pow_le_pow_left₀ (norm_nonneg _) hWx 2
        have h5 : (s / 2) ^ 2 = 1 / 4 * s ^ 2 := by ring
        rwa [h5] at h4
      have h3 : chi (1 / 4) ≤ h s ((At.c k).symm x) := by
        simp only [hh, if_pos (show (At.c k).symm x ∈ O from b3.2)]
        exact chi_anti hFx
      exact mul_le_mul h3 b2.le (by positivity) (hh0 _ _)
    have h3 : ∫ _ in Metric.ball w₀ rr, chi (1 / 4) * (‖a‖ ^ 2 / 2) ≤
        ∫ x in Metric.ball w₀ rr, dens s k x :=
      setIntegral_mono_on (integrableOn_const.2 (Or.inr measure_ball_lt_top)) hint
        measurableSet_ball h2
    have h4 : (volume (Metric.ball w₀ rr)).toReal = rr ^ 2 * Real.pi := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hrr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [setIntegral_const, h4, smul_eq_mul] at h3
    have h5 : rr ^ 2 * Real.pi * (chi (1 / 4) * (‖a‖ ^ 2 / 2)) = κ * s ^ 2 := by
      rw [hrr, hκdef]
      have := han.ne'
      field_simp
      ring
    rw [h5] at h3
    exact h3.trans h1
  have hkey : κ * t₁ ^ 2 * Real.exp (-(C₁ * t₁)) ≤ G t₁ := by
    obtain ⟨η, hη, hlow'⟩ := hlower
    set s := min η t₁ / 2 with hs
    have hs0 : 0 < s := half_pos (lt_min hη ht₁)
    have hsη : s < η := lt_of_lt_of_le (half_lt_self (lt_min hη ht₁)) (min_le_left _ _)
    have hst₁ : s < t₁ := lt_of_lt_of_le (half_lt_self (lt_min hη ht₁)) (min_le_right _ _)
    have h1 : κ ≤ g s := by
      have h2 := hlow' s hs0 hsη (hst₁.trans ht₁t₀)
      simp only [hg]
      rw [le_div_iff₀ (pow_pos hs0 2)]
      refine h2.trans (le_mul_of_one_le_right (hG0 s) (Real.one_le_exp ?_))
      exact mul_nonneg (mul_nonneg (by norm_num) hC0.le) hs0.le
    have h2 := h1.trans (hmono ⟨hs0, hst₁.trans ht₁t₀⟩ ⟨ht₁, ht₁t₀⟩ hst₁.le)
    simp only [hg] at h2
    rw [le_div_iff₀ (pow_pos ht₁ 2)] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(C₁ * t₁))).le
    have h4 : G t₁ * Real.exp (C₁ * t₁) * Real.exp (-(C₁ * t₁)) = G t₁ := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [h4] at h3
  -- comparison with the surface energy
  have hupper : ENNReal.ofReal (G t₁) ≤ ENNReal.ofReal KE * surfaceEnergy J S f A := by
    set V : Fin At.n → Set ℂ := fun i => At.Q i ∩ ((At.c i).target ∩ (At.c i).symm ⁻¹' A)
      with hV
    have hVm : ∀ i, MeasurableSet (V i) := fun i =>
      (At.Q_meas i).inter ((At.c i).isOpen_inter_preimage_symm hA.isOpen).measurableSet
    have hVQ : ∀ i, V i ⊆ At.Q i := fun i => inter_subset_left
    have hpiece : ∀ i, ENNReal.ofReal (∫ w in At.Q i, dens t₁ i w) ≤
        ENNReal.ofReal KE * localEnergy J (f ∘ (At.c i).symm) (V i) := by
      intro i
      rw [ofReal_integral_eq_lintegral_ofReal (At.integrable_Q (hdc t₁ ht₁ ht₁t₀.le) i)
        (Eventually.of_forall fun w => hdpos t₁ i w)]
      have hle : ∫⁻ w in At.Q i, ENNReal.ofReal (dens t₁ i w) ≤
          ∫⁻ w in At.Q i, (V i).indicator (fun w => ENNReal.ofReal KE *
            ENNReal.ofReal (energyDensity J (f ∘ (At.c i).symm) w)) w := by
        refine setLIntegral_mono' (At.Q_meas i) fun w hw => ?_
        by_cases hz : h t₁ ((At.c i).symm w) = 0
        · simp [hdens, hz]
        obtain ⟨hzO, _⟩ := hne t₁ _ ht₁ hz
        have hwV : w ∈ V i := ⟨hw, At.Q_target i hw, hzO.1⟩
        rw [indicator_of_mem hwV, ← ENNReal.ofReal_mul hKE.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : dens t₁ i w ≤ e i w := mul_le_of_le_one_left (he0 i w) (hh1 _ _)
        exact h1.trans (hed i w ⟨At.Q_target i hw, hzO⟩)
      refine hle.trans (le_of_eq ?_)
      rw [lintegral_indicator (hVm i), Measure.restrict_restrict (hVm i),
        inter_eq_left.2 (hVQ i), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    have hsurf : ∑ i, localEnergy J (f ∘ (At.c i).symm) (V i) ≤ surfaceEnergy J S f A := by
      set V' : S.carrier → Set ℂ := Function.extend At.p V (fun _ => ∅) with hV'
      have hV'p : ∀ i, V' (At.p i) = V i := fun i => At.inj.extend_apply _ _ i
      have hsum : ∑ z ∈ Finset.univ.image At.p, localEnergy J (f ∘ (chartAt ℂ z).symm) (V' z) =
          ∑ i, localEnergy J (f ∘ (At.c i).symm) (V i) := by
        rw [Finset.sum_image fun a _ b _ hab => At.inj hab]
        exact Finset.sum_congr rfl fun i _ => by rw [hV'p]
      rw [← hsum]
      unfold surfaceEnergy
      refine le_iSup_of_le (Finset.univ.image At.p) (le_iSup_of_le V' (le_iSup_of_le ?_
        (le_iSup_of_le ?_ le_rfl)))
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
        rw [hV'p]
        refine ⟨hVm i, fun w hw => At.Q_target i hw.1, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact hw.2.2
      · intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        show Disjoint ((chartAt ℂ (At.p i)).symm '' V' (At.p i))
          ((chartAt ℂ (At.p j)).symm '' V' (At.p j))
        rw [hV'p, hV'p]
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hww⟩
        exact hab (congrArg At.p (At.piece_unique hw.1 hw'.1 hww.symm))
    have hGs : ENNReal.ofReal (G t₁) = ∑ i, ENNReal.ofReal (∫ w in At.Q i, dens t₁ i w) :=
      ENNReal.ofReal_sum_of_nonneg fun i _ =>
        setIntegral_nonneg (At.Q_meas i) fun w _ => hdpos t₁ i w
    rw [hGs]
    refine (Finset.sum_le_sum fun i _ => hpiece i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_left' hsurf _
  have hfin : ENNReal.ofReal KE *
      ENNReal.ofReal (κ * t₁ ^ 2 * Real.exp (-(C₁ * t₁)) / KE) ≤
      ENNReal.ofReal KE * surfaceEnergy J S f A := by
    refine le_trans ?_ hupper
    rw [← ENNReal.ofReal_mul hKE.le, mul_div_cancel₀ _ hKE.ne']
    exact ENNReal.ofReal_le_ofReal hkey
  exact (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.2 hKE).ne' ENNReal.ofReal_ne_top).1 hfin

/-! ### The energy gap -/

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
      ∃ δ : ℝ, 0 < δ ∧ ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
        IsHolomorphicOnNormalization J S (id : S.carrier → S.carrier) f →
        ∀ A : Set S.carrier, IsClopen A → IsConnected A →
          (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) →
          ENNReal.ofReal δ ≤ surfaceEnergy J S f A := by
  intro E X _ _ _ _ M J
  classical
  haveI := M.symp.manifold
  haveI := M.compact
  choose Ux hUo hxU δ hδ0 hδ using local_gap M J
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Ux hUo
    (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  set vals : Finset ℝ := insert 1 (t.image δ) with hvals
  have hne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hpos : 0 < vals.min' hne := by
    have h := vals.min'_mem hne
    rcases Finset.mem_insert.1 h with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.1 h1
      rw [← hx]; exact hδ0 x
  refine ⟨vals.min' hne, hpos, fun S f hol A hA hAc hnc => ?_⟩
  obtain ⟨z₀, hz₀, hdf⟩ := exists_mfderiv_ne S f hol.1 A hA hAc hnc
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht (mem_univ (f z₀)))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hδ x S f hol A hA z₀ hz₀ hx hdf)
  exact vals.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hxt))

end ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic
