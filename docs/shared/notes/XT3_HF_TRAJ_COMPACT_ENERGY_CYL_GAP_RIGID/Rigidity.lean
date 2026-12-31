import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.AnalysisHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.CylinderLift

/-!
# Local tubular rigidity of finite-energy autonomous vertex Floer cylinders

Combines the orbit-frame lift (`CylinderLift`), Poincaré scalar potential and rectangle Stokes
identity (`PoincareLemma`, `RectangleStokes`), pure real-analysis helpers (`AnalysisHelpers`),
finite Floer energy, and `-∞` asymptotic convergence to show that any finite-energy autonomous
Floer cylinder staying inside `T.N` around `γ₀.angleLoop` has zero energy density everywhere and
therefore equals `γ₀.angleLoop` identically.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
/-- A smooth curve `γ : ℝ → X` whose derivative vanishes everywhere is constant. -/
theorem constant_of_mfderiv_eq_zero {M : GW.ClosedSymplectic E X} {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hzero : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ) = 0) :
    ∀ s₁ s₂ : ℝ, γ s₁ = γ s₂ := by
  letI := M.symp.manifold
  have hloc : IsLocallyConstant γ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s0
    set c := extChartAt 𝓘(ℝ, E) (γ s0)
    have hopen : IsOpen (γ ⁻¹' c.source) :=
      hγ.continuous.isOpen_preimage c.source (isOpen_extChartAt_source (γ s0))
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen s0 (mem_extChartAt_source (γ s0))
    filter_upwards [Metric.ball_mem_nhds s0 hδ] with s hs
    have hdiff : ∀ t ∈ Metric.ball s0 δ, HasDerivAt (fun r => c (γ r)) 0 t := by
      intro t ht
      have hsrc : γ t ∈ (chartAt E (γ s0)).source := by
        rw [← extChartAt_source 𝓘(ℝ, E)]; exact hsub ht
      have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t) :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hsrc).mdifferentiableAt
          (by exact_mod_cast le_top)
      have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
        hγ.contMDiffAt.mdifferentiableAt (by exact_mod_cast le_top)
      have hcomp := (hasMFDerivAt_iff_hasFDerivAt.mp (hc.hasMFDerivAt.comp t hγt.hasMFDerivAt)).hasDerivAt
      refine hcomp.congr_deriv ?_
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) = 0
      rw [hzero t, map_zero]
    have hconv : Convex ℝ (Metric.ball s0 δ) := convex_ball s0 δ
    have hceq : c (γ s) = c (γ s0) :=
      hconv.is_const_of_fderivWithin_eq_zero
        (fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hdiff t ht).hasFDerivAt.fderiv]
          exact ContinuousLinearMap.ext fun r => by simp) hs (Metric.mem_ball_self hδ)
    exact c.injOn (hsub hs) (mem_extChartAt_source (γ s0)) hceq
  exact fun s₁ s₂ => hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s₁) (mem_univ s₂)

/-- Local tubular rigidity for a single fixed orbit `γ0` with its `OrbitTubeData`. -/
theorem rigid_for_orbit {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (D : VertexFlowData σ v) (γ0 : UncappedOrbit σ v)
    (T : OrbitTubeData D (γ0.loop 0))
    {u : AN.Cylinder → X}
    (hu_cyl : IsAutonomousVertexFloerCylinder σ v u)
    (hu_bot : AN.TendstoLoopUniformly u γ0.angleLoop atBot)
    (hu_energy : AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
      (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤)
    (hu_close : ∀ (t : AN.AngleCircle) (s : ℝ), (u (t, s), γ0.angleLoop t) ∈ T.N) :
    ∀ (t : AN.AngleCircle) (s : ℝ), u (t, s) = γ0.angleLoop t := by
  letI := M.symp.manifold
  letI := M.hausdorff
  haveI : T2Space E := t2_normed E
  haveI : T2Space ℝ := t2_normed ℝ
  let x0 := γ0.loop 0
  let c0 := extChartAt 𝓘(ℝ, E) x0
  let y0 := c0 x0
  let U : ℝ × ℝ → X := fun q => u ((q.1 : AN.AngleCircle), q.2)
  let Ψ : E → E := fun y => c0 (D.phi 1 (c0.symm y))
  let dens : ℝ × ℝ → ℝ := fun q =>
    AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v) U q.1 q.2
  -- Lift `u` into `Metric.ball y0 T.r1`
  obtain ⟨f, hf_cd, hf_ball, hf_bdry, hdens_eq, hcoerc⟩ :=
    cylinder_lift_properties D γ0 T hu_cyl hu_close
  -- Build local scalar potential `f_pot` on `Metric.ball y0 T.r1` via Poincaré lemma
  have hω_cd : ContDiffOn ℝ ∞ (chartSympForm M x0) (Metric.ball y0 T.r0) :=
    (contDiffOn_chartSympForm M x0).mono T.hball0
  have hω_skew : ∀ y ∈ Metric.ball y0 T.r0, ∀ a b,
      chartSympForm M x0 y a b = -chartSympForm M x0 y b a :=
    fun y _ a b => chartSympForm_skew M x0 y a b
  have hω_closed : ∀ y ∈ Metric.ball y0 T.r0, ∀ a b d,
      fderiv ℝ (chartSympForm M x0) y a b d +
      fderiv ℝ (chartSympForm M x0) y b d a +
      fderiv ℝ (chartSympForm M x0) y d a b = 0 :=
    fun y hy a b d => chartSympForm_closed M x0 (T.hball0 hy) a b d
  obtain ⟨f_pot, hf_pot0, hf_pot_cont, hf_pot_deriv⟩ :=
    exists_pullback_potential y0 (chartSympForm M x0) T.hr1_lt.le hω_cd hω_skew hω_closed
      Ψ T.hPsi_cd (T.hPsi_maps.mono_left Metric.ball_subset_closedBall) T.hPsi_symp
  -- Continuity of `f`, `fderiv ℝ f`, and `dens (2π τ, s)`
  have hU_prod_open : IsOpen (T.U ×ˢ (univ : Set ℝ)) := T.hU_open.prod isOpen_univ
  have hf'_cont : ContinuousOn (fderiv ℝ f) (T.U ×ˢ univ) :=
    (hf_cd.fderiv_of_isOpen hU_prod_open (m := 1) (by norm_num)).continuousOn
  have hft_cont : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ f q (1, 0)) (T.U ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hf'_cont
  have hfs_cont : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ f q (0, 1)) (T.U ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hf'_cont
  have hdens_2pi_cont : ContinuousOn (fun q : ℝ × ℝ => 2 * Real.pi * dens (2 * Real.pi * q.1, q.2))
      (T.U ×ˢ univ) := by
    let bas := Module.finBasis ℝ E
    have h1 : ContinuousOn (fun q : ℝ × ℝ =>
        chartSympForm M x0 (f q) (fderiv ℝ f q (0, 1)) (fderiv ℝ f q (1, 0))) (T.U ×ˢ univ) := by
      have heq : (fun q : ℝ × ℝ =>
          chartSympForm M x0 (f q) (fderiv ℝ f q (0, 1)) (fderiv ℝ f q (1, 0))) =
          fun q => ∑ i, ∑ j,
            ((bas.coord i).toContinuousLinearMap (fderiv ℝ f q (0, 1)) *
              (bas.coord j).toContinuousLinearMap (fderiv ℝ f q (1, 0))) *
              chartSympForm M x0 (f q) (bas i) (bas j) := by
        funext q
        conv_lhs => rw [← bas.sum_repr (fderiv ℝ f q (0, 1)), ← bas.sum_repr (fderiv ℝ f q (1, 0))]
        simp only [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply, _root_.map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
        ring
      rw [heq]
      refine continuousOn_finset_sum Finset.univ fun i _ =>
        continuousOn_finset_sum Finset.univ fun j _ => ?_
      have hci : ContinuousOn (fun q : ℝ × ℝ => (bas.coord i).toContinuousLinearMap (fderiv ℝ f q (0, 1)))
          (T.U ×ˢ univ) :=
        (bas.coord i).toContinuousLinearMap.continuous.comp_continuousOn hfs_cont
      have hcj : ContinuousOn (fun q : ℝ × ℝ => (bas.coord j).toContinuousLinearMap (fderiv ℝ f q (1, 0)))
          (T.U ×ˢ univ) :=
        (bas.coord j).toContinuousLinearMap.continuous.comp_continuousOn hft_cont
      have hBij : ContinuousOn (fun z => chartSympForm M x0 z (bas i) (bas j)) (Metric.ball y0 T.r0) :=
        ((hω_cd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
      exact (hci.mul hcj).mul
        (hBij.comp hf_cd.continuousOn fun q hq =>
          Metric.ball_subset_ball T.hr1_lt.le (hf_ball q.1 hq.1 q.2))
    exact h1.congr fun q hq => hdens_eq q.1 hq.1 q.2
  -- Extract vanishing slice sequences `a_k ≤ -k` and `b_k ≥ k` from `hu_energy < ⊤`
  let g : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..1, ‖fderiv ℝ f (τ, s) (1, 0)‖ ^ 2
  have hg_nn : ∀ s, 0 ≤ g s := fun s =>
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hg_fin : (∫⁻ s : ℝ, ENNReal.ofReal (g s)) < ⊤ := by
    have hcont_d : ContinuousOn dens (Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ) := by
      have hscale : ContinuousOn (fun q : ℝ × ℝ => (q.1 / (2 * Real.pi), q.2))
          (Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ) :=
        (continuousOn_fst.div_const (2 * Real.pi)).prod continuousOn_snd
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1 / (2 * Real.pi), q.2))
          (Ico (0 : ℝ) (2 * Real.pi) ×ˢ univ) (T.U ×ˢ univ) := fun q hq =>
        ⟨T.hIcc_sub ⟨div_nonneg hq.1.1 h2pi_pos.le,
          (div_le_one h2pi_pos).mpr hq.1.2.le⟩, mem_univ q.2⟩
      have hc := (hdens_2pi_cont.comp hscale hmaps).div_const (2 * Real.pi)
      refine hc.congr fun q _ => ?_
      have hmul : 2 * Real.pi * (q.1 / (2 * Real.pi)) = q.1 := by field_simp
      dsimp only [Function.comp_def]
      rw [hmul, mul_div_cancel_left₀ _ h2pi_pos.ne']
    have htonelli :
        (∫⁻ s : ℝ, ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (dens (t, s))) =
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v) U :=
      lintegral_Ico_prod_univ_swap dens hcont_d
    have hslice_le : ∀ s : ℝ,
        ENNReal.ofReal (T.c1 / (2 * Real.pi) * g s) ≤
        ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (dens (t, s)) := by
      intro s
      have hcont_s : ContinuousOn (fun τ => dens (2 * Real.pi * τ, s)) (Icc 0 1) := by
        have hc := (hdens_2pi_cont.comp (continuousOn_id.prod continuousOn_const)
          fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ s⟩).div_const (2 * Real.pi)
        exact hc.congr fun τ _ => by dsimp; rw [mul_div_cancel_left₀ _ h2pi_pos.ne']
      have hcont_t : ContinuousOn (fun t => dens (t, s)) (Icc 0 (2 * Real.pi)) := by
        have hc := hcont_s.comp
          (continuousOn_id.div_const (2 * Real.pi) : ContinuousOn _ (Icc 0 (2 * Real.pi)))
          fun t ht => ⟨div_nonneg ht.1 h2pi_pos.le, (div_le_one h2pi_pos).mpr ht.2⟩
        exact hc.congr fun t _ => by dsimp; rw [mul_div_cancel₀ t h2pi_pos.ne']
      have hnn_t : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ dens (t, s) :=
        fun t _ => (autonomous_density_identities hu_cyl t s).2.2.2.2
      rw [lintegral_Ico_eq_ofReal_intervalIntegral h2pi_pos.le hcont_t hnn_t]
      apply ENNReal.ofReal_le_ofReal
      have hchg : (∫ t in (0 : ℝ)..(2 * Real.pi), dens (t, s)) =
          (2 * Real.pi) * ∫ τ in (0 : ℝ)..1, dens (2 * Real.pi * τ, s) := by
        have h := intervalIntegral.integral_comp_mul_left (fun t => dens (t, s))
          (a := (0 : ℝ)) (b := 1) h2pi_pos.ne'
        rw [mul_zero, mul_one] at h
        have h2 := congrArg (fun r => (2 * Real.pi) * r) h
        dsimp only at h2
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at h2
        exact h2.symm
      rw [hchg]
      have hmono : T.c1 / (2 * Real.pi) ^ 2 * g s ≤ ∫ τ in (0 : ℝ)..1, dens (2 * Real.pi * τ, s) := by
        dsimp only [g]
        rw [← intervalIntegral.integral_const_mul]
        have hint_lhs : IntervalIntegrable
            (fun τ => T.c1 / (2 * Real.pi) ^ 2 * ‖fderiv ℝ f (τ, s) (1, 0)‖ ^ 2) volume 0 1 :=
          (continuousOn_const.mul ((hft_cont.comp (continuousOn_id.prod continuousOn_const)
            fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ s⟩).norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
        refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
          (hcont_s.intervalIntegrable_of_Icc zero_le_one) fun τ hτ => hcoerc τ hτ s
      have hmul := mul_le_mul_of_nonneg_left hmono h2pi_pos.le
      calc T.c1 / (2 * Real.pi) * g s
          = (2 * Real.pi) * (T.c1 / (2 * Real.pi) ^ 2 * g s) := by
              have hne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
              field_simp; ring
        _ ≤ (2 * Real.pi) * ∫ τ in (0 : ℝ)..1, dens (2 * Real.pi * τ, s) := hmul
    have hconst_pos : 0 < T.c1 / (2 * Real.pi) := div_pos T.hc1 h2pi_pos
    have hlt_mul : ENNReal.ofReal (T.c1 / (2 * Real.pi)) * (∫⁻ s : ℝ, ENNReal.ofReal (g s)) < ⊤ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc (∫⁻ s : ℝ, ENNReal.ofReal (T.c1 / (2 * Real.pi)) * ENNReal.ofReal (g s))
          = ∫⁻ s : ℝ, ENNReal.ofReal (T.c1 / (2 * Real.pi) * g s) := by
            congr 1; ext s; rw [ENNReal.ofReal_mul hconst_pos.le]
        _ ≤ ∫⁻ s : ℝ, ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (dens (t, s)) :=
            lintegral_mono hslice_le
        _ = AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v) U := htonelli
        _ < ⊤ := hu_energy
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hconst_pos).ne'] at hlt_mul
    exact lt_irrefl ⊤ hlt_mul
  obtain ⟨a, b, ha_le, hb_ge, ha_tend, hb_tend⟩ := exists_vanishing_slices hg_nn hg_fin
  -- Show local action `Act(s) → 0` along any sequence with `g(s_k) → 0`
  let Act : ℝ → ℝ := fun s =>
    (∫ τ in (0 : ℝ)..1, conePrimitive y0 (chartSympForm M x0) (f (τ, s)) (fderiv ℝ f (τ, s) (1, 0))) +
    f_pot (f (1, s))
  obtain ⟨hlam_diff, _⟩ := hasFDerivAt_conePrimitive y0 (chartSympForm M x0) hω_cd
  have hlam_cont : ContinuousOn (conePrimitive y0 (chartSympForm M x0)) (Metric.ball y0 T.r0) :=
    fun z hz => (hlam_diff z hz).continuousAt.continuousWithinAt
  obtain ⟨Clam, hClam⟩ := (isCompact_closedBall y0 T.r1).exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hlam_cont.mono (Metric.closedBall_subset_ball T.hr1_lt)))
  have hAct_tend : ∀ seq : ℕ → ℝ, Tendsto (fun k => g (seq k)) atTop (𝓝 0) →
      Tendsto (fun k => Act (seq k)) atTop (𝓝 0) := by
    intro seq hseq
    have hL1 : Tendsto (fun k => ∫ τ in (0 : ℝ)..1, ‖fderiv ℝ f (τ, seq k) (1, 0)‖) atTop (𝓝 0) :=
      tendsto_L1_of_L2_zero
        (fun k => (hft_cont.comp (continuousOn_id.prod continuousOn_const)
          fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ _⟩).norm)
        (fun _ _ => norm_nonneg _) hseq
    have hTerm1 : Tendsto (fun k =>
        ∫ τ in (0 : ℝ)..1, conePrimitive y0 (chartSympForm M x0) (f (τ, seq k))
          (fderiv ℝ f (τ, seq k) (1, 0))) atTop (𝓝 0) := by
      have hbound : ∀ k, ‖∫ τ in (0 : ℝ)..1, conePrimitive y0 (chartSympForm M x0) (f (τ, seq k))
          (fderiv ℝ f (τ, seq k) (1, 0))‖ ≤
          max Clam 0 * ∫ τ in (0 : ℝ)..1, ‖fderiv ℝ f (τ, seq k) (1, 0)‖ := by
        intro k
        have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
          (f := fun τ => conePrimitive y0 (chartSympForm M x0) (f (τ, seq k))
            (fderiv ℝ f (τ, seq k) (1, 0)))
        refine hle.trans ?_
        rw [← intervalIntegral.integral_const_mul]
        have hlam_f_cont : ContinuousOn (fun τ : ℝ =>
            conePrimitive y0 (chartSympForm M x0) (f (τ, seq k)) (fderiv ℝ f (τ, seq k) (1, 0)))
            (Icc 0 1) :=
          isBoundedBilinearMap_apply.continuous.comp_continuousOn
            ((hlam_cont.comp (hf_cd.continuousOn.comp (continuousOn_id.prod continuousOn_const)
              fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ _⟩)
              fun τ hτ => Metric.ball_subset_ball T.hr1_lt.le (hf_ball τ (T.hIcc_sub hτ) _)).prod
              (hft_cont.comp (continuousOn_id.prod continuousOn_const)
                fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ _⟩))
        refine intervalIntegral.integral_mono_on zero_le_one
          (hlam_f_cont.norm.intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul ((hft_cont.comp (continuousOn_id.prod continuousOn_const)
            fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ _⟩).norm)).intervalIntegrable_of_Icc
            zero_le_one) fun τ hτ => ?_
        have hnorm_lam : ‖conePrimitive y0 (chartSympForm M x0) (f (τ, seq k))‖ ≤ Clam := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
            hClam _ (Metric.ball_subset_closedBall (hf_ball τ (T.hIcc_sub hτ) _))
        calc ‖conePrimitive y0 (chartSympForm M x0) (f (τ, seq k)) (fderiv ℝ f (τ, seq k) (1, 0))‖
            ≤ ‖conePrimitive y0 (chartSympForm M x0) (f (τ, seq k))‖ * ‖fderiv ℝ f (τ, seq k) (1, 0)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Clam 0 * ‖fderiv ℝ f (τ, seq k) (1, 0)‖ :=
              mul_le_mul_of_nonneg_right (hnorm_lam.trans (le_max_left _ _)) (norm_nonneg _)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hbound (tendsto_const_mul_zero (max Clam 0) hL1))
    have hdisp : Tendsto (fun k => ‖Ψ (f (1, seq k)) - f (1, seq k)‖) atTop (𝓝 0) := by
      have hle : ∀ k, ‖Ψ (f (1, seq k)) - f (1, seq k)‖ ≤
          ∫ τ in (0 : ℝ)..1, ‖fderiv ℝ f (τ, seq k) (1, 0)‖ := by
        intro k
        change ‖c0 (D.phi 1 (c0.symm (f (1, seq k)))) - f (1, seq k)‖ ≤ _
        rw [← hf_bdry (seq k), norm_sub_rev]
        have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ' => f (τ', seq k)) (fderiv ℝ f (τ, seq k) (1, 0)) τ := by
          intro τ hτ
          rw [uIcc_of_le zero_le_one] at hτ
          have hfat : ContDiffAt ℝ 2 f (τ, seq k) :=
            hf_cd.contDiffAt (hU_prod_open.mem_nhds ⟨T.hIcc_sub hτ, mem_univ _⟩)
          simpa [Function.comp_def] using
            (hfat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
              (hasDerivAt_prod_mk (hasDerivAt_id τ) (hasDerivAt_const τ (seq k)))
        have hi : IntervalIntegrable (fun τ => fderiv ℝ f (τ, seq k) (1, 0)) volume 0 1 :=
          (hft_cont.comp (continuousOn_id.prod continuousOn_const)
            fun τ hτ => ⟨T.hIcc_sub hτ, mem_univ _⟩).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      exact squeeze_zero (fun _ => norm_nonneg _) hle hL1
    have hf1_tend : Tendsto (fun k => f (1, seq k)) atTop (𝓝 y0) :=
      tendsto_unique_fixed_of_disp_zero T.hPsi_cont T.hPsi_unique
        (fun k => Metric.ball_subset_closedBall (hf_ball 1 (T.hIcc_sub ⟨zero_le_one, le_rfl⟩) _))
        hdisp
    have hTerm2 : Tendsto (fun k => f_pot (f (1, seq k))) atTop (𝓝 0) := by
      have hc : ContinuousAt f_pot y0 :=
        hf_pot_cont.continuousAt (Metric.ball_mem_nhds y0 T.hr1)
      rw [← hf_pot0]
      exact hc.tendsto.comp hf1_tend
    exact tendsto_add_zero hTerm1 hTerm2
  have hAct_a : Tendsto (fun k => Act (a k)) atTop (𝓝 0) := hAct_tend a ha_tend
  have hAct_b : Tendsto (fun k => Act (b k)) atTop (𝓝 0) := hAct_tend b hb_tend
  -- Rectangle Stokes implies `dens (2π τ, s) = 0` for all `τ ∈ [0, 1]` and `s : ℝ`
  have hdens_zero : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, dens (2 * Real.pi * τ, s) = 0 := by
    have hD2_zero := eq_zero_of_rectangle_action_vanishing
      (D2 := fun q => 2 * Real.pi * dens (2 * Real.pi * q.1, q.2))
      (Act := Act) (a := a) (b := b)
      (hdens_2pi_cont.mono (prod_mono T.hIcc_sub subset_rfl))
      (fun τ _ s => mul_nonneg h2pi_pos.le (autonomous_density_identities hu_cyl (2 * Real.pi * τ) s).2.2.2.2)
      ha_le hb_ge hAct_a hAct_b
      (fun x y hxy => by
        have hstokes := rectangle_stokes y0 (chartSympForm M x0) T.hr1_lt.le hω_cd hω_skew hω_closed
          Ψ T.hPsi_cd f_pot hf_pot_deriv T.hU_open T.hIcc_sub f hf_cd hf_ball hf_bdry hxy
        have hcongr_out : (∫ s in x..y, ∫ τ in (0 : ℝ)..1, 2 * Real.pi * dens (2 * Real.pi * τ, s)) =
            ∫ s in x..y, ∫ τ in (0 : ℝ)..1,
              chartSympForm M x0 (f (τ, s)) (fderiv ℝ f (τ, s) (0, 1)) (fderiv ℝ f (τ, s) (1, 0)) := by
          refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun τ hτ => ?_
          rw [uIcc_of_le zero_le_one] at hτ
          exact hdens_eq τ (T.hIcc_sub hτ) s
        rw [hcongr_out, hstokes])
    intro τ hτ s
    exact (mul_eq_zero.mp (hD2_zero τ hτ s)).resolve_left h2pi_pos.ne'
  -- `dens = 0` gives `∂_s u = 0`, hence `s ↦ u (t, s)` is constant, hence equals `γ0.angleLoop t`
  intro t s
  obtain ⟨t_real, rfl⟩ := QuotientAddGroup.mk_surjective t
  let k : ℤ := ⌊t_real / (2 * Real.pi)⌋
  let τ : ℝ := t_real / (2 * Real.pi) - (k : ℝ)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by
    dsimp only [τ, k]; have := Int.lt_floor_add_one (t_real / (2 * Real.pi)); linarith⟩
  have hangle : ((t_real : ℝ) : AN.AngleCircle) = ((2 * Real.pi * τ : ℝ) : AN.AngleCircle) := by
    have h1 : t_real = 2 * Real.pi * τ + (k : ℤ) • (2 * Real.pi) := by
      dsimp only [τ]; rw [zsmul_eq_mul]; field_simp; ring
    rw [h1, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
      zsmul_zero, add_zero]
  rw [hangle]
  have hγs_cd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s' : ℝ => U (2 * Real.pi * τ, s')) :=
    (contMDiff_cylinder_lift (M := M) hu_cyl.1).comp (contDiff_const.prod contDiff_id).contMDiff
  have hγs_zero : ∀ s' : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => U (2 * Real.pi * τ, r)) s' (1 : ℝ) = 0 := by
    intro s'
    have h0 := hdens_zero τ hτ s'
    obtain ⟨_, _, hd_vs, _, _⟩ := autonomous_density_identities hu_cyl (2 * Real.pi * τ) s'
    by_contra hne
    have hpos := σ.tame (AN.FloerSimplex.vertex v) _ _ hne
    dsimp only [dens] at h0
    linarith
  have hconst : ∀ s₁ s₂ : ℝ, U (2 * Real.pi * τ, s₁) = U (2 * Real.pi * τ, s₂) :=
    constant_of_mfderiv_eq_zero (M := M) hγs_cd hγs_zero
  -- Identify the constant value with `γ0.angleLoop (2π τ)` via `hu_bot`
  have htend : Tendsto (fun s' : ℝ => u (((2 * Real.pi * τ : ℝ) : AN.AngleCircle), s')) atBot
      (𝓝 (γ0.angleLoop ((2 * Real.pi * τ : ℝ) : AN.AngleCircle))) := by
    letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    rw [tendsto_nhds]
    intro O hO_open hO_mem
    have htc : IsClosed ({((2 * Real.pi * τ : ℝ) : AN.AngleCircle)} : Set AN.AngleCircle) := by
      rw [← Metric.closedBall_zero]; exact Metric.isClosed_ball
    let W : Set (X × AN.AngleCircle) := O ×ˢ univ ∪ univ ×ˢ ({((2 * Real.pi * τ : ℝ) : AN.AngleCircle)}ᶜ)
    have hW_open : IsOpen W :=
      (hO_open.prod isOpen_univ).union (isOpen_univ.prod htc.isOpen_compl)
    have hW_cov : ∀ θ : AN.AngleCircle, (γ0.angleLoop θ, θ) ∈ W := by
      intro θ
      by_cases hθ : θ = ((2 * Real.pi * τ : ℝ) : AN.AngleCircle)
      · exact Or.inl ⟨by rwa [hθ], mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hθ⟩
    filter_upwards [hu_bot W hW_open hW_cov] with s' hs'
    rcases hs' ((2 * Real.pi * τ : ℝ) : AN.AngleCircle) with h1 | h2
    · exact h1.1
    · exact (h2.2 rfl).elim
  have hconst_tend : Tendsto (fun s' : ℝ => u (((2 * Real.pi * τ : ℝ) : AN.AngleCircle), s')) atBot
      (𝓝 (u (((2 * Real.pi * τ : ℝ) : AN.AngleCircle), s))) := by
    have heq : (fun s' : ℝ => u (((2 * Real.pi * τ : ℝ) : AN.AngleCircle), s')) =
        fun _ => u (((2 * Real.pi * τ : ℝ) : AN.AngleCircle), s) :=
      funext fun s' => hconst s' s
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst_tend htend

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
