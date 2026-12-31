import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.CylinderLift

/-!
# Zero-Energy Autonomous Floer Limits Descend to Uncapped Orbits

If `u : ℂ → X` is a `2πi`-periodic smooth solution of `IsRescaledFloerOn σ (const (vertex v)) 0 1`
on `Set.univ` whose `rescaledFloerEnergy` vanishes on every compact subset `K ⊆ ℂ`, then its
energy density vanishes identically, `∂_s u ≡ 0`, and `u` factors through `γ.angleLoop` for an
uncapped 1-periodic orbit `γ : UncappedOrbit σ v`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.GromovLift
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (t2_normed)

attribute [local instance 2000] t2_normed

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Pointwise nonnegativity of `rescaledFloerDensity` on a vertex solution. -/
theorem rescaledFloerDensity_nonneg_vertex {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} {u : ℂ → X}
    (hu : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u Set.univ) (w : ℂ) :
    0 ≤ rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u w := by
  rw [rescaledFloerDensity_eq_omega_of_sol hu (mem_univ w)]
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  by_cases hvs : vs = 0
  · simp [hvs]
  · exact (σ.tame (AN.FloerSimplex.vertex v) (u w) vs hvs).le

/-- Continuity of `rescaledFloerDensity` on `ℂ` for a smooth vertex solution, via the Gromov
graph-trick lift energy identity. -/
theorem continuous_rescaledFloerDensity_vertex {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} {u : ℂ → X}
    (hu : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u Set.univ) :
    Continuous (rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u) := by
  obtain ⟨K, _, hK_tame, _, _⟩ := exists_tame_K (M := M) σ
  have hlift := liftMap_holomorphic_and_energy hK_tame
    (isRescaledMorsePath_const_vertex v) isOpen_univ hu
  have hE_cont : Continuous (GW.energyDensity (liftTameJ σ K hK_tame)
      (liftMap n (fun _ => AN.FloerSimplex.vertex v) 0 1 u)) :=
    continuous_iff_continuousOn_univ.mpr
      (continuousOn_energyDensity_liftTameJ σ hK_tame isOpen_univ hlift.1.1)
  have hF_cont : Continuous (fun w : ℂ =>
      (1 / (2 * Real.pi)) ^ 2 *
        forcingTerm σ K (liftMap n (fun _ => AN.FloerSimplex.vertex v) 0 1 u w)) :=
    continuous_const.mul ((continuous_forcingTerm σ K).comp
      (continuous_iff_continuousOn_univ.mpr hlift.1.1.continuousOn))
  have hfun : rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u =
      fun w => GW.energyDensity (liftTameJ σ K hK_tame)
          (liftMap n (fun _ => AN.FloerSimplex.vertex v) 0 1 u) w -
        (1 / (2 * Real.pi)) ^ 2 *
          forcingTerm σ K (liftMap n (fun _ => AN.FloerSimplex.vertex v) 0 1 u w) := by
    funext w
    linarith [hlift.2 w (mem_univ w)]
  rw [hfun]
  exact hE_cont.sub hF_cont

/-- Vanishing of `rescaledFloerEnergy` on all compact subsets implies identically zero density. -/
theorem rescaledFloerDensity_eq_zero_of_energy_zero {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} {u : ℂ → X}
    (hu : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u Set.univ)
    (hzero : ∀ K : Set ℂ, IsCompact K →
      rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u K = 0)
    (w₀ : ℂ) :
    rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u w₀ = 0 := by
  set f : ℂ → ℝ := rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u
  have hnn : 0 ≤ f w₀ := rescaledFloerDensity_nonneg_vertex hu w₀
  by_contra hne
  have hpos : 0 < f w₀ := lt_of_le_of_ne hnn (Ne.symm hne)
  have hcont : ContinuousAt f w₀ := (continuous_rescaledFloerDensity_vertex hu).continuousAt
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hcont (f w₀ / 2) (half_pos hpos)
  set K : Set ℂ := Metric.closedBall w₀ (r / 2)
  have hK_cpt : IsCompact K := isCompact_closedBall w₀ (r / 2)
  have hK_lb : ∀ w ∈ K, ENNReal.ofReal (f w₀ / 2) ≤ ENNReal.ofReal (f w) := by
    intro w hw
    have hw_ball : dist w w₀ < r := (Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr_pos)
    have hdiff : |f w - f w₀| < f w₀ / 2 := by
      simpa [Real.dist_eq] using hr_bound hw_ball
    have hge : f w₀ / 2 ≤ f w := by linarith [(abs_lt.mp hdiff).1]
    exact ENNReal.ofReal_le_ofReal hge
  have hvol_pos : 0 < volume K :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨w₀, Metric.mem_ball_self (half_pos hr_pos)⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hval_pos : 0 < ENNReal.ofReal (f w₀ / 2) := ENNReal.ofReal_pos.mpr (half_pos hpos)
  have hint_pos : 0 < rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u K := by
    calc 0 < ENNReal.ofReal (f w₀ / 2) * volume K :=
            ENNReal.mul_pos hval_pos.ne' hvol_pos.ne'
      _ = ∫⁻ _w in K, ENNReal.ofReal (f w₀ / 2) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ w in K, ENNReal.ofReal (f w) :=
            setLIntegral_mono_ae' hK_cpt.measurableSet (ae_of_all _ hK_lb)
  rw [hzero K hK_cpt] at hint_pos
  exact lt_irrefl 0 hint_pos

omit [FiniteDimensional ℝ E] in
/-- Vanishing horizontal derivative on `ℂ` forces `u (s + i t) = u (i t)`. -/
theorem eq_on_imag_axis_of_mfderiv_one_eq_zero [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {u : ℂ → X}
    (hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u)
    (h1 : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ) = 0)
    (w : ℂ) :
    u w = u ((w.im : ℂ) * Complex.I) := by
  set t : ℝ := w.im
  let γ : ℝ → X := fun s => u ((s : ℂ) + (t : ℂ) * Complex.I)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ := by
    have hg : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff).add contDiff_const
    exact hu_sm.comp hg.contMDiff
  have hγ_d : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ) = 0 := by
    intro s
    let g : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
    have hg_has : HasDerivAt g (1 : ℂ) s := by
      simpa [g] using ((hasDerivAt_id s).ofReal_comp).add_const ((t : ℂ) * Complex.I)
    have hcomp := mfderiv_comp s (hu_sm.mdifferentiable (by exact_mod_cast le_top) (g s))
      hg_has.differentiableAt.mdifferentiableAt
    have hfd_g : fderiv ℝ g s (1 : ℝ) = (1 : ℂ) := by
      rw [fderiv_deriv, hg_has.deriv]
    have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g s (1 : ℝ)) :=
      DFunLike.congr_fun hcomp (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g s (1 : ℝ) = (1 : ℂ) := by
      rw [mfderiv_eq_fderiv]; exact hfd_g
    exact hval.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g s)) h2).trans (h1 (g s)))
  set A : Set ℝ := { s : ℝ | γ s = γ 0 }
  have hA_closed : IsClosed A := isClosed_eq hγ_sm.continuous continuous_const
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    set c := extChartAt 𝓘(ℝ, E) (γ s₀)
    have hnhds : γ ⁻¹' c.source ∈ 𝓝 s₀ :=
      hγ_sm.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (γ s₀))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨r, hr_pos, fun s hs => ?_⟩
    have hderiv_zero : ∀ s' ∈ Metric.ball s₀ r,
        fderivWithin ℝ (c ∘ γ) (Metric.ball s₀ r) s' = 0 := by
      intro s' hs'
      have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ s') :=
        mdifferentiableAt_extChartAt (by simpa [c] using hr_sub hs')
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s' :=
        hγ_sm.mdifferentiable (by exact_mod_cast le_top) s'
      have hcomp := mfderiv_comp s' hc_md hγ_md
      have hmf_zero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) s' = 0 := by
        refine ContinuousLinearMap.ext fun (v : ℝ) => ?_
        have hv : v = v • (1 : ℝ) := (mul_one v).symm
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) s' v = 0
        rw [hv, _root_.map_smul]
        have h1' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ γ) s' (1 : ℝ) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ s') (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s' (1 : ℝ)) :=
          DFunLike.congr_fun hcomp (1 : ℝ)
        rw [h1', hγ_d s', map_zero, smul_zero]
      rw [mfderiv_eq_fderiv] at hmf_zero
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hs']
      exact hmf_zero
    have hdiff_on : DifferentiableOn ℝ (c ∘ γ) (Metric.ball s₀ r) := by
      intro s' hs'
      have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (γ s') :=
        mdifferentiableAt_extChartAt (by simpa [c] using hr_sub hs')
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s' :=
        hγ_sm.mdifferentiable (by exact_mod_cast le_top) s'
      exact (mdifferentiableAt_iff_differentiableAt.mp (hc_md.comp s' hγ_md)).differentiableWithinAt
    have hceq : (c ∘ γ) s = (c ∘ γ) s₀ :=
      (convex_ball s₀ r).is_const_of_fderivWithin_eq_zero hdiff_on hderiv_zero hs
        (Metric.mem_ball_self hr_pos)
    have hγeq : γ s = γ s₀ := c.injOn (hr_sub hs) (mem_extChartAt_source (γ s₀)) hceq
    exact hγeq.trans hs₀
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨0, rfl⟩
  have hmem : w.re ∈ A := by rw [hA_univ]; exact mem_univ _
  have hre : (w.re : ℂ) + (t : ℂ) * Complex.I = w := Complex.re_add_im w
  have h0 : ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (w.im : ℂ) * Complex.I := by simp [t]
  simpa [A, γ, hre, h0] using hmem

/-- A `2πi`-periodic smooth zero-energy autonomous Floer solution on `ℂ` descends to an
`UncappedOrbit σ v`. -/
theorem uncappedOrbit_of_zero_energy_limit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} {u : ℂ → X}
    (hu_sol : IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u Set.univ)
    (hu_per : ∀ w : ℂ, u (w + (2 * Real.pi : ℝ) * Complex.I) = u w)
    (hu_zero : ∀ K : Set ℂ, IsCompact K →
      rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 u K = 0) :
    ∃ γ : UncappedOrbit σ v, ∀ w : ℂ, u w = γ.angleLoop (w.im : AN.AngleCircle) := by
  letI := M.symp.manifold
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u := contMDiffOn_univ.mp hu_sol.1
  have hd1 : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ) = 0 := by
    intro w
    have hd0 := rescaledFloerDensity_eq_zero_of_energy_zero hu_sol hu_zero w
    rw [rescaledFloerDensity_eq_omega_of_sol hu_sol (mem_univ w)] at hd0
    by_contra hne
    have hpos := σ.tame (AN.FloerSimplex.vertex v) (u w) _ hne
    linarith
  have hdI : ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I =
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
            ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime)) (u w) := by
    intro w
    have heq := hu_sol.2 w (mem_univ w)
    rw [hd1 w, map_zero, zero_add] at heq
    simpa using heq.symm
  have hconst : ∀ w : ℂ, u w = u ((w.im : ℂ) * Complex.I) := by
    haveI : T2Space X := M.hausdorff
    exact eq_on_imag_axis_of_mfderiv_one_eq_zero hu_sm hd1
  have hu_nat : ∀ (m : ℕ) (w : ℂ),
      u (w + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = u w := by
    intro m
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      have hadd : w + ((((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          (w + (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℝ) * Complex.I := by
        push_cast; ring
      rw [hadd, hu_per, ih]
  have hu_int : ∀ (k : ℤ) (w : ℂ),
      u (w + (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = u w := by
    intro k w
    cases k with
    | ofNat m => simpa using hu_nat m w
    | negSucc m =>
      have h1 := hu_nat (m + 1) (w - ((((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      have hadd : w - ((((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
            ((((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = w := by ring
      rw [hadd] at h1
      have hcast : w + ((((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          w - ((((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hcast]
      exact h1.symm
  let raw : ℝ → X := fun τ => u (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I)
  have hraw_eq : ∀ τ₁ τ₂ : ℝ, (τ₁ : AN.FloerTime) = (τ₂ : AN.FloerTime) → raw τ₁ = raw τ₂ := by
    intro τ₁ τ₂ hcoe
    have hsub : ((τ₁ - τ₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hcoe, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    rw [zsmul_eq_mul, mul_one] at hk
    have hτ1 : τ₁ = τ₂ + (k : ℝ) := by linarith
    dsimp only [raw]
    rw [hτ1]
    have harg : (((2 * Real.pi * (τ₂ + (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * τ₂ : ℝ) : ℂ) * Complex.I) +
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, hu_int k]
  let loop : AN.FloerTime → X := fun τ => raw (AddCircle.equivIco (1 : ℝ) 0 τ).val
  have hloop_coe : ∀ τ : ℝ, loop (τ : AN.FloerTime) = raw τ := by
    intro τ
    apply hraw_eq
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (τ : AN.FloerTime)
  let g : ℝ → ℂ := fun τ => ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I
  have hg_cd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hraw_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ raw := hu_sm.comp hg_cd.contMDiff
  have hode : ∀ τ : ℝ, AN.IsFloerSolutionAt M.symp
      (σ.hamiltonian (AN.FloerSimplex.vertex v)) (fun s : ℝ => loop (s : AN.FloerTime)) τ := by
    intro τ
    have hfun : (fun s : ℝ => loop (s : AN.FloerTime)) = raw := funext hloop_coe
    rw [hfun]
    refine ⟨hraw_sm.mdifferentiable (by exact_mod_cast le_top) τ, ?_⟩
    have hg_has : HasDerivAt g ((2 * Real.pi : ℂ) * Complex.I) τ := by
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi : ℝ) * s) (2 * Real.pi) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ)) (2 * Real.pi : ℂ) τ := by
        simpa using h1.ofReal_comp
      simpa [g] using h2.mul_const Complex.I
    have hfd_g : fderiv ℝ g τ (1 : ℝ) = (2 * Real.pi : ℝ) • Complex.I := by
      rw [fderiv_deriv, hg_has.deriv, Complex.real_smul]
      push_cast
      rfl
    have hcomp := mfderiv_comp τ (hu_sm.mdifferentiable (by exact_mod_cast le_top) (g τ))
      hg_has.differentiableAt.mdifferentiableAt
    have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) raw τ (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g τ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g τ (1 : ℝ)) :=
      DFunLike.congr_fun hcomp (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g τ (1 : ℝ) = (2 * Real.pi : ℝ) • Complex.I := by
      rw [mfderiv_eq_fderiv]; exact hfd_g
    have hval' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) raw τ (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g τ) ((2 * Real.pi : ℝ) • Complex.I) :=
      hval.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (g τ)) h2)
    rw [hval', _root_.map_smul, hdI (g τ), smul_smul]
    have hmul : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by
      field_simp [Real.pi_ne_zero]
    have hg_im : (g τ).im / (2 * Real.pi) = τ := by
      simp only [g, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      field_simp [Real.pi_ne_zero]
    rw [hmul, one_smul, hg_im]
  refine ⟨⟨loop, by simpa only [hloop_coe] using hraw_sm, hode⟩, fun w => ?_⟩
  rw [hconst w]
  unfold UncappedOrbit.angleLoop
  have hang : AN.unitCircleToAngle ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime) =
      (w.im : AN.AngleCircle) := by
    rw [AN.unitCircleToAngle_mk]
    congr 1
    field_simp [Real.pi_ne_zero]
  have hsymm : AN.unitCircleToAngle.symm (w.im : AN.AngleCircle) =
      ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    rw [← hang, AddEquiv.symm_apply_apply]
  dsimp only
  rw [hsymm, hloop_coe]
  dsimp only [raw]
  congr 1
  congr 1
  congr 1
  field_simp [Real.pi_ne_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose
end
