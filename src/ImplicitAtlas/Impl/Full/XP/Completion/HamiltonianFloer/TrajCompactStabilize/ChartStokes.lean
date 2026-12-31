import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.SliceEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.HamiltonianChart
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

/-!
# Local Stokes Energy Identity for Autonomous Floer Cylinders

Proves that any finite-energy autonomous Floer cylinder at a fixed vertex `v` whose image stays
inside a sufficiently small open tube `W_tube ⊆ X × S¹` around a continuous loop `γ : S¹ → X` and
is uniformly asymptotic to `γ` at both ends `s → ±∞` has zero energy, hence is `s`-independent.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter Set MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

section ChartOverlapAndFloer

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

omit [FiniteDimensional ℝ E] in
lemma chartTwoForm_add_left (x : X) (y u₁ u₂ v : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y (u₁ + u₂) v =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y u₁ v +
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y u₂ v := by
  unfold AN.chartTwoForm; simp [map_add]

omit [FiniteDimensional ℝ E] in
lemma chartTwoForm_smul_left (x : X) (y : E) (r : ℝ) (u v : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y (r • u) v =
      r * AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y u v := by
  unfold AN.chartTwoForm; simp [_root_.map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
lemma chartTwoForm_skew (x : X) (y u v : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y u v =
      -AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x y v u :=
  M.symp.skew _ _ _

omit [FiniteDimensional ℝ E] in
/-- Coordinate change invariance of `AN.chartTwoForm`: pulling back `ω_{x₂}` along the transition
map `φ₂ ∘ φ₁.symm` reproduces `ω_{x₁}`. -/
lemma chartTwoForm_comp_transition (x₁ x₂ : X) {y : E}
    (hy₁ : y ∈ (extChartAt 𝓘(ℝ, E) x₁).target)
    (hy₂ : (extChartAt 𝓘(ℝ, E) x₁).symm y ∈ (extChartAt 𝓘(ℝ, E) x₂).source)
    (v w : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₂
        (extChartAt 𝓘(ℝ, E) x₂ ((extChartAt 𝓘(ℝ, E) x₁).symm y))
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₂ ∘ (extChartAt 𝓘(ℝ, E) x₁).symm) y v)
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₂ ∘ (extChartAt 𝓘(ℝ, E) x₁).symm) y w) =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₁ y v w := by
  letI := M.symp.manifold
  let φ₁ := extChartAt 𝓘(ℝ, E) x₁
  let φ₂ := extChartAt 𝓘(ℝ, E) x₂
  have hy₂_t : φ₂ (φ₁.symm y) ∈ φ₂.target := φ₂.map_source hy₂
  have h1_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
      ((isOpen_extChartAt_target x₁).mem_nhds hy₁)).mdifferentiableAt (by simp)
  have h2_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂ (φ₁.symm y) :=
    mdifferentiableAt_extChartAt (by simpa [φ₂, extChartAt_source] using hy₂)
  have h2s_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.symm (φ₂ (φ₁.symm y)) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₂).contMDiffAt
      ((isOpen_extChartAt_target x₂).mem_nhds hy₂_t)).mdifferentiableAt (by simp)
  have hcomp_ev : (φ₂.symm ∘ (φ₂ ∘ φ₁.symm)) =ᶠ[𝓝 y] φ₁.symm := by
    have hV : IsOpen (φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₂)
    filter_upwards [hV.mem_nhds ⟨hy₁, hy₂⟩] with z hz
    exact φ₂.left_inv hz.2
  have hderiv_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.symm (φ₂ (φ₁.symm y))).comp
      (fderiv ℝ (φ₂ ∘ φ₁.symm) y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm y := by
    have hm1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₂.symm ∘ (φ₂ ∘ φ₁.symm)) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.symm (φ₂ (φ₁.symm y))).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₂ ∘ φ₁.symm) y) :=
      mfderiv_comp y h2s_md (h2_md.comp y h1_md)
    have hm2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₂ ∘ φ₁.symm) y = fderiv ℝ (φ₂ ∘ φ₁.symm) y :=
      mfderiv_eq_fderiv
    rw [← hm2, ← hm1]
    exact hcomp_ev.mfderiv_eq
  unfold AN.chartTwoForm
  dsimp only
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x₂) hy₂_t,
      mfderivWithin_of_isOpen (isOpen_extChartAt_target x₁) hy₁]
  have hpt : φ₂.symm (φ₂ (φ₁.symm y)) = φ₁.symm y := φ₂.left_inv hy₂
  have hv := DFunLike.congr_fun hderiv_eq v
  have hw := DFunLike.congr_fun hderiv_eq w
  dsimp only [ContinuousLinearMap.comp_apply] at hv hw
  have hcongr : ∀ {a b : X} (_hab : a = b) (u₁ u₂ v₁ v₂ : E), u₁ = u₂ → v₁ = v₂ →
      M.symp.omega a u₁ v₁ = M.symp.omega b u₂ v₂ := by
    rintro a _ rfl _ _ _ _ rfl rfl; rfl
  exact hcongr hpt _ _ _ _ hv hw

/-- On an overlap ball `B' = Metric.ball y₀ ρ'` between two chart balls `B₁ ⊆ φ₁.target` and
`B₂ ⊆ φ₂.target`, the difference of radial Poincaré primitives along any smooth curve `γ : ℝ → X`
inside `φ₂.symm '' B'` is exact: `∫_a^b (λ₂(γ) - λ₁(γ)) ds = f(φ₂ (γ b)) - f(φ₂ (γ a))` for a
continuous potential `f` on `B'`. -/
lemma overlap_stokes_diff (x₁ x₂ : X) {c₁ c₂ y₀ : E} {ρ₁ ρ₂ ρ' : ℝ}
    (hB₁ : Metric.ball c₁ ρ₁ ⊆ (extChartAt 𝓘(ℝ, E) x₁).target)
    (hB₂ : Metric.ball c₂ ρ₂ ⊆ (extChartAt 𝓘(ℝ, E) x₂).target)
    (hB'_sub2 : Metric.ball y₀ ρ' ⊆ Metric.ball c₂ ρ₂)
    (hB'_src1 : ∀ y ∈ Metric.ball y₀ ρ', (extChartAt 𝓘(ℝ, E) x₂).symm y ∈ (extChartAt 𝓘(ℝ, E) x₁).source)
    (hB'_img1 : ∀ y ∈ Metric.ball y₀ ρ',
      (extChartAt 𝓘(ℝ, E) x₁) ((extChartAt 𝓘(ℝ, E) x₂).symm y) ∈ Metric.ball c₁ ρ₁) :
    let φ₁ := extChartAt 𝓘(ℝ, E) x₁
    let φ₂ := extChartAt 𝓘(ℝ, E) x₂
    let ω₁ := AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₁
    let ω₂ := AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₂
    ∃ f : E → ℝ, ContinuousOn f (Metric.ball y₀ ρ') ∧
      ∀ (γ : ℝ → X), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ →
        (∀ s : ℝ, γ s ∈ φ₂.source ∧ φ₂ (γ s) ∈ Metric.ball y₀ ρ') →
        ∀ a₀ b₀ : ℝ,
          ∫ s in a₀..b₀,
            (poincarePrim ω₂ c₂ (φ₂ (γ s)) (deriv (fun s' => φ₂ (γ s')) s) -
             poincarePrim ω₁ c₁ (φ₁ (γ s)) (deriv (fun s' => φ₁ (γ s')) s)) =
            f (φ₂ (γ b₀)) - f (φ₂ (γ a₀)) := by
  letI := M.symp.manifold
  intro φ₁ φ₂ ω₁ ω₂
  let τMap : E → E := φ₁ ∘ φ₂.symm
  have hτ_cd : ContDiffOn ℝ ∞ τMap (Metric.ball y₀ ρ') := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₂).mono (hB'_sub2.trans hB₂))
      (fun y hy => by simpa [φ₁, extChartAt_source] using hB'_src1 y hy)
  let f : E → ℝ := fun y =>
    ∫ r in (0 : ℝ)..1,
      (poincarePrim ω₂ c₂ (y₀ + r • (y - y₀)) (y - y₀) -
       poincarePrim ω₁ c₁ (τMap (y₀ + r • (y - y₀))) (fderiv ℝ τMap (y₀ + r • (y - y₀)) (y - y₀)))
  -- Continuity of `poincarePrim ω_x c` on `Metric.ball c ρ ×ˢ univ`.
  have hpp_cont : ∀ (x : X) (c : E) (ρ : ℝ),
      Metric.ball c ρ ⊆ (extChartAt 𝓘(ℝ, E) x).target →
      ContinuousOn (fun q : E × E => poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x) c q.1 q.2)
        (Metric.ball c ρ ×ˢ Set.univ) := by
    intro x c ρ hB
    unfold poincarePrim
    refine continuousOn_intervalIntegral (F := fun q : (E × E) × ℝ =>
      q.2 * AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x (c + q.2 • (q.1.1 - c)) (q.1.1 - c) q.1.2) ?_
    have hg : ContinuousOn (fun q : (E × E) × ℝ => c + q.2 • (q.1.1 - c))
        ((Metric.ball c ρ ×ˢ Set.univ) ×ˢ Set.uIcc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_snd.smul
        ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_const))
    have hgU : MapsTo (fun q : (E × E) × ℝ => c + q.2 • (q.1.1 - c))
        ((Metric.ball c ρ ×ˢ Set.univ) ×ˢ Set.uIcc (0 : ℝ) 1) (extChartAt 𝓘(ℝ, E) x).target := by
      intro q hq
      apply hB
      have hr : 0 ≤ q.2 ∧ q.2 ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hq.2
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : c + q.2 • (q.1.1 - c) - c = q.2 • (q.1.1 - c) := by abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      have h1 : ‖q.1.1 - c‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1.1
      calc q.2 * ‖q.1.1 - c‖ ≤ 1 * ‖q.1.1 - c‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
        _ = ‖q.1.1 - c‖ := one_mul _
        _ < ρ := h1
    exact continuousOn_snd.mul (continuousOn_bilin_eval (chartTwoForm_add_left x)
      (chartTwoForm_smul_left x) (chartTwoForm_skew x) (M.symp.smooth x) hg hgU
      ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_const)
      (continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)))
  have hf_cont : ContinuousOn f (Metric.ball y₀ ρ') := by
    dsimp only [f]
    refine continuousOn_intervalIntegral (F := fun q : E × ℝ =>
      poincarePrim ω₂ c₂ (y₀ + q.2 • (q.1 - y₀)) (q.1 - y₀) -
       poincarePrim ω₁ c₁ (τMap (y₀ + q.2 • (q.1 - y₀))) (fderiv ℝ τMap (y₀ + q.2 • (q.1 - y₀)) (q.1 - y₀))) ?_
    have hline : ContinuousOn (fun q : E × ℝ => y₀ + q.2 • (q.1 - y₀))
        (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_snd.smul (continuousOn_fst.sub continuousOn_const))
    have hline_mem : MapsTo (fun q : E × ℝ => y₀ + q.2 • (q.1 - y₀))
        (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1) (Metric.ball y₀ ρ') := by
      intro q hq
      have hr : 0 ≤ q.2 ∧ q.2 ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hq.2
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y₀ + q.2 • (q.1 - y₀) - y₀ = q.2 • (q.1 - y₀) := by abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      have h1 : ‖q.1 - y₀‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1
      calc q.2 * ‖q.1 - y₀‖ ≤ 1 * ‖q.1 - y₀‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
        _ = ‖q.1 - y₀‖ := one_mul _
        _ < ρ' := h1
    have h1 : ContinuousOn (fun q : E × ℝ => poincarePrim ω₂ c₂ (y₀ + q.2 • (q.1 - y₀)) (q.1 - y₀))
        (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1) := by
      change ContinuousOn ((fun p : E × E => poincarePrim ω₂ c₂ p.1 p.2) ∘
        fun q : E × ℝ => (y₀ + q.2 • (q.1 - y₀), q.1 - y₀)) (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1)
      exact (hpp_cont x₂ c₂ ρ₂ hB₂).comp
        (hline.prod (continuousOn_fst.sub (continuousOn_const (c := y₀))))
        (fun q hq => ⟨hB'_sub2 (hline_mem hq), trivial⟩)
    have hfd : ContinuousOn (fderiv ℝ τMap) (Metric.ball y₀ ρ') :=
      hτ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have h2 : ContinuousOn (fun q : E × ℝ =>
          poincarePrim ω₁ c₁ (τMap (y₀ + q.2 • (q.1 - y₀)))
            (fderiv ℝ τMap (y₀ + q.2 • (q.1 - y₀)) (q.1 - y₀)))
        (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1) := by
      change ContinuousOn ((fun p : E × E => poincarePrim ω₁ c₁ p.1 p.2) ∘
        fun q : E × ℝ => (τMap (y₀ + q.2 • (q.1 - y₀)),
          fderiv ℝ τMap (y₀ + q.2 • (q.1 - y₀)) (q.1 - y₀))) (Metric.ball y₀ ρ' ×ˢ Set.uIcc (0 : ℝ) 1)
      exact (hpp_cont x₁ c₁ ρ₁ hB₁).comp
        ((hτ_cd.continuousOn.comp hline hline_mem).prod
          ((hfd.comp hline hline_mem).clm_apply (continuousOn_fst.sub (continuousOn_const (c := y₀)))))
        (fun q hq => ⟨hB'_img1 _ (hline_mem hq), trivial⟩)
    exact h1.sub h2
  refine ⟨f, hf_cont, ?_⟩
  intro γ hγ hγB a₀ b₀
  have hγ2_cd : ContDiff ℝ ∞ (fun s => φ₂ (γ s)) := by
    rw [← contMDiff_iff_contDiff]
    intro s
    exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₂)).contMDiffAt
      ((chartAt E x₂).open_source.mem_nhds (by simpa [φ₂, extChartAt_source] using (hγB s).1))).comp s (hγ s)
  let H : ℝ × ℝ → E := fun p => y₀ + p.1 • (φ₂ (γ p.2) - y₀)
  have hH_cd : ContDiff ℝ ∞ H :=
    contDiff_const.add (contDiff_fst.smul ((hγ2_cd.comp contDiff_snd).sub contDiff_const))
  let Ω : Set (ℝ × ℝ) := H ⁻¹' Metric.ball y₀ ρ'
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage hH_cd.continuous
  have hRect : Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc a₀ b₀ ⊆ Ω := by
    intro ⟨r, s⟩ ⟨hr, _⟩
    rw [Set.uIcc_of_le zero_le_one] at hr
    show y₀ + r • (φ₂ (γ s) - y₀) ∈ Metric.ball y₀ ρ'
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y₀ + r • (φ₂ (γ s) - y₀) - y₀ = r • (φ₂ (γ s) - y₀) := by abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have h1 : ‖φ₂ (γ s) - y₀‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using (hγB s).2
    calc r * ‖φ₂ (γ s) - y₀‖ ≤ 1 * ‖φ₂ (γ s) - y₀‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
      _ = ‖φ₂ (γ s) - y₀‖ := one_mul _
      _ < ρ' := h1
  let H' : ℝ × ℝ → E := fun p => τMap (H p)
  have hH'_cd : ContDiffOn ℝ ∞ H' Ω := hτ_cd.comp hH_cd.contDiffOn (fun _ hp => hp)
  -- Apply `stokes_ball_rect` to `H` in chart `x₂` and to `H'` in chart `x₁`.
  have hS2 := stokes_ball_rect (isOpen_extChartAt_target x₂) hB₂
    (chartTwoForm_add_left x₂) (chartTwoForm_smul_left x₂) (chartTwoForm_skew x₂)
    (M.symp.smooth x₂) (M.symp.closed x₂) hΩ_open hRect hH_cd.contDiffOn
    (fun p hp => hB'_sub2 hp)
  have hS1 := stokes_ball_rect (isOpen_extChartAt_target x₁) hB₁
    (chartTwoForm_add_left x₁) (chartTwoForm_smul_left x₁) (chartTwoForm_skew x₁)
    (M.symp.smooth x₁) (M.symp.closed x₁) hΩ_open hRect hH'_cd
    (fun p hp => hB'_img1 (H p) hp)
  -- The double integrals are identically equal by `chartTwoForm_comp_transition`!
  have hLHS :
      (∫ t in (0 : ℝ)..1, ∫ s in a₀..b₀,
        ω₁ (H' (t, s)) (deriv (fun s' => H' (t, s')) s) (deriv (fun t' => H' (t', s)) t)) =
      ∫ t in (0 : ℝ)..1, ∫ s in a₀..b₀,
        ω₂ (H (t, s)) (deriv (fun s' => H (t, s')) s) (deriv (fun t' => H (t', s)) t) := by
    refine intervalIntegral.integral_congr fun t ht => intervalIntegral.integral_congr fun s hs => ?_
    have hp : (t, s) ∈ Ω := hRect ⟨ht, hs⟩
    have hτ_diff : DifferentiableAt ℝ τMap (H (t, s)) :=
      (hτ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
    have hHs : HasDerivAt (fun s' => H (t, s')) (deriv (fun s' => H (t, s')) s) s :=
      ((hH_cd.differentiable (by simp)).comp (differentiable_const t |>.prod differentiable_id) s).hasDerivAt
    have hHt : HasDerivAt (fun t' => H (t', s)) (deriv (fun t' => H (t', s)) t) t :=
      ((hH_cd.differentiable (by simp)).comp (differentiable_id.prod (differentiable_const s)) t).hasDerivAt
    have hds : deriv (fun s' => H' (t, s')) s = fderiv ℝ τMap (H (t, s)) (deriv (fun s' => H (t, s')) s) :=
      (hτ_diff.hasFDerivAt.comp_hasDerivAt s hHs).deriv
    have hdt : deriv (fun t' => H' (t', s)) t = fderiv ℝ τMap (H (t, s)) (deriv (fun t' => H (t', s)) t) :=
      (hτ_diff.hasFDerivAt.comp_hasDerivAt t hHt).deriv
    rw [hds, hdt]
    exact chartTwoForm_comp_transition x₂ x₁ (hB₂ (hB'_sub2 hp)) (hB'_src1 (H (t, s)) hp) _ _
  -- Simplify the boundary terms of `hS2` and `hS1`.
  have hH_t0 : ∀ s, deriv (fun s' => H (0, s')) s = 0 := fun s => by
    have : (fun s' => H (0, s')) = fun _ => y₀ := by funext s'; simp [H]
    rw [this, deriv_const]
  have hH'_t0 : ∀ s, deriv (fun s' => H' (0, s')) s = 0 := fun s => by
    have : (fun s' => H' (0, s')) = fun _ => τMap y₀ := by funext s'; simp [H', H]
    rw [this, deriv_const]
  have hH_t1 : (fun s' => H (1, s')) = fun s' => φ₂ (γ s') := by
    funext s'; simp [H]
  have hH'_t1 : (fun s' => H' (1, s')) = fun s' => φ₁ (γ s') := by
    funext s'; dsimp only [H', τMap, Function.comp_apply]
    rw [show H (1, s') = φ₂ (γ s') by simp [H], φ₂.left_inv (hγB s').1]
  have hpp_zero : ∀ (x : X) (c y : E), poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x) c y 0 = 0 := by
    intro x c y
    simp only [poincarePrim, bilin_zero_right (chartTwoForm_smul_left x) (chartTwoForm_skew x),
      mul_zero, intervalIntegral.integral_zero]
  have hHt_deriv : ∀ t s, deriv (fun t' => H (t', s)) t = φ₂ (γ s) - y₀ := fun t s => by
    have h1 : HasDerivAt (fun t' : ℝ => y₀ + t' • (φ₂ (γ s) - y₀)) (φ₂ (γ s) - y₀) t := by
      simpa using (hasDerivAt_const t y₀).add ((hasDerivAt_id t).smul_const (φ₂ (γ s) - y₀))
    exact h1.deriv
  have hH't_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ s ∈ Set.uIcc a₀ b₀,
      deriv (fun t' => H' (t', s)) t = fderiv ℝ τMap (H (t, s)) (φ₂ (γ s) - y₀) := by
    intro t ht s hs
    have hτ_diff : DifferentiableAt ℝ τMap (H (t, s)) :=
      (hτ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hRect ⟨ht, hs⟩))).differentiableAt (by simp)
    have h1 : HasDerivAt (fun t' : ℝ => H (t', s)) (φ₂ (γ s) - y₀) t := by
      simpa [H] using (hasDerivAt_const t y₀).add ((hasDerivAt_id t).smul_const (φ₂ (γ s) - y₀))
    exact (hτ_diff.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hS2_bdry :
      (∫ s in a₀..b₀,
        (poincarePrim ω₂ c₂ (H (1, s)) (deriv (fun s' => H (1, s')) s) -
         poincarePrim ω₂ c₂ (H (0, s)) (deriv (fun s' => H (0, s')) s))) =
      ∫ s in a₀..b₀, poincarePrim ω₂ c₂ (φ₂ (γ s)) (deriv (fun s' => φ₂ (γ s')) s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hH_t0 s, hpp_zero, sub_zero, hH_t1, congrFun hH_t1 s]
  have hS1_bdry :
      (∫ s in a₀..b₀,
        (poincarePrim ω₁ c₁ (H' (1, s)) (deriv (fun s' => H' (1, s')) s) -
         poincarePrim ω₁ c₁ (H' (0, s)) (deriv (fun s' => H' (0, s')) s))) =
      ∫ s in a₀..b₀, poincarePrim ω₁ c₁ (φ₁ (γ s)) (deriv (fun s' => φ₁ (γ s')) s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hH'_t0 s, hpp_zero, sub_zero, hH'_t1, congrFun hH'_t1 s]
  have hS2_top :
      (∫ t in (0 : ℝ)..1,
        (poincarePrim ω₂ c₂ (H (t, b₀)) (deriv (fun t' => H (t', b₀)) t) -
         poincarePrim ω₂ c₂ (H (t, a₀)) (deriv (fun t' => H (t', a₀)) t))) =
      ∫ t in (0 : ℝ)..1,
        (poincarePrim ω₂ c₂ (y₀ + t • (φ₂ (γ b₀) - y₀)) (φ₂ (γ b₀) - y₀) -
         poincarePrim ω₂ c₂ (y₀ + t • (φ₂ (γ a₀) - y₀)) (φ₂ (γ a₀) - y₀)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hHt_deriv t b₀, hHt_deriv t a₀]
  have hS1_top :
      (∫ t in (0 : ℝ)..1,
        (poincarePrim ω₁ c₁ (H' (t, b₀)) (deriv (fun t' => H' (t', b₀)) t) -
         poincarePrim ω₁ c₁ (H' (t, a₀)) (deriv (fun t' => H' (t', a₀)) t))) =
      ∫ t in (0 : ℝ)..1,
        (poincarePrim ω₁ c₁ (τMap (y₀ + t • (φ₂ (γ b₀) - y₀)))
            (fderiv ℝ τMap (y₀ + t • (φ₂ (γ b₀) - y₀)) (φ₂ (γ b₀) - y₀)) -
         poincarePrim ω₁ c₁ (τMap (y₀ + t • (φ₂ (γ a₀) - y₀)))
            (fderiv ℝ τMap (y₀ + t • (φ₂ (γ a₀) - y₀)) (φ₂ (γ a₀) - y₀))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hH't_deriv t ht b₀ Set.right_mem_uIcc, hH't_deriv t ht a₀ Set.left_mem_uIcc]
  have hSub_bdry :
      (∫ s in a₀..b₀,
        (poincarePrim ω₂ c₂ (φ₂ (γ s)) (deriv (fun s' => φ₂ (γ s')) s) -
         poincarePrim ω₁ c₁ (φ₁ (γ s)) (deriv (fun s' => φ₁ (γ s')) s))) =
      (∫ s in a₀..b₀, poincarePrim ω₂ c₂ (φ₂ (γ s)) (deriv (fun s' => φ₂ (γ s')) s)) -
      (∫ s in a₀..b₀, poincarePrim ω₁ c₁ (φ₁ (γ s)) (deriv (fun s' => φ₁ (γ s')) s)) := by
    have hγ1_cd : ContDiff ℝ ∞ (fun s => φ₁ (γ s)) := by
      have heq : (fun s => φ₁ (γ s)) = fun s => τMap (φ₂ (γ s)) := by
        funext s; dsimp only [τMap, Function.comp_apply]; rw [φ₂.left_inv (hγB s).1]
      rw [heq]
      exact contDiffOn_univ.mp (hτ_cd.comp hγ2_cd.contDiffOn (fun s _ => (hγB s).2))
    have hint2 : IntervalIntegrable (fun s => poincarePrim ω₂ c₂ (φ₂ (γ s)) (deriv (fun s' => φ₂ (γ s')) s)) volume a₀ b₀ :=
      ((hpp_cont x₂ c₂ ρ₂ hB₂).comp
        (hγ2_cd.continuous.continuousOn.prod (hγ2_cd.continuous_deriv (by simp)).continuousOn)
        (fun s _ => ⟨hB'_sub2 (hγB s).2, trivial⟩)).intervalIntegrable
    have hint1 : IntervalIntegrable (fun s => poincarePrim ω₁ c₁ (φ₁ (γ s)) (deriv (fun s' => φ₁ (γ s')) s)) volume a₀ b₀ :=
      ((hpp_cont x₁ c₁ ρ₁ hB₁).comp
        (hγ1_cd.continuous.continuousOn.prod (hγ1_cd.continuous_deriv (by simp)).continuousOn)
        (fun s _ => ⟨by
          have : φ₁ (γ s) = τMap (φ₂ (γ s)) := by
            dsimp only [τMap, Function.comp_apply]; rw [φ₂.left_inv (hγB s).1]
          rw [this]; exact hB'_img1 _ (hγB s).2, trivial⟩)).intervalIntegrable
    exact intervalIntegral.integral_sub hint2 hint1
  have hSub_top :
      (∫ t in (0 : ℝ)..1,
        (poincarePrim ω₂ c₂ (y₀ + t • (φ₂ (γ b₀) - y₀)) (φ₂ (γ b₀) - y₀) -
         poincarePrim ω₂ c₂ (y₀ + t • (φ₂ (γ a₀) - y₀)) (φ₂ (γ a₀) - y₀))) -
      (∫ t in (0 : ℝ)..1,
        (poincarePrim ω₁ c₁ (τMap (y₀ + t • (φ₂ (γ b₀) - y₀)))
            (fderiv ℝ τMap (y₀ + t • (φ₂ (γ b₀) - y₀)) (φ₂ (γ b₀) - y₀)) -
         poincarePrim ω₁ c₁ (τMap (y₀ + t • (φ₂ (γ a₀) - y₀)))
            (fderiv ℝ τMap (y₀ + t • (φ₂ (γ a₀) - y₀)) (φ₂ (γ a₀) - y₀)))) =
      f (φ₂ (γ b₀)) - f (φ₂ (γ a₀)) := by
    -- Each of the 4 scalar integrands is continuous on `[0, 1]`, hence interval-integrable.
    have hint_f : ∀ y ∈ Metric.ball y₀ ρ',
        IntervalIntegrable (fun r => poincarePrim ω₂ c₂ (y₀ + r • (y - y₀)) (y - y₀)) volume 0 1 ∧
        IntervalIntegrable (fun r => poincarePrim ω₁ c₁ (τMap (y₀ + r • (y - y₀)))
          (fderiv ℝ τMap (y₀ + r • (y - y₀)) (y - y₀))) volume 0 1 := by
      intro y hy
      have hline : ContinuousOn (fun r : ℝ => y₀ + r • (y - y₀)) (Set.uIcc (0 : ℝ) 1) :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have hline_m : MapsTo (fun r : ℝ => y₀ + r • (y - y₀)) (Set.uIcc (0 : ℝ) 1) (Metric.ball y₀ ρ') := by
        intro r hr
        rw [Set.uIcc_of_le zero_le_one] at hr
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y₀ + r • (y - y₀) - y₀ = r • (y - y₀) := by abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
        have h1 : ‖y - y₀‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc r * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
          _ = ‖y - y₀‖ := one_mul _
          _ < ρ' := h1
      have hfd : ContinuousOn (fderiv ℝ τMap) (Metric.ball y₀ ρ') :=
        hτ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      refine ⟨?_, ?_⟩
      · exact ((hpp_cont x₂ c₂ ρ₂ hB₂).comp (hline.prod continuousOn_const)
          (fun r hr => ⟨hB'_sub2 (hline_m hr), trivial⟩)).intervalIntegrable
      · exact ((hpp_cont x₁ c₁ ρ₁ hB₁).comp
          ((hτ_cd.continuousOn.comp hline hline_m).prod
            ((hfd.comp hline hline_m).clm_apply continuousOn_const))
          (fun r hr => ⟨hB'_img1 _ (hline_m hr), trivial⟩)).intervalIntegrable
    obtain ⟨hb2, hb1⟩ := hint_f (φ₂ (γ b₀)) (hγB b₀).2
    obtain ⟨ha2, ha1⟩ := hint_f (φ₂ (γ a₀)) (hγB a₀).2
    dsimp only [f]
    rw [intervalIntegral.integral_sub hb2 ha2, intervalIntegral.integral_sub hb1 ha1,
        intervalIntegral.integral_sub hb2 hb1, intervalIntegral.integral_sub ha2 ha1]
    ring
  rw [hS2_bdry, hS2_top] at hS2
  rw [hS1_bdry, hS1_top, hLHS] at hS1
  rw [hSub_bdry]
  linarith only [hS2, hS1, hSub_top]

/-- The vertex Hamiltonian `H_v` packaged as `HF.Hamiltonian M`. -/
def vertexHamiltonian {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    Hamiltonian M where
  value := σ.hamiltonian (AN.FloerSimplex.vertex v)
  smooth := by
    letI := M.symp.manifold
    obtain ⟨F, hF_smooth, hF_eq⟩ := σ.hamiltonian_smooth
    have hfun : (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime)) =
        fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p.1, p.2) := by
      funext p; exact (hF_eq (AN.FloerSimplex.vertex v) p.1 p.2).symm
    rw [hfun]
    intro p
    have harg : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
        (fun q : X × ℝ => ((AN.FloerSimplex.vertex v).val, q.1, q.2)) p :=
      contMDiffAt_const.prod_mk (contMDiffAt_fst.prod_mk contMDiffAt_snd)
    exact ((hF_smooth ((AN.FloerSimplex.vertex v).val, p.1, p.2)
      ⟨(AN.FloerSimplex.vertex v).property, trivial⟩).comp p harg.contMDiffWithinAt
      (fun _ _ => ⟨(AN.FloerSimplex.vertex v).property, trivial⟩)).contMDiffAt Filter.univ_mem

omit [FiniteDimensional ℝ E] in
/-- Pointwise nonnegativity of `floerEnergyDensity` (from taming `σ.tame`). -/
lemma floerEnergyDensity_nonneg {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (u : ℝ × ℝ → X) (t s : ℝ) :
    0 ≤ AN.floerEnergyDensity σ ℓ u t s := by
  unfold AN.floerEnergyDensity
  have h1 := (σ.tame (ℓ s)) (u (t, s))
  let vs : TangentSpace 𝓘(ℝ, E) (u (t, s)) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => u (t, s')) s (1 : ℝ)
  let vt : TangentSpace 𝓘(ℝ, E) (u (t, s)) :=
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => u (t', s)) t (1 : ℝ) -
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (ℓ s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) (u (t, s))
  have hvs : 0 ≤ M.symp.omega (u (t, s)) vs ((σ.almostComplex (ℓ s)).endo (u (t, s)) vs) := by
    by_cases h0 : vs = 0
    · simp [h0]
    · exact (h1 vs h0).le
  have hvt : 0 ≤ M.symp.omega (u (t, s)) vt ((σ.almostComplex (ℓ s)).endo (u (t, s)) vt) := by
    by_cases h0 : vt = 0
    · simp [h0]
    · exact (h1 vt h0).le
  linarith only [hvs, hvt]

/-- Uniform coercivity of `w ↦ ω_{x₀}(y)(w, J_v w)` on a compact ball `closedBall c r ⊆ φ.target`
at a fixed vertex `v`. -/
lemma exists_coercive_const_at_vertex {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v : Fin (n + 1)) (x₀ : X) {c : E} {r : ℝ}
    (hB : Metric.closedBall c r ⊆ (extChartAt 𝓘(ℝ, E) x₀).target) :
    letI := M.symp.manifold
    let φ := extChartAt 𝓘(ℝ, E) x₀
    ∃ c₀ > 0, ∀ y ∈ Metric.closedBall c r, ∀ w : E,
      c₀ * ‖w‖ ^ 2 ≤
        M.symp.omega (φ.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y w)
          ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (φ.symm y)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y w)) := by
  letI := M.symp.manifold
  let φ := extChartAt 𝓘(ℝ, E) x₀
  -- Define the continuous scalar function `Q(y, w) = ω(φ.symm y)(Dφ.symm y w, J_v(Dφ.symm y w))` on `closedBall c r ×ˢ sphere 0 1`.
  let Q : E × E → ℝ := fun p =>
    M.symp.omega (φ.symm p.1)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.1 p.2)
      ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (φ.symm p.1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.1 p.2))
  -- Express `J_v` in chart `φ` to get continuity of `Q` on `φ.target ×ˢ univ`.
  let Jchart : E → E → E := fun y w =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y)
      ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (φ.symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y w))
  have hQ_eq : ∀ y ∈ φ.target, ∀ w : E,
      Q (y, w) = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ y w (Jchart y w) := by
    intro y hy w
    have hys : φ.symm y ∈ φ.source := φ.map_target hy
    have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) :=
      mdifferentiableAt_extChartAt (by simpa [φ, extChartAt_source] using hys)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
    have hψ_md' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (φ.symm y)) := by
      rwa [φ.right_inv hy]
    have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ.symm y)) := by
      have h1 := mfderiv_comp (φ.symm y) hψ_md' hφ_md
      rw [φ.right_inv hy] at h1
      have hev : (φ.symm ∘ φ) =ᶠ[𝓝 (φ.symm y)] id := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hys] with z hz
        exact φ.left_inv hz
      exact h1.symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    unfold AN.chartTwoForm
    dsimp only
    rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hy]
    have hJW : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y (Jchart y w) =
        (σ.almostComplex (AN.FloerSimplex.vertex v)).endo (φ.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y w) :=
      DFunLike.congr_fun hid _
    rw [hJW]
  -- Continuity of `Jchart` on `φ.target ×ˢ univ` via `ChartRep.contDiffOn_chartRep`.
  have hJchart_cont : ContinuousOn (fun p : E × E => Jchart p.1 p.2) (φ.target ×ˢ Set.univ) := by
    have hJ_smooth : GW.SmoothOnTangent (σ.almostComplex (AN.FloerSimplex.vertex v)) := by
      obtain ⟨F, hF_smooth, hF_eq⟩ := σ.complex_smooth
      let p_v : AN.FloerSimplex n := AN.FloerSimplex.vertex v
      have hfun : (fun w : TangentBundle 𝓘(ℝ, E) X =>
            (⟨w.1, (σ.almostComplex p_v).endo w.1 w.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
          fun w => F (p_v.val, w) := by
        funext ⟨x, w⟩; exact (hF_eq p_v x w).symm
      unfold GW.SmoothOnTangent
      rw [hfun]
      exact hF_smooth.comp_contMDiff (contMDiff_const.prod_mk contMDiff_id)
        (fun _ => ⟨p_v.property, trivial⟩)
    have hcd := ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.contDiffOn_chartRep
      (σ.almostComplex (AN.FloerSimplex.vertex v)).endo hJ_smooth x₀
    exact (hcd.continuousOn.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd
  have hQ_cont : ContinuousOn Q (φ.target ×ˢ Set.univ) := by
    refine (continuousOn_bilin_eval (chartTwoForm_add_left x₀) (chartTwoForm_smul_left x₀)
      (chartTwoForm_skew x₀) (M.symp.smooth x₀) continuousOn_fst (fun _ h => h.1)
      continuousOn_snd hJchart_cont).congr ?_
    rintro ⟨y, w⟩ ⟨hy, _⟩; exact hQ_eq y hy w
  -- Minimize `Q` on the compact set `closedBall c r ×ˢ sphere 0 1`.
  let K : Set (E × E) := Metric.closedBall c r ×ˢ Metric.sphere (0 : E) 1
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := (isCompact_closedBall c r).prod (isCompact_sphere (0 : E) 1)
    obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_comp.exists_isMinOn hK
      (hQ_cont.mono (Set.prod_mono hB (Set.subset_univ _)))
    have hp₀_pos : 0 < Q p₀ := by
      have hy : p₀.1 ∈ φ.target := hB hp₀K.1
      have hw : p₀.2 ≠ 0 := by
        intro h0
        have := hp₀K.2
        simp [Metric.mem_sphere, h0] at this
      have hψ_inj : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p₀.1 p₀.2 ≠ 0 := by
        intro h0
        have hys : φ.symm p₀.1 ∈ φ.source := φ.map_target hy
        have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm p₀.1) :=
          mdifferentiableAt_extChartAt (by simpa [φ, extChartAt_source] using hys)
        have hψ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p₀.1 :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
        have hev : (φ ∘ φ.symm) =ᶠ[𝓝 p₀.1] id := by
          filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with z hz
          exact φ.right_inv hz
        have hid := (mfderiv_comp p₀.1 hφ_md hψ_md).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
        have := DFunLike.congr_fun hid p₀.2
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm p₀.1)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p₀.1 p₀.2) = p₀.2 at this
        rw [h0, map_zero] at this
        exact hw this.symm
      exact (σ.tame (AN.FloerSimplex.vertex v)) (φ.symm p₀.1) _ hψ_inj
    refine ⟨Q p₀, hp₀_pos, fun y hy w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hunit : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
      have hmin := isMinOn_iff.mp hp₀min (y, ‖w‖⁻¹ • w) ⟨hy, hunit⟩
      have hhom : Q (y, ‖w‖⁻¹ • w) = (‖w‖⁻¹) ^ 2 * Q (y, w) := by
        dsimp only [Q]
        simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
      have hcancel : (‖w‖⁻¹) ^ 2 * Q (y, w) * ‖w‖ ^ 2 = Q (y, w) := by
        field_simp [hnw.ne']
      linarith only [hmul, hcancel]
  · refine ⟨1, zero_lt_one, fun y hy w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · exfalso
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hunit : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
      exact hK ⟨(y, ‖w‖⁻¹ • w), ⟨hy, hunit⟩⟩

end ChartOverlapAndFloer

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
