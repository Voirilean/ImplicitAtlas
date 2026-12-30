import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.Coords

/-!
# Unit-ball small-gradient elliptic `W^{2,2}` bootstrap for Pardon Lemma B.11.3

Under `ModelJ n j` (uniform `C²` bounds `‖j‖ ≤ 2`, `‖Dj‖ ≤ 1`, `‖D²j(u, v)‖ ≤ ‖u‖ * ‖v‖`)
and the a priori small-gradient hypothesis `‖fderiv ℝ W y‖ ≤ 1` on `ball (0 : PlaneCoord) 1`,
two applications of the first-order Cauchy-Riemann `L²` energy estimate (`LinearAux.energy`)
followed by the 2D Sobolev embedding `W^{2,2} ↪ C⁰` (`smoothInteriorEstimate`, `k = 2, ℓ = 0, p = 2`)
bound `‖fderiv ℝ W 0‖ ≤ C * √(E(W, ball 0 1))` with `C` depending only on `n`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace ENNReal NNReal
open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir IsChartRelCompact IsSobolevExponent
  ChartSobolevPointwiseCondition chartMultiIndices chartDirectionWord chartJetNormPow)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate (smoothInteriorEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D D_append contDiffOn_D diffAt diffAt_D norm_planeDir abs_coord_le
    D_clm D_swap glue energy intOn chartWordDeriv_eq sum_coords dirWord_eq)

/-! ### Reusable localized `L²` energy step -/

/-- Localized Cauchy-Riemann `L²` step on concentric balls around `0`: if `L g = D [0] g + B (D [1] g)`
and `g` are pointwise bounded in `L²` by a continuous nonnegative density `Q` on `ball 0 ρ`, then
`D [0] g` and `D [1] g` are bounded in `L²` on `ball 0 ρ'` by `C * ∫_{ball 0 ρ} Q`. -/
theorem energy_step_of_rhs (n : ℕ) (ρ' ρ r K C_L C_g : ℝ)
    (h0 : 0 < ρ') (h1 : ρ' < ρ) (h2 : ρ < r) (hK : 0 ≤ K) (hCL : 0 ≤ C_L) (hCg : 0 ≤ C_g) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : PlaneCoord → BallModel n →L[ℝ] BallModel n)
        (g : PlaneCoord → BallModel n) (Q : PlaneCoord → ℝ),
        ContDiffOn ℝ ∞ B (ball (0 : PlaneCoord) r) →
        ContDiffOn ℝ ∞ g (ball (0 : PlaneCoord) r) →
        ContinuousOn Q (ball (0 : PlaneCoord) r) →
        (∀ x ∈ ball (0 : PlaneCoord) r, 0 ≤ Q x) →
        (∀ x ∈ ball (0 : PlaneCoord) r, ∀ v, B x (B x v) = -v) →
        (∀ x ∈ ball (0 : PlaneCoord) r, ‖B x‖ ≤ K) →
        (∀ x ∈ ball (0 : PlaneCoord) r, ‖fderiv ℝ B x‖ ≤ K) →
        (∀ x ∈ ball (0 : PlaneCoord) ρ,
          ‖D [0] g x + B x (D [1] g x)‖ ^ 2 ≤ C_L * Q x) →
        (∀ x ∈ ball (0 : PlaneCoord) ρ, ‖g x‖ ^ 2 ≤ C_g * Q x) →
        ∫ x in ball (0 : PlaneCoord) ρ', (‖D [0] g x‖ ^ 2 + ‖D [1] g x‖ ^ 2) ≤
          C * ∫ x in ball (0 : PlaneCoord) ρ, Q x := by
  set ρ1 := (ρ' + ρ) / 2 with hρ1
  set ρ0 := (ρ' + ρ1) / 2 with hρ0
  have a1 : ρ' < ρ0 := by rw [hρ0, hρ1]; linarith only [h1]
  have a2 : ρ0 < ρ1 := by rw [hρ0, hρ1]; linarith only [h1]
  have a3 : ρ1 < ρ := by rw [hρ1]; linarith only [h1]
  have a4 : ρ1 < r := a3.trans h2
  let φ : ContDiffBump (0 : PlaneCoord) := ⟨ρ0, ρ1, h0.trans a1, a2⟩
  have hφc : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨M, hM⟩ := (hφc.continuous_fderiv (mod_cast le_top)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set A_L : ℝ := 2 * C_L + 2 * (M * (1 + K)) ^ 2 * C_g with hAL
  have hAL0 : 0 ≤ A_L := by positivity
  set CE : ℝ := 2 * (1 + K ^ 2) * A_L + 4 * K ^ 2 * C_g with hCE
  have hCE0 : 0 ≤ CE := by positivity
  refine ⟨CE, hCE0, fun B g Q hB hg hQc hQ0 hsq hB0 hB1 hLg hgg => ?_⟩
  set U : Set PlaneCoord := ball (0 : PlaneCoord) r
  have hU : IsOpen U := isOpen_ball
  have hQi : IntegrableOn Q (ball (0 : PlaneCoord) ρ) := intOn h2 hQc
  set IQ := ∫ x in ball (0 : PlaneCoord) ρ, Q x
  set ζ : PlaneCoord → BallModel n := fun x => φ x • g x with hζd
  have hφ0 : ∀ x, ρ1 < dist x (0 : PlaneCoord) → φ x = 0 :=
    fun x hx => φ.zero_of_le_dist hx.le
  have hζ0 : ∀ x, ρ1 < dist x (0 : PlaneCoord) → ζ x = 0 := fun x hx => by
    simp [hζd, hφ0 x hx]
  have hζU : ContDiffOn ℝ ∞ ζ U := hφc.contDiffOn.smul hg
  have hζ : ContDiff ℝ ∞ ζ := (glue a4 hζU hζ0).1
  have hE := energy B ζ (0 : PlaneCoord) ρ1 r K a4 hK hB hζ hζ0 hsq hB0 hB1
  have hopen : IsOpen {y : PlaneCoord | ρ1 < dist y (0 : PlaneCoord)} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hζD0 : ∀ i : Fin 2, ∀ x, ρ1 < dist x (0 : PlaneCoord) → D [i] ζ x = 0 := by
    intro i x hx
    have he : ζ =ᶠ[𝓝 x] fun _ => (0 : BallModel n) :=
      eventuallyEq_of_mem (hopen.mem_nhds hx) hζ0
    show fderiv ℝ ζ x (planeDir i) = 0
    rw [he.fderiv_eq]
    simp
  have hder : ∀ i : Fin 2, ∀ x ∈ U,
      D [i] ζ x = φ x • D [i] g x + (fderiv ℝ φ x (planeDir i)) • g x := by
    intro i x hx
    show fderiv ℝ (fun y => φ y • g y) x (planeDir i) = _
    rw [fderiv_smul ((hφc.differentiable (mod_cast le_top)) x) (diffAt hU hg hx)]
    rfl
  have hsupp : ∀ x, dist x (0 : PlaneCoord) ≤ ρ1 → x ∈ ball (0 : PlaneCoord) ρ :=
    fun x hx => mem_ball.2 (hx.trans_lt a3)
  have hfb : ∀ x, ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2 ≤
      (ball (0 : PlaneCoord) ρ).indicator (fun y => A_L * Q y) x := by
    intro x
    by_cases hx : dist x (0 : PlaneCoord) ≤ ρ1
    · have hxρ := hsupp x hx
      have hxU : x ∈ U := ball_subset_ball h2.le hxρ
      rw [Set.indicator_of_mem hxρ]
      have e : D [0] ζ x + B x (D [1] ζ x) =
          φ x • (D [0] g x + B x (D [1] g x)) +
            ((fderiv ℝ φ x (planeDir 0)) • g x +
              (fderiv ℝ φ x (planeDir 1)) • B x (g x)) := by
        rw [hder 0 x hxU, hder 1 x hxU, map_add, _root_.map_smul, _root_.map_smul, smul_add]
        abel
      have hφ1 : ‖φ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg φ.nonneg]
        exact φ.le_one
      have hdφ : ∀ i : Fin 2, ‖fderiv ℝ φ x (planeDir i)‖ ≤ M := by
        intro i
        refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
        rw [norm_planeDir, mul_one]
        exact hM x
      have h1' : ‖φ x • (D [0] g x + B x (D [1] g x))‖ ≤ ‖D [0] g x + B x (D [1] g x)‖ := by
        rw [norm_smul]
        simpa using mul_le_mul_of_nonneg_right hφ1 (norm_nonneg (D [0] g x + B x (D [1] g x)))
      have h2' : ‖(fderiv ℝ φ x (planeDir 0)) • g x +
            (fderiv ℝ φ x (planeDir 1)) • B x (g x)‖ ≤ M * (1 + K) * ‖g x‖ := by
        have p1 : ‖(fderiv ℝ φ x (planeDir 0)) • g x‖ ≤ M * ‖g x‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hdφ 0) (norm_nonneg _)
        have p2 : ‖(fderiv ℝ φ x (planeDir 1)) • B x (g x)‖ ≤ M * K * ‖g x‖ := by
          rw [norm_smul]
          calc ‖fderiv ℝ φ x (planeDir 1)‖ * ‖B x (g x)‖
              ≤ M * (‖B x‖ * ‖g x‖) :=
                mul_le_mul (hdφ 1) ((B x).le_opNorm _) (norm_nonneg _) hM0
            _ ≤ M * (K * ‖g x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hB0 x hxU) (norm_nonneg _)) hM0
            _ = M * K * ‖g x‖ := by ring
        calc ‖(fderiv ℝ φ x (planeDir 0)) • g x +
                (fderiv ℝ φ x (planeDir 1)) • B x (g x)‖
            ≤ ‖(fderiv ℝ φ x (planeDir 0)) • g x‖ +
                ‖(fderiv ℝ φ x (planeDir 1)) • B x (g x)‖ := norm_add_le _ _
          _ ≤ M * ‖g x‖ + M * K * ‖g x‖ := add_le_add p1 p2
          _ = M * (1 + K) * ‖g x‖ := by ring
      have htri : ‖D [0] ζ x + B x (D [1] ζ x)‖ ≤
          ‖D [0] g x + B x (D [1] g x)‖ + M * (1 + K) * ‖g x‖ := by
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add h1' h2')
      have hsq' : ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2 ≤
          2 * ‖D [0] g x + B x (D [1] g x)‖ ^ 2 + 2 * (M * (1 + K)) ^ 2 * ‖g x‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs : (‖D [0] g x + B x (D [1] g x)‖ + M * (1 + K) * ‖g x‖) ^ 2 ≤
            2 * ‖D [0] g x + B x (D [1] g x)‖ ^ 2 + 2 * (M * (1 + K) * ‖g x‖) ^ 2 := by
          nlinarith only [sq_nonneg (‖D [0] g x + B x (D [1] g x)‖ - M * (1 + K) * ‖g x‖)]
        calc ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2
            ≤ 2 * ‖D [0] g x + B x (D [1] g x)‖ ^ 2 + 2 * (M * (1 + K) * ‖g x‖) ^ 2 :=
              hp.trans hcs
          _ = 2 * ‖D [0] g x + B x (D [1] g x)‖ ^ 2 + 2 * (M * (1 + K)) ^ 2 * ‖g x‖ ^ 2 := by
              ring
      have hq1 := hLg x hxρ
      have hq2 := hgg x hxρ
      have hq2' : 2 * (M * (1 + K)) ^ 2 * ‖g x‖ ^ 2 ≤
          2 * (M * (1 + K)) ^ 2 * (C_g * Q x) :=
        mul_le_mul_of_nonneg_left hq2 (by positivity)
      calc ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2
          ≤ 2 * (C_L * Q x) + 2 * (M * (1 + K)) ^ 2 * (C_g * Q x) := by
            linarith only [hsq', hq1, hq2']
        _ = A_L * Q x := by rw [hAL]; ring
    · have hx' := not_le.1 hx
      rw [hζD0 0 x hx', hζD0 1 x hx']
      simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Set.indicator_nonneg (fun y hy => mul_nonneg hAL0 (hQ0 y (ball_subset_ball h2.le hy))) x
  have hzb : ∀ x, ‖ζ x‖ ^ 2 ≤ (ball (0 : PlaneCoord) ρ).indicator (fun y => C_g * Q y) x := by
    intro x
    by_cases hx : dist x (0 : PlaneCoord) ≤ ρ1
    · have hxρ := hsupp x hx
      rw [Set.indicator_of_mem hxρ]
      have h1' : ‖ζ x‖ ≤ ‖g x‖ := by
        rw [hζd, norm_smul, Real.norm_of_nonneg φ.nonneg]
        simpa using mul_le_mul_of_nonneg_right (φ.le_one (x := x)) (norm_nonneg (g x))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans (hgg x hxρ)
    · rw [hζ0 x (not_le.1 hx)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun y hy => mul_nonneg hCg (hQ0 y (ball_subset_ball h2.le hy))) x
  have hind : ∀ A : ℝ, Integrable ((ball (0 : PlaneCoord) ρ).indicator fun y => A * Q y) ∧
      ∫ y, (ball (0 : PlaneCoord) ρ).indicator (fun y => A * Q y) y = A * IQ := by
    intro A
    refine ⟨IntegrableOn.integrable_indicator (Integrable.const_mul hQi A) measurableSet_ball, ?_⟩
    rw [integral_indicator measurableSet_ball, integral_mul_left]
  have If : ∫ x, ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2 ≤ A_L * IQ := by
    rw [← (hind A_L).2]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hind A_L).1
      (Eventually.of_forall hfb)
  have Iz : ∫ x, ‖ζ x‖ ^ 2 ≤ C_g * IQ := by
    rw [← (hind C_g).2]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hind C_g).1
      (Eventually.of_forall hzb)
  have hab : ∫ x, (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) ≤ CE * IQ := by
    refine hE.trans ?_
    have k1 : (0 : ℝ) ≤ 2 * (1 + K ^ 2) := by positivity
    have k2 : (0 : ℝ) ≤ 4 * K ^ 2 := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left If k1)
      (mul_le_mul_of_nonneg_left Iz k2)).trans (le_of_eq ?_)
    rw [hCE]
    ring
  have hζD : ∀ α : List (Fin 2), ContDiff ℝ ∞ (D α ζ) := fun α =>
    contDiffOn_univ.1 (contDiffOn_D isOpen_univ hζ.contDiffOn α)
  have hiab : Integrable fun x => ‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport
      (((hζD [0]).continuous.norm.pow 2).add ((hζD [1]).continuous.norm.pow 2)) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : PlaneCoord) ρ1)
      fun x hx => ?_
    rw [mem_closedBall]
    exact le_of_not_lt fun h => hx (by simp [hζD0 0 x h, hζD0 1 x h])
  have heq : ∀ x ∈ ball (0 : PlaneCoord) ρ', ∀ i : Fin 2, D [i] ζ x = D [i] g x := by
    intro x hx i
    have he : ζ =ᶠ[𝓝 x] g := by
      refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => ?_
      have hy' : y ∈ closedBall (0 : PlaneCoord) ρ0 := by
        rw [mem_ball] at hy
        rw [mem_closedBall]
        exact (hy.trans a1).le
      show φ y • g y = g y
      rw [φ.one_of_mem_closedBall hy', one_smul]
    show fderiv ℝ ζ x (planeDir i) = _
    rw [he.fderiv_eq]
    rfl
  calc ∫ x in ball (0 : PlaneCoord) ρ', (‖D [0] g x‖ ^ 2 + ‖D [1] g x‖ ^ 2)
      = ∫ x in ball (0 : PlaneCoord) ρ', (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [heq x hx 0, heq x hx 1]
    _ ≤ ∫ x, (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) :=
        setIntegral_le_integral hiab
          (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ CE * IQ := hab

/-! ### Differentiated Cauchy-Riemann equations for `B = j ∘ W` -/

section DiffCR

private theorem fderiv_comp_clm_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → F →L[ℝ] G} {W : E → F} {u : E → F} {y : E} (v : E)
    (hg : DifferentiableAt ℝ g (W y)) (hW : DifferentiableAt ℝ W y)
    (hu : DifferentiableAt ℝ u y) :
    fderiv ℝ (fun z => g (W z) (u z)) y v =
      fderiv ℝ g (W y) (fderiv ℝ W y v) (u y) + g (W y) (fderiv ℝ u y v) := by
  have hc : HasFDerivAt (fun z => g (W z)) ((fderiv ℝ g (W y)).comp (fderiv ℝ W y)) y :=
    hg.hasFDerivAt.comp y hW.hasFDerivAt
  rw [fderiv_clm_apply hc.differentiableAt hu, hc.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]

variable {n : ℕ} {j : BallModel n → BallModel n →L[ℝ] BallModel n}
  {W : PlaneCoord → BallModel n}

private theorem contDiffOn_compJ (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1) :
    ContDiffOn ℝ ∞ (fun y => j (W y)) (ball (0 : PlaneCoord) 1) :=
  hj.smooth.comp hW hWball

private theorem fderiv_compJ (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) :
    fderiv ℝ (fun z => j (W z)) y = (fderiv ℝ j (W y)).comp (fderiv ℝ W y) := by
  have hjd : DifferentiableAt ℝ j (W y) :=
    (hj.smooth.contDiffAt (isOpen_ball.mem_nhds (hWball y hy))).differentiableAt
      (by exact_mod_cast le_top)
  have hWd : DifferentiableAt ℝ W y := diffAt isOpen_ball hW hy
  exact (hjd.hasFDerivAt.comp y hWd.hasFDerivAt).fderiv

private theorem D1_compJ (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    (a : Fin 2) {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) :
    D [a] (fun z => j (W z)) y = fderiv ℝ j (W y) (D [a] W y) := by
  show fderiv ℝ (fun z => j (W z)) y (planeDir a) = _
  rw [fderiv_compJ hj hW hWball hy]
  rfl

private theorem D2_compJ (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    (b a : Fin 2) {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) :
    D [b, a] (fun z => j (W z)) y =
      fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y) +
        fderiv ℝ j (W y) (D [b, a] W y) := by
  have hev : D [a] (fun z => j (W z)) =ᶠ[𝓝 y] fun z => fderiv ℝ j (W z) (D [a] W z) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz => D1_compJ hj hW hWball a hz
  have hjd2 : DifferentiableAt ℝ (fderiv ℝ j) (W y) :=
    ((hj.smooth.contDiffAt (isOpen_ball.mem_nhds (hWball y hy))).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt le_rfl
  have hWd : DifferentiableAt ℝ W y := diffAt isOpen_ball hW hy
  have hu : DifferentiableAt ℝ (D [a] W) y := diffAt_D isOpen_ball hW [a] hy
  show fderiv ℝ (D [a] (fun z => j (W z))) y (planeDir b) = _
  rw [hev.fderiv_eq]
  exact fderiv_comp_clm_apply (planeDir b) hjd2 hWd hu

private theorem norm_D1_W_le {y : PlaneCoord} (hgrad : ‖fderiv ℝ W y‖ ≤ 1) (a : Fin 2) :
    ‖D [a] W y‖ ≤ 1 := by
  show ‖fderiv ℝ W y (planeDir a)‖ ≤ 1
  calc ‖fderiv ℝ W y (planeDir a)‖
      ≤ ‖fderiv ℝ W y‖ * ‖planeDir a‖ := (fderiv ℝ W y).le_opNorm _
    _ = ‖fderiv ℝ W y‖ := by rw [norm_planeDir, mul_one]
    _ ≤ 1 := hgrad

private theorem norm_fderiv_compJ_le (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) (hgrad : ‖fderiv ℝ W y‖ ≤ 1) :
    ‖fderiv ℝ (fun z => j (W z)) y‖ ≤ 1 := by
  rw [fderiv_compJ hj hW hWball hy]
  calc ‖(fderiv ℝ j (W y)).comp (fderiv ℝ W y)‖
      ≤ ‖fderiv ℝ j (W y)‖ * ‖fderiv ℝ W y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (hj.fderiv_le _ (hWball y hy)) hgrad (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem norm_D1_compJ_le (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    (a : Fin 2) {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1)
    (hgrad : ‖fderiv ℝ W y‖ ≤ 1) :
    ‖D [a] (fun z => j (W z)) y‖ ≤ 1 := by
  show ‖fderiv ℝ (fun z => j (W z)) y (planeDir a)‖ ≤ 1
  calc ‖fderiv ℝ (fun z => j (W z)) y (planeDir a)‖
      ≤ ‖fderiv ℝ (fun z => j (W z)) y‖ * ‖planeDir a‖ :=
        (fderiv ℝ (fun z => j (W z)) y).le_opNorm _
    _ = ‖fderiv ℝ (fun z => j (W z)) y‖ := by rw [norm_planeDir, mul_one]
    _ ≤ 1 := norm_fderiv_compJ_le hj hW hWball hy hgrad

/-- First differentiated Cauchy-Riemann equation:
`D [0] (D [a] W) + B (D [1] (D [a] W)) = -(D [a] B) (D [1] W)`. -/
private theorem cr_diff1 (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    (hCR : ∀ y ∈ ball (0 : PlaneCoord) 1, D [0] W y + j (W y) (D [1] W y) = 0)
    (a : Fin 2) {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) :
    D [0] (D [a] W) y + j (W y) (D [1] (D [a] W) y) =
      -(D [a] (fun z => j (W z)) y (D [1] W y)) := by
  set B : PlaneCoord → BallModel n →L[ℝ] BallModel n := fun z => j (W z)
  have hB : ContDiffOn ℝ ∞ B (ball (0 : PlaneCoord) 1) := contDiffOn_compJ hj hW hWball
  have hev : (fun z => D [0] W z + B z (D [1] W z)) =ᶠ[𝓝 y] fun _ => (0 : BallModel n) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hCR
  have hd0 : DifferentiableAt ℝ (D [0] W) y := diffAt_D isOpen_ball hW [0] hy
  have hdB : DifferentiableAt ℝ B y := diffAt isOpen_ball hB hy
  have hd1 : DifferentiableAt ℝ (D [1] W) y := diffAt_D isOpen_ball hW [1] hy
  have hfd : fderiv ℝ (fun z => D [0] W z + B z (D [1] W z)) y (planeDir a) = 0 := by
    rw [hev.fderiv_eq]
    simp
  rw [fderiv_add hd0 (hdB.clm_apply hd1), ContinuousLinearMap.add_apply,
    fderiv_clm_apply hdB hd1] at hfd
  have hsw0 : D [a, 0] W y = D [0, a] W y := D_swap isOpen_ball hW a 0 hy
  have hsw1 : D [a, 1] W y = D [1, a] W y := D_swap isOpen_ball hW a 1 hy
  change D [a, 0] W y + (B y (D [a, 1] W y) + D [a] B y (D [1] W y)) = 0 at hfd
  rw [hsw0, hsw1] at hfd
  change D [0, a] W y + B y (D [1, a] W y) = -(D [a] B y (D [1] W y))
  exact eq_neg_of_add_eq_zero_left (by rw [add_assoc]; exact hfd)

/-- Second differentiated Cauchy-Riemann equation:
`D [0] (D [b, a] W) + B (D [1] (D [b, a] W)) = -(D [b] B (D [1, a] W) + D [b, a] B (D [1] W) + D [a] B (D [b, 1] W))`. -/
private theorem cr_diff2 (hj : ModelJ n j)
    (hW : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1))
    (hWball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1)
    (hCR : ∀ y ∈ ball (0 : PlaneCoord) 1, D [0] W y + j (W y) (D [1] W y) = 0)
    (b a : Fin 2) {y : PlaneCoord} (hy : y ∈ ball (0 : PlaneCoord) 1) :
    D [0] (D [b, a] W) y + j (W y) (D [1] (D [b, a] W) y) =
      -(D [b] (fun z => j (W z)) y (D [1, a] W y) +
        D [b, a] (fun z => j (W z)) y (D [1] W y) +
        D [a] (fun z => j (W z)) y (D [b, 1] W y)) := by
  set B : PlaneCoord → BallModel n →L[ℝ] BallModel n := fun z => j (W z)
  have hB : ContDiffOn ℝ ∞ B (ball (0 : PlaneCoord) 1) := contDiffOn_compJ hj hW hWball
  have hWa : ContDiffOn ℝ ∞ (D [a] W) (ball (0 : PlaneCoord) 1) := contDiffOn_D isOpen_ball hW [a]
  have hev : (fun z => (D [0, a] W z + B z (D [1, a] W z)) + D [a] B z (D [1] W z)) =ᶠ[𝓝 y]
      fun _ => (0 : BallModel n) := by
    refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz => ?_
    have h1 := cr_diff1 hj hW hWball hCR a hz
    change D [0, a] W z + B z (D [1, a] W z) = -(D [a] B z (D [1] W z)) at h1
    rw [h1, neg_add_cancel]
  have hd0a : DifferentiableAt ℝ (D [0, a] W) y := diffAt_D isOpen_ball hW [0, a] hy
  have hdB : DifferentiableAt ℝ B y := diffAt isOpen_ball hB hy
  have hd1a : DifferentiableAt ℝ (D [1, a] W) y := diffAt_D isOpen_ball hW [1, a] hy
  have hdBa : DifferentiableAt ℝ (D [a] B) y := diffAt_D isOpen_ball hB [a] hy
  have hd1 : DifferentiableAt ℝ (D [1] W) y := diffAt_D isOpen_ball hW [1] hy
  have hfd : fderiv ℝ (fun z => (D [0, a] W z + B z (D [1, a] W z)) +
      D [a] B z (D [1] W z)) y (planeDir b) = 0 := by
    rw [hev.fderiv_eq]
    simp
  rw [fderiv_add (hd0a.add (hdB.clm_apply hd1a)) (hdBa.clm_apply hd1),
    ContinuousLinearMap.add_apply, fderiv_add hd0a (hdB.clm_apply hd1a),
    ContinuousLinearMap.add_apply, fderiv_clm_apply hdB hd1a, fderiv_clm_apply hdBa hd1] at hfd
  have hsw0 : D [b, 0] (D [a] W) y = D [0, b] (D [a] W) y := D_swap isOpen_ball hWa b 0 hy
  have hsw1 : D [b, 1] (D [a] W) y = D [1, b] (D [a] W) y := D_swap isOpen_ball hWa b 1 hy
  change (D [b, 0] (D [a] W) y + (B y (D [b, 1] (D [a] W) y) + D [b] B y (D [1, a] W y))) +
    (D [a] B y (D [b, 1] W y) + D [b, a] B y (D [1] W y)) = 0 at hfd
  rw [hsw0, hsw1] at hfd
  change D [0, b] (D [a] W) y + B y (D [1, b] (D [a] W) y) =
    -(D [b] B y (D [1, a] W y) + D [b, a] B y (D [1] W y) + D [a] B y (D [b, 1] W y))
  exact eq_neg_of_add_eq_zero_left (by
    calc (D [0, b] (D [a] W) y + B y (D [1, b] (D [a] W) y)) +
            (D [b] B y (D [1, a] W y) + D [b, a] B y (D [1] W y) + D [a] B y (D [b, 1] W y))
        = (D [0, b] (D [a] W) y + (B y (D [1, b] (D [a] W) y) + D [b] B y (D [1, a] W y))) +
            (D [a] B y (D [b, 1] W y) + D [b, a] B y (D [1] W y)) := by abel
      _ = 0 := hfd)

end DiffCR

/-! ### Stage 1: `W^{2,2}` energy control of `DW` on `ball 0 (1 / 2)` -/

/-- Under `ModelJ n j` and `‖fderiv ℝ W‖ ≤ 1` on `ball 0 1`, all partial derivatives of `W` of
orders `1, 2, 3` have `L²(ball 0 (1 / 2))` norms squared bounded by `M * E(W, ball 0 1)`. -/
theorem unitBall_W22_energy (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
        (W : PlaneCoord → BallModel n),
        ModelJ n j →
        ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, D [0] W y + j (W y) (D [1] W y) = 0) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, ‖fderiv ℝ W y‖ ≤ 1) →
        let E₀ := ∫ y in ball (0 : PlaneCoord) 1, (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2)
        (∀ a : Fin 2, ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [a] W y‖ ^ 2 ≤ M * E₀) ∧
        (∀ b a : Fin 2, ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [b, a] W y‖ ^ 2 ≤ M * E₀) ∧
        (∀ c b a : Fin 2,
          ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [c, b, a] W y‖ ^ 2 ≤ M * E₀) := by
  obtain ⟨C₁, hC₁0, hstep1⟩ :=
    energy_step_of_rhs n (3 / 4) (7 / 8) 1 2 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂0, hstep2⟩ :=
    energy_step_of_rhs n (1 / 2) (3 / 4) 1 2 16 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set M₁ : ℝ := 1 + 2 * C₁ with hM₁def
  have hM₁0 : 0 ≤ M₁ := by positivity
  set M₂ : ℝ := C₂ * M₁ with hM₂def
  set Mtot : ℝ := max 1 (max M₁ M₂) with hMtotdef
  have hMtot1 : 1 ≤ Mtot := le_max_left _ _
  have hMtotM1 : M₁ ≤ Mtot := (le_max_left _ _).trans (le_max_right _ _)
  have hMtotM2 : M₂ ≤ Mtot := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Mtot, hMtot1, fun j W hj hW hWball hCR hgrad => ?_⟩
  set U : Set PlaneCoord := ball (0 : PlaneCoord) 1
  set B : PlaneCoord → BallModel n →L[ℝ] BallModel n := fun y => j (W y)
  have hBU : ContDiffOn ℝ ∞ B U := contDiffOn_compJ hj hW hWball
  have hBsq : ∀ x ∈ U, ∀ v, B x (B x v) = -v := fun x hx v => hj.sq (W x) (hWball x hx) v
  have hB0 : ∀ x ∈ U, ‖B x‖ ≤ 2 := fun x hx => hj.norm_le (W x) (hWball x hx)
  have hB1 : ∀ x ∈ U, ‖fderiv ℝ B x‖ ≤ 2 := fun x hx =>
    (norm_fderiv_compJ_le hj hW hWball hx (hgrad x hx)).trans (by norm_num)
  let Q₁ : PlaneCoord → ℝ := fun y => ‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2
  let Q₂ : PlaneCoord → ℝ := fun y =>
    (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2) +
      ((‖D [0, 0] W y‖ ^ 2 + ‖D [1, 0] W y‖ ^ 2) +
       (‖D [0, 1] W y‖ ^ 2 + ‖D [1, 1] W y‖ ^ 2))
  have hDc : ∀ α : List (Fin 2), ContinuousOn (fun y => ‖D α W y‖ ^ 2) U := fun α =>
    ((contDiffOn_D isOpen_ball hW α).continuousOn.norm).pow 2
  have hQ₁c : ContinuousOn Q₁ U := (hDc [0]).add (hDc [1])
  have hQ₂c : ContinuousOn Q₂ U :=
    hQ₁c.add (((hDc [0, 0]).add (hDc [1, 0])).add ((hDc [0, 1]).add (hDc [1, 1])))
  have hQ₁0 : ∀ y ∈ U, 0 ≤ Q₁ y := fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ₂0 : ∀ y ∈ U, 0 ≤ Q₂ y := fun y hy =>
    add_nonneg (hQ₁0 y hy)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  set E₀ : ℝ := ∫ y in U, Q₁ y
  have hE₀0 : 0 ≤ E₀ := integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ₁_int : IntegrableOn Q₁ U := by
    have hbd : ∀ y ∈ U, Q₁ y ≤ 2 := by
      intro y hy
      have d0 : ‖D [0] W y‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_D1_W_le (hgrad y hy) 0) 2
      have d1 : ‖D [1] W y‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_D1_W_le (hgrad y hy) 1) 2
      change ‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2 ≤ 2
      linarith only [d0, d1]
    have hconst : IntegrableOn (fun _ : PlaneCoord => (2 : ℝ)) U :=
      integrableOn_const.2 (Or.inr measure_ball_lt_top)
    exact hconst.mono'
      (hQ₁c.aestronglyMeasurable measurableSet_ball)
      ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun y hy => by
          rw [Real.norm_of_nonneg (hQ₁0 y hy)]
          exact hbd y hy))
  have hE_78 : ∫ y in ball (0 : PlaneCoord) (7 / 8), Q₁ y ≤ E₀ :=
    setIntegral_mono_set hQ₁_int
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (HasSubset.Subset.eventuallyLE (ball_subset_ball (by norm_num)))
  have hD1_le_Q1 : ∀ (a : Fin 2) (y : PlaneCoord), ‖D [a] W y‖ ^ 2 ≤ Q₁ y := by
    intro a y
    fin_cases a
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hD2_ball : ∀ a : Fin 2,
      ∫ y in ball (0 : PlaneCoord) (3 / 4), (‖D [0, a] W y‖ ^ 2 + ‖D [1, a] W y‖ ^ 2) ≤
        C₁ * E₀ := by
    intro a
    have hstep := hstep1 B (D [a] W) Q₁ hBU (contDiffOn_D isOpen_ball hW [a]) hQ₁c hQ₁0
      hBsq hB0 hB1
      (fun y hy => by
        have hyU : y ∈ U := ball_subset_ball (by norm_num) hy
        rw [cr_diff1 hj hW hWball hCR a hyU, norm_neg, one_mul]
        have h1' : ‖D [a] B y (D [1] W y)‖ ≤ ‖D [1] W y‖ := by
          calc ‖D [a] B y (D [1] W y)‖
              ≤ ‖D [a] B y‖ * ‖D [1] W y‖ := (D [a] B y).le_opNorm _
            _ ≤ 1 * ‖D [1] W y‖ :=
                mul_le_mul_of_nonneg_right (norm_D1_compJ_le hj hW hWball a hyU (hgrad y hyU))
                  (norm_nonneg _)
            _ = ‖D [1] W y‖ := one_mul _
        exact (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans (hD1_le_Q1 1 y))
      (fun y _ => by
        rw [one_mul]
        exact hD1_le_Q1 a y)
    exact hstep.trans (mul_le_mul_of_nonneg_left hE_78 hC₁0)
  have hQ₂_int34 : ∫ y in ball (0 : PlaneCoord) (3 / 4), Q₂ y ≤ M₁ * E₀ := by
    have iQ1 : IntegrableOn Q₁ (ball (0 : PlaneCoord) (3 / 4)) := intOn (by norm_num) hQ₁c
    have i0 : IntegrableOn (fun y => ‖D [0, 0] W y‖ ^ 2 + ‖D [1, 0] W y‖ ^ 2)
        (ball (0 : PlaneCoord) (3 / 4)) := intOn (by norm_num) ((hDc [0, 0]).add (hDc [1, 0]))
    have i1 : IntegrableOn (fun y => ‖D [0, 1] W y‖ ^ 2 + ‖D [1, 1] W y‖ ^ 2)
        (ball (0 : PlaneCoord) (3 / 4)) := intOn (by norm_num) ((hDc [0, 1]).add (hDc [1, 1]))
    have hE34 : ∫ y in ball (0 : PlaneCoord) (3 / 4), Q₁ y ≤ E₀ :=
      setIntegral_mono_set hQ₁_int
        (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (HasSubset.Subset.eventuallyLE (ball_subset_ball (by norm_num)))
    have hsum : ∫ y in ball (0 : PlaneCoord) (3 / 4), Q₂ y =
        (∫ y in ball (0 : PlaneCoord) (3 / 4), Q₁ y) +
          ((∫ y in ball (0 : PlaneCoord) (3 / 4), (‖D [0, 0] W y‖ ^ 2 + ‖D [1, 0] W y‖ ^ 2)) +
           (∫ y in ball (0 : PlaneCoord) (3 / 4), (‖D [0, 1] W y‖ ^ 2 + ‖D [1, 1] W y‖ ^ 2))) := by
      have h1 := integral_add iQ1 (i0.add i1)
      have h2 := integral_add i0 i1
      exact h1.trans (congrArg (fun t => (∫ y in ball (0 : PlaneCoord) (3 / 4), Q₁ y) + t) h2)
    rw [hsum, hM₁def]
    have h0 := hD2_ball 0
    have h1 := hD2_ball 1
    linarith only [hE34, h0, h1]
  have hD2_le_Q2 : ∀ (p q : Fin 2) (y : PlaneCoord), ‖D [p, q] W y‖ ^ 2 ≤ Q₂ y := by
    intro p q y
    have hnn1 : 0 ≤ Q₁ y := add_nonneg (sq_nonneg _) (sq_nonneg _)
    fin_cases p <;> fin_cases q
    · exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
        (le_add_of_nonneg_left hnn1)
    · exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
        (le_add_of_nonneg_left hnn1)
    · exact ((le_add_of_nonneg_left (sq_nonneg _)).trans
        (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
        (le_add_of_nonneg_left hnn1)
    · exact ((le_add_of_nonneg_left (sq_nonneg _)).trans
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
        (le_add_of_nonneg_left hnn1)
  have hD1_le_Q2 : ∀ (y : PlaneCoord), ‖D [1] W y‖ ^ 2 ≤ Q₂ y := fun y =>
    (hD1_le_Q1 1 y).trans (le_add_of_nonneg_right
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hD3_ball : ∀ (b a : Fin 2),
      ∫ y in ball (0 : PlaneCoord) (1 / 2),
        (‖D [0, b, a] W y‖ ^ 2 + ‖D [1, b, a] W y‖ ^ 2) ≤ M₂ * E₀ := by
    intro b a
    have hstep := hstep2 B (D [b, a] W) Q₂ hBU (contDiffOn_D isOpen_ball hW [b, a]) hQ₂c hQ₂0
      hBsq hB0 hB1
      (fun y hy => by
        have hyU : y ∈ U := ball_subset_ball (by norm_num) hy
        rw [cr_diff2 hj hW hWball hCR b a hyU, norm_neg]
        have h1' : ‖D [b] B y (D [1, a] W y)‖ ≤ ‖D [1, a] W y‖ := by
          calc ‖D [b] B y (D [1, a] W y)‖
              ≤ ‖D [b] B y‖ * ‖D [1, a] W y‖ := (D [b] B y).le_opNorm _
            _ ≤ 1 * ‖D [1, a] W y‖ :=
                mul_le_mul_of_nonneg_right (norm_D1_compJ_le hj hW hWball b hyU (hgrad y hyU))
                  (norm_nonneg _)
            _ = ‖D [1, a] W y‖ := one_mul _
        have h2' : ‖D [a] B y (D [b, 1] W y)‖ ≤ ‖D [b, 1] W y‖ := by
          calc ‖D [a] B y (D [b, 1] W y)‖
              ≤ ‖D [a] B y‖ * ‖D [b, 1] W y‖ := (D [a] B y).le_opNorm _
            _ ≤ 1 * ‖D [b, 1] W y‖ :=
                mul_le_mul_of_nonneg_right (norm_D1_compJ_le hj hW hWball a hyU (hgrad y hyU))
                  (norm_nonneg _)
            _ = ‖D [b, 1] W y‖ := one_mul _
        have h3' : ‖D [b, a] B y (D [1] W y)‖ ≤ ‖D [1] W y‖ + ‖D [b, a] W y‖ := by
          rw [D2_compJ hj hW hWball b a hyU, ContinuousLinearMap.add_apply]
          have t1 : ‖fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y) (D [1] W y)‖ ≤
              ‖D [1] W y‖ := by
            have hB' : ‖fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y)‖ ≤ 1 := by
              calc ‖fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y)‖
                  ≤ ‖D [b] W y‖ * ‖D [a] W y‖ :=
                    hj.fderiv2_apply_le _ (hWball y hyU) (D [b] W y) (D [a] W y)
                _ ≤ 1 * 1 := mul_le_mul (norm_D1_W_le (hgrad y hyU) b)
                    (norm_D1_W_le (hgrad y hyU) a) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y) (D [1] W y)‖
                ≤ ‖fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y)‖ * ‖D [1] W y‖ :=
                  (fderiv ℝ (fderiv ℝ j) (W y) (D [b] W y) (D [a] W y)).le_opNorm _
              _ ≤ 1 * ‖D [1] W y‖ := mul_le_mul_of_nonneg_right hB' (norm_nonneg _)
              _ = ‖D [1] W y‖ := one_mul _
          have t2 : ‖fderiv ℝ j (W y) (D [b, a] W y) (D [1] W y)‖ ≤ ‖D [b, a] W y‖ := by
            have hC' : ‖fderiv ℝ j (W y) (D [b, a] W y)‖ ≤ ‖D [b, a] W y‖ := by
              calc ‖fderiv ℝ j (W y) (D [b, a] W y)‖
                  ≤ ‖fderiv ℝ j (W y)‖ * ‖D [b, a] W y‖ := (fderiv ℝ j (W y)).le_opNorm _
                _ ≤ 1 * ‖D [b, a] W y‖ :=
                    mul_le_mul_of_nonneg_right (hj.fderiv_le _ (hWball y hyU)) (norm_nonneg _)
                _ = ‖D [b, a] W y‖ := one_mul _
            calc ‖fderiv ℝ j (W y) (D [b, a] W y) (D [1] W y)‖
                ≤ ‖fderiv ℝ j (W y) (D [b, a] W y)‖ * ‖D [1] W y‖ :=
                  (fderiv ℝ j (W y) (D [b, a] W y)).le_opNorm _
              _ ≤ ‖D [b, a] W y‖ * 1 :=
                  mul_le_mul hC' (norm_D1_W_le (hgrad y hyU) 1) (norm_nonneg _) (norm_nonneg _)
              _ = ‖D [b, a] W y‖ := mul_one _
          exact (norm_add_le _ _).trans (add_le_add t1 t2)
        set x1 := ‖D [1, a] W y‖
        set x2 := ‖D [1] W y‖
        set x3 := ‖D [b, a] W y‖
        set x4 := ‖D [b, 1] W y‖
        have hsum_norm : ‖D [b] B y (D [1, a] W y) + D [b, a] B y (D [1] W y) +
            D [a] B y (D [b, 1] W y)‖ ≤ x1 + x2 + x3 + x4 := by
          have ha1 := norm_add_le (D [b] B y (D [1, a] W y) + D [b, a] B y (D [1] W y))
            (D [a] B y (D [b, 1] W y))
          have ha2 := norm_add_le (D [b] B y (D [1, a] W y)) (D [b, a] B y (D [1] W y))
          linarith only [ha1, ha2, h1', h2', h3']
        have hsq4 : (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
          nlinarith only [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
            sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
        have hx1 : x1 ^ 2 ≤ Q₂ y := hD2_le_Q2 1 a y
        have hx2 : x2 ^ 2 ≤ Q₂ y := hD1_le_Q2 y
        have hx3 : x3 ^ 2 ≤ Q₂ y := hD2_le_Q2 b a y
        have hx4 : x4 ^ 2 ≤ Q₂ y := hD2_le_Q2 b 1 y
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
        linarith only [hpow, hsq4, hx1, hx2, hx3, hx4])
      (fun y _ => by
        rw [one_mul]
        exact hD2_le_Q2 b a y)
    exact hstep.trans ((mul_le_mul_of_nonneg_left hQ₂_int34 hC₂0).trans_eq (by rw [hM₂def]; ring))
  have hQ₁_int12 : ∫ y in ball (0 : PlaneCoord) (1 / 2), Q₁ y ≤ E₀ :=
    setIntegral_mono_set hQ₁_int
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (HasSubset.Subset.eventuallyLE (ball_subset_ball (by norm_num)))
  have hQ₂_int12 : ∫ y in ball (0 : PlaneCoord) (1 / 2), Q₂ y ≤ M₁ * E₀ :=
    (setIntegral_mono_set (intOn (by norm_num) hQ₂c)
      (Eventually.of_forall fun y =>
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      (HasSubset.Subset.eventuallyLE (ball_subset_ball (by norm_num)))).trans hQ₂_int34
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h1 : ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [a] W y‖ ^ 2 ≤
        ∫ y in ball (0 : PlaneCoord) (1 / 2), Q₁ y :=
      setIntegral_mono_on (intOn (by norm_num) (hDc [a])) (intOn (by norm_num) hQ₁c)
        measurableSet_ball fun y _ => hD1_le_Q1 a y
    exact h1.trans (hQ₁_int12.trans (le_mul_of_one_le_left hE₀0 hMtot1))
  · intro b a
    have h1 : ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [b, a] W y‖ ^ 2 ≤
        ∫ y in ball (0 : PlaneCoord) (1 / 2), Q₂ y :=
      setIntegral_mono_on (intOn (by norm_num) (hDc [b, a])) (intOn (by norm_num) hQ₂c)
        measurableSet_ball fun y _ => hD2_le_Q2 b a y
    exact h1.trans (hQ₂_int12.trans (mul_le_mul_of_nonneg_right hMtotM1 hE₀0))
  · intro c b a
    have h1 : ∫ y in ball (0 : PlaneCoord) (1 / 2), ‖D [c, b, a] W y‖ ^ 2 ≤
        ∫ y in ball (0 : PlaneCoord) (1 / 2),
          (‖D [0, b, a] W y‖ ^ 2 + ‖D [1, b, a] W y‖ ^ 2) :=
      setIntegral_mono_on (intOn (by norm_num) (hDc [c, b, a]))
        (intOn (by norm_num) ((hDc [0, b, a]).add (hDc [1, b, a])))
        measurableSet_ball fun y _ => by
          fin_cases c
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
    exact h1.trans ((hD3_ball b a).trans (mul_le_mul_of_nonneg_right hMtotM2 hE₀0))

/-! ### Stage 2: 2D Sobolev embedding `W^{2,2} ↪ C⁰` at the origin -/

/-- Under `ModelJ n j` and `‖fderiv ℝ W‖ ≤ 1` on `ball 0 1`, `‖fderiv ℝ W 0‖` is controlled
by `C * √(E(W, ball 0 1))` with `C > 0` depending only on `n`. -/
theorem unitBall_smallGrad_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
        (W : PlaneCoord → BallModel n),
        ModelJ n j →
        ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, D [0] W y + j (W y) (D [1] W y) = 0) →
        (∀ y ∈ ball (0 : PlaneCoord) 1, ‖fderiv ℝ W y‖ ≤ 1) →
        ‖fderiv ℝ W 0‖ ≤
          C * Real.sqrt (∫ y in ball (0 : PlaneCoord) 1,
            (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2)) := by
  obtain ⟨Mtot, hMtot1, hW22⟩ := unitBall_W22_energy n
  have hMtot0 : 0 ≤ Mtot := zero_le_one.trans hMtot1
  have hRelComp : IsChartRelCompact (ball (0 : PlaneCoord) (1 / 4))
      (ball (0 : PlaneCoord) (1 / 2)) := by
    refine ⟨(isCompact_closedBall (0 : PlaneCoord) (1 / 4)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
  have hp : IsSobolevExponent 2 := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  have hkl : ChartSobolevPointwiseCondition 2 0 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨CS, hCS, hSob⟩ :=
    smoothInteriorEstimate (ball (0 : PlaneCoord) (1 / 2)) (ball (0 : PlaneCoord) (1 / 4))
      isOpen_ball isOpen_ball hRelComp 2 0 2 hp hkl
  set Ncard : ℝ := ((chartMultiIndices 2).card : ℝ) with hNcard
  have hNcard0 : 0 ≤ Ncard := Nat.cast_nonneg _
  set Cfin : ℝ := 1 + 2 * (2 * n : ℝ) * CS * Real.sqrt (Ncard * Mtot) with hCfin
  have hCfin_pos : 0 < Cfin := by positivity
  refine ⟨Cfin, hCfin_pos, fun j W hj hW hWball hCR hgrad => ?_⟩
  set U : Set PlaneCoord := ball (0 : PlaneCoord) 1
  set Wdom : Set PlaneCoord := ball (0 : PlaneCoord) (1 / 2)
  have hWU : Wdom ⊆ U := ball_subset_ball (by norm_num)
  have hWc : closedBall (0 : PlaneCoord) (1 / 2) ⊆ U := closedBall_subset_ball (by norm_num)
  set E₀ : ℝ := ∫ y in U, (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2)
  have hE₀0 : 0 ≤ E₀ := integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨hE1, hE2, hE3⟩ := hW22 j W hj hW hWball hCR hgrad
  have hDc : ∀ α : List (Fin 2), ContinuousOn (fun y => ‖D α W y‖ ^ 2) U := fun α =>
    ((contDiffOn_D isOpen_ball hW α).continuousOn.norm).pow 2
  have hword_bound : ∀ (a : Fin 2) (β : List (Fin 2)), β.length ≤ 2 →
      ∫ y in Wdom, ‖D (β ++ [a]) W y‖ ^ 2 ≤ Mtot * E₀ := by
    intro a β hβ
    rcases β with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, t⟩⟩⟩
    · exact hE1 a
    · exact hE2 c1 a
    · exact hE3 c1 c2 a
    · simp at hβ
  have hcomp : ∀ (a : Fin 2) (i : Fin (2 * n)),
      |(D [a] W 0) i| ≤ CS * Real.sqrt (Ncard * (Mtot * E₀)) := by
    intro a i
    set π : BallModel n →L[ℝ] ℝ := EuclideanSpace.proj i
    set f : PlaneCoord → ℝ := fun y => π (D [a] W y)
    have hfU : ContDiffOn ℝ ∞ f U := π.contDiff.comp_contDiffOn (contDiffOn_D isOpen_ball hW [a])
    have hDf : ∀ β : List (Fin 2), EqOn (D β f) (fun y => π (D (β ++ [a]) W y)) U := fun β => by
      intro y hy
      have h1 := D_clm isOpen_ball π (contDiffOn_D isOpen_ball hW [a]) β hy
      rw [D_append]
      exact h1
    have hDfc : ∀ β : List (Fin 2), ContinuousOn (D β f) U := fun β =>
      (contDiffOn_D isOpen_ball hfU β).continuousOn
    have hmem : ∀ ab ∈ chartMultiIndices 2,
        Memℒp (chartWordDeriv (chartDirectionWord ab) f) 2 (volume.restrict Wdom) := by
      intro ab _
      rw [dirWord_eq, chartWordDeriv_eq]
      set β := List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : PlaneCoord) (1 / 2)).exists_bound_of_continuousOn
        ((hDfc β).mono hWc)
      haveI : IsFiniteMeasure (volume.restrict Wdom) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact Memℒp.of_bound (((hDfc β).mono hWU).aestronglyMeasurable measurableSet_ball) Mb
        ((ae_restrict_iff' measurableSet_ball).2
          (Eventually.of_forall fun y hy => hMb y (ball_subset_closedBall hy)))
    have h0V : (0 : PlaneCoord) ∈ closure (ball (0 : PlaneCoord) (1 / 4)) :=
      subset_closure (mem_ball_self (by norm_num))
    have hS := hSob f (fun m => (hfU.mono hWU).of_le (mod_cast le_top)) hmem 0 h0V 0 le_rfl
    have hval : |(D [a] W 0) i| = ‖iteratedFDeriv ℝ 0 f 0‖ := by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      rfl
    have hterm : ∀ ab ∈ chartMultiIndices 2,
        (∫⁻ y in Wdom, (‖chartWordDeriv (chartDirectionWord ab) f y‖₊ : ℝ≥0∞) ^
          (2 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal (Mtot * E₀) := by
      intro ab hab
      have hab' : ab.1 + ab.2 ≤ 2 := by
        rw [chartMultiIndices, Finset.mem_filter] at hab
        exact hab.2
      rw [dirWord_eq, chartWordDeriv_eq]
      set β := List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1
      have hβlen : β.length ≤ 2 := by
        simp only [β, List.length_append, List.length_replicate]
        exact hab'
      have hDfi : IntegrableOn (fun y => ‖D β f y‖ ^ 2) Wdom :=
        intOn (by norm_num) (((hDfc β).norm).pow 2)
      have hsq_int : ∫ y in Wdom, ‖D β f y‖ ^ 2 ≤ Mtot * E₀ := by
        have hle_D : ∀ y ∈ Wdom, ‖D β f y‖ ^ 2 ≤ ‖D (β ++ [a]) W y‖ ^ 2 := by
          intro y hy
          rw [hDf β (hWU hy)]
          exact pow_le_pow_left₀ (norm_nonneg _) (abs_coord_le (D (β ++ [a]) W y) i) 2
        exact (setIntegral_mono_on hDfi (intOn (by norm_num) (hDc (β ++ [a])))
          measurableSet_ball hle_D).trans (hword_bound a β hβlen)
      have hlin : (∫⁻ y in Wdom, (‖D β f y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) =
          ENNReal.ofReal (∫ y in Wdom, ‖D β f y‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hDfi
          (Eventually.of_forall fun _ => sq_nonneg _)]
        refine setLIntegral_congr_fun measurableSet_ball (Eventually.of_forall fun y _ => ?_)
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlin]
      exact ENNReal.ofReal_le_ofReal hsq_int
    have hME0 : 0 ≤ Mtot * E₀ := mul_nonneg hMtot0 hE₀0
    have hJ : chartJetNormPow Wdom 2 2 (fun ab => chartWordDeriv (chartDirectionWord ab) f) ≤
        ENNReal.ofReal (Ncard * (Mtot * E₀)) := by
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hNcard0, hNcard, ENNReal.ofReal_natCast]
    have hJr : (chartJetNormPow Wdom 2 2 (fun ab => chartWordDeriv (chartDirectionWord ab) f) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal ≤ Real.sqrt (Ncard * (Mtot * E₀)) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
      rw [ENNReal.toReal_ofReal (mul_nonneg hNcard0 hME0)] at h
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg h (by norm_num)
    rw [hval]
    exact hS.trans (mul_le_mul_of_nonneg_left hJr hCS.le)
  have hpart : ∀ a : Fin 2, ‖D [a] W 0‖ ≤ (2 * n : ℝ) * CS * Real.sqrt (Ncard * (Mtot * E₀)) := by
    intro a
    have h1 : ‖D [a] W 0‖ ≤ ∑ i : Fin (2 * n), |(D [a] W 0) i| := by
      set y := D [a] W 0
      conv_lhs => rw [← sum_coords y]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    refine h1.trans ((Finset.sum_le_sum fun i _ => hcomp a i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hfderiv_le : ‖fderiv ℝ W 0‖ ≤ ‖D [0] W 0‖ + ‖D [1] W 0‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      fun v => ?_
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
      rw [Fin.sum_univ_two] at h
      simpa [planeDir] using h.symm
    conv_lhs => rw [hv]
    rw [map_add, _root_.map_smul, _root_.map_smul]
    have h0 : ‖v 0 • fderiv ℝ W 0 (planeDir 0)‖ ≤ ‖D [0] W 0‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_coord_le v 0) (norm_nonneg _)
    have h1 : ‖v 1 • fderiv ℝ W 0 (planeDir 1)‖ ≤ ‖D [1] W 0‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_coord_le v 1) (norm_nonneg _)
    calc ‖v 0 • fderiv ℝ W 0 (planeDir 0) + v 1 • fderiv ℝ W 0 (planeDir 1)‖
        ≤ ‖v 0 • fderiv ℝ W 0 (planeDir 0)‖ + ‖v 1 • fderiv ℝ W 0 (planeDir 1)‖ :=
          norm_add_le _ _
      _ ≤ ‖D [0] W 0‖ * ‖v‖ + ‖D [1] W 0‖ * ‖v‖ := add_le_add h0 h1
      _ = (‖D [0] W 0‖ + ‖D [1] W 0‖) * ‖v‖ := by ring
  have hsq_split : Real.sqrt (Ncard * (Mtot * E₀)) = Real.sqrt (Ncard * Mtot) * Real.sqrt E₀ := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hNcard0 hMtot0)]
  have htot : ‖fderiv ℝ W 0‖ ≤
      (2 * (2 * n : ℝ) * CS * Real.sqrt (Ncard * Mtot)) * Real.sqrt E₀ := by
    have p0 := hpart 0
    have p1 := hpart 1
    rw [hsq_split] at p0 p1
    linarith only [hfderiv_le, p0, p1]
  refine htot.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [hCfin]
  linarith only []

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad
