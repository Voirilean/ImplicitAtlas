import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.QuantizationCore
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ComplexAnnulus
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BreakingStokes
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic

/-!
# Quantization of Concentrating Floer Activity (`exists_activity_quantum`)

Proves piece-wise activity decay for bubble branches, zero-winding main-branch pieces, and
nonzero-winding breaking-neck pieces, and assembles `exists_activity_quantum`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Quantization

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ComplexAnnulus
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BreakingStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.QuantizationCore

private local instance instT2SpaceReal : T2Space ℝ :=
  ⟨fun {x y} hxy => by
    have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hxy))
    refine ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos, Metric.mem_ball_self hpos,
      Set.disjoint_left.2 fun z hzx hzy => ?_⟩
    have h1 := Metric.mem_ball.1 hzx
    have h2 := Metric.mem_ball.1 hzy
    have htri := dist_triangle x z y
    rw [dist_comm x z, Real.dist_eq x y] at htri
    linarith only [h1, h2, htri]⟩

private local instance instLocallyCompactSpaceReal : LocallyCompactSpace ℝ :=
  ⟨fun x s hs => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2), Icc_mem_nhds (by linarith only [hε]) (by linarith only [hε]),
      fun y hy => hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith only [hy.1, hε], by linarith only [hy.2, hε]⟩),
      isCompact_Icc⟩⟩

private local instance instIsLocallyFiniteMeasureVolumeReal : IsLocallyFiniteMeasure (volume : Measure ℝ) :=
  ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩⟩

private local instance instSigmaFiniteVolumeReal : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨{ set := fun n => Set.Icc (-(n : ℝ)) (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      spanning := Set.iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, by rw [abs_lt] at hn; exact ⟨by linarith only [hn.1], by linarith only [hn.2]⟩⟩ }⟩⟩

private local instance instSFiniteVolumeReal : SFinite (volume : Measure ℝ) :=
  inferInstance

section PieceActivityBounds

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

set_option maxHeartbeats 400000 in
/-- Any holomorphic map `f` on an open `U ⊆ ℂ` that is injective on `U` has nonvanishing derivative
everywhere on `U`. -/
lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hd0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  obtain ⟨p, r₁, hps⟩ := hf.analyticAt (hUo.mem_nhds hz₀)
  have hrad_pos : (0 : ℝ≥0∞) < r₁ := hps.r_pos
  -- Pick `r₂ > 0` with `r₂ ≤ r` and `ENNReal.ofReal r₂ < r₁`.
  obtain ⟨r₂, hr₂_pos, hr₂_le_r, hr₂_lt_r₁⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r ∧ ENNReal.ofReal r₂ < r₁ := by
    by_cases htop : r₁ = ⊤
    · exact ⟨r, hr_pos, le_rfl, htop ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨min r (r₁.toReal / 2), lt_min hr_pos (half_pos (ENNReal.toReal_pos hrad_pos.ne' htop)),
        min_le_left _ _, ?_⟩
      have h1 : min r (r₁.toReal / 2) < r₁.toReal :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (ENNReal.toReal_pos hrad_pos.ne' htop))
      calc ENNReal.ofReal (min r (r₁.toReal / 2))
          < ENNReal.ofReal r₁.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hrad_pos.ne' htop)).2 h1
        _ = r₁ := ENNReal.ofReal_toReal htop
  have hps_r₂ : HasFPowerSeriesOnBall f p z₀ (ENNReal.ofReal r₂) :=
    hps.mono (ENNReal.ofReal_pos.2 hr₂_pos) hr₂_lt_r₁.le
  -- Use `pc m := p m (fun _ => 1)` directly to avoid `FormalMultilinearSeries.coeff` simp loops.
  let pc : ℕ → ℂ := fun m => (p m) (fun _ => (1 : ℂ))
  have hpm_val : ∀ (m : ℕ) (w : ℂ), (p m) (fun _ => w) = w ^ m * pc m := fun m w => by
    have h1 := (p m).map_smul_univ (fun _ : Fin m => w) (fun _ => (1 : ℂ))
    simp [pc, smul_eq_mul] at h1 ⊢
  have hc0 : pc 0 = f z₀ := hps_r₂.coeff_zero (fun _ => (1 : ℂ))
  have hc1 : pc 1 = 0 := by
    have h1 : deriv f z₀ = pc 1 := by
      have hfd := hps_r₂.hasFPowerSeriesAt.hasFDerivAt
      rw [hfd.hasDerivAt.deriv]
      simp [pc, continuousMultilinearCurryFin1_apply, Fin.snoc]
    rw [← h1, hd0]
  have hex_nz : ∃ m : ℕ, 2 ≤ m ∧ pc m ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hconst : ∀ z ∈ Metric.ball z₀ r₂, f z = f z₀ := by
      intro z hz
      have hmem : z ∈ EMetric.ball z₀ (ENNReal.ofReal r₂) := by
        rw [EMetric.mem_ball, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).2 (Metric.mem_ball.1 hz)
      have hsum := hps_r₂.hasSum_sub hmem
      have hterms : ∀ m : ℕ, (z - z₀) ^ m * pc m = if m = 0 then f z₀ else 0 := by
        intro m
        rcases m with _ | _ | m'
        · simp [hc0]
        · simp [hc1]
        · simp [hall (m' + 2) (by omega)]
      have hsum' : HasSum (fun m : ℕ => if m = 0 then f z₀ else 0) (f z) := by
        refine hsum.congr_fun fun m => ?_
        rw [hpm_val, hterms m]
      exact (hasSum_ite_eq 0 (f z₀)).unique hsum' |>.symm
    let z₁ : ℂ := z₀ + ((r₂ / 2 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball z₀ r₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [z₁, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hr₂_pos).le]
      exact half_lt_self hr₂_pos
    have hz₁_ne : z₁ ≠ z₀ := by
      intro h; have := sub_eq_zero.2 h
      simp only [z₁, add_sub_cancel_left, Complex.ofReal_eq_zero] at this
      linarith only [this, hr₂_pos]
    exact hz₁_ne (hinj (hr_sub (Metric.ball_subset_ball hr₂_le_r hz₁_mem)) hz₀ (hconst z₁ hz₁_mem))
  classical
  obtain ⟨k, hk_spec, hk_min⟩ : ∃ k : ℕ, (2 ≤ k ∧ pc k ≠ 0) ∧ ∀ m : ℕ, 1 ≤ m → m < k → pc m = 0 := by
    refine ⟨Nat.find hex_nz, Nat.find_spec hex_nz, fun m hm1 hmk => ?_⟩
    by_cases hm2 : 2 ≤ m
    · by_contra hne; exact Nat.find_min hex_nz hmk ⟨hm2, hne⟩
    · have hm_eq : m = 1 := by omega
      subst hm_eq; exact hc1
  let g : ℂ → ℂ := fun z => if z = z₀ then pc k else (f z - f z₀) / (z - z₀) ^ k
  have hg_cont0 : ContinuousAt g z₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hsum_norm : Summable (fun m : ℕ => ‖pc m‖ * (r₂ / 2) ^ m) := by
      have hlt : ENNReal.ofReal (r₂ / 2) < ENNReal.ofReal r₂ :=
        (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).2 (half_lt_self hr₂_pos)
      have h1 := hps_r₂.r_le
      let q_rad : ℝ≥0 := ⟨r₂ / 2, (half_pos hr₂_pos).le⟩
      have hlt' : (q_rad : ℝ≥0∞) < p.radius := by
        refine lt_of_lt_of_le ?_ h1
        change ENNReal.ofReal (r₂ / 2) < ENNReal.ofReal r₂ at hlt
        rwa [ENNReal.ofReal_eq_coe_nnreal (half_pos hr₂_pos).le] at hlt
      have hs := p.summable_norm_mul_pow hlt'
      refine hs.congr fun m => ?_
      have hcm : ‖pc m‖ = ‖p m‖ := by
        apply le_antisymm
        · have hle := (p m).le_opNorm (fun _ => (1 : ℂ))
          simp [pc] at hle ⊢
        · refine (p m).opNorm_le_bound (norm_nonneg (pc m)) fun v => ?_
          have hv : (p m) v = (∏ i : Fin m, v i) • pc m := by
            have h1 := (p m).map_smul_univ v (fun _ => (1 : ℂ))
            simpa only [pc, smul_eq_mul, mul_one] using h1
          rw [hv, norm_smul, norm_prod, mul_comm]
      rw [hcm]; rfl
    let C : ℝ := ∑' m : ℕ, ‖pc (m + k + 1)‖ * (r₂ / 2) ^ m
    have hsum_shift : Summable (fun m : ℕ => ‖pc (m + k + 1)‖ * (r₂ / 2) ^ m) := by
      have h1 : Summable (fun m : ℕ => ‖pc (m + (k + 1))‖ * (r₂ / 2) ^ (m + (k + 1))) :=
        (summable_nat_add_iff (f := fun m : ℕ => ‖pc m‖ * (r₂ / 2) ^ m) (k + 1)).2 hsum_norm
      have h2 := h1.mul_right ((r₂ / 2) ^ (k + 1))⁻¹
      refine h2.congr fun m => ?_
      have hidx : m + (k + 1) = m + k + 1 := by omega
      have hpow_ne : (r₂ / 2) ^ (k + 1) ≠ 0 := pow_ne_zero _ (half_pos hr₂_pos).ne'
      rw [pow_add, mul_assoc, mul_inv_cancel_right₀ hpow_ne, hidx]
    have hC_nn : 0 ≤ C := tsum_nonneg fun m => by positivity
    let δ : ℝ := min (r₂ / 2) (ε / (C + 1))
    refine ⟨δ, lt_min (half_pos hr₂_pos) (by positivity), fun z hz => ?_⟩
    rw [dist_eq_norm] at hz ⊢
    by_cases hzz : z = z₀
    · simp [g, hzz, hε]
    · have hz_ball : z ∈ EMetric.ball z₀ (ENNReal.ofReal r₂) := by
        rw [EMetric.mem_ball, edist_dist, dist_eq_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).2
          (lt_of_lt_of_le (hz.trans_le (min_le_left _ _)) (half_lt_self hr₂_pos).le)
      have hz_half : ‖z - z₀‖ ≤ r₂ / 2 := (hz.trans_le (min_le_left _ _)).le
      have hsum_f : HasSum (fun m : ℕ => (z - z₀) ^ m * pc m) (f z) := by
        refine (hps_r₂.hasSum_sub hz_ball).congr_fun fun m => (hpm_val m (z - z₀)).symm
      have hinit : ∑ m ∈ Finset.range (k + 1), (z - z₀) ^ m * pc m =
          f z₀ + (z - z₀) ^ k * pc k := by
        rw [Finset.sum_range_succ]
        have hmid : ∑ m ∈ Finset.range (k - 1), (z - z₀) ^ (m + 1) * pc (m + 1) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hlt : m + 1 < k := by rw [Finset.mem_range] at hm; omega
            rw [hk_min (m + 1) (by omega) hlt, mul_zero]
        have hk1 : k = (k - 1) + 1 := by omega
        calc (∑ i ∈ Finset.range k, (z - z₀) ^ i * pc i) + (z - z₀) ^ k * pc k
            = (∑ i ∈ Finset.range ((k - 1) + 1), (z - z₀) ^ i * pc i) + (z - z₀) ^ k * pc k := by
                rw [← hk1]
          _ = ((∑ i ∈ Finset.range (k - 1), (z - z₀) ^ (i + 1) * pc (i + 1)) +
                (z - z₀) ^ 0 * pc 0) + (z - z₀) ^ k * pc k := by
                rw [Finset.sum_range_succ']
          _ = f z₀ + (z - z₀) ^ k * pc k := by simp [hmid, hc0]
      have htail := (hasSum_nat_add_iff' (k + 1)).2 hsum_f
      rw [hinit] at htail
      have hsub_eq : f z - f z₀ - (z - z₀) ^ k * pc k =
          ∑' m : ℕ, (z - z₀) ^ (m + (k + 1)) * pc (m + (k + 1)) := by
        rw [htail.tsum_eq]; ring
      have hnorm_sub : ‖f z - f z₀ - (z - z₀) ^ k * pc k‖ ≤ ‖z - z₀‖ ^ (k + 1) * C := by
        rw [hsub_eq]
        have hdom : ∀ m : ℕ, ‖(z - z₀) ^ (m + (k + 1)) * pc (m + (k + 1))‖ ≤
            ‖z - z₀‖ ^ (k + 1) * (‖pc (m + k + 1)‖ * (r₂ / 2) ^ m) := fun m => by
          rw [norm_mul, norm_pow, pow_add, mul_comm (‖z - z₀‖ ^ m), add_assoc]
          have hp : ‖z - z₀‖ ^ m ≤ (r₂ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hz_half m
          have h1 : ‖z - z₀‖ ^ (k + 1) * ‖z - z₀‖ ^ m * ‖pc (m + (k + 1))‖ ≤
              ‖z - z₀‖ ^ (k + 1) * (r₂ / 2) ^ m * ‖pc (m + (k + 1))‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)
          linarith only [h1]
        have hsum_bd : Summable (fun m : ℕ => ‖z - z₀‖ ^ (k + 1) * (‖pc (m + k + 1)‖ * (r₂ / 2) ^ m)) :=
          hsum_shift.mul_left _
        calc ‖∑' m : ℕ, (z - z₀) ^ (m + (k + 1)) * pc (m + (k + 1))‖
            ≤ ∑' m : ℕ, ‖(z - z₀) ^ (m + (k + 1)) * pc (m + (k + 1))‖ := norm_tsum_le_tsum_norm
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum_bd)
          _ ≤ ∑' m : ℕ, ‖z - z₀‖ ^ (k + 1) * (‖pc (m + k + 1)‖ * (r₂ / 2) ^ m) :=
              tsum_le_tsum hdom (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum_bd) hsum_bd
          _ = ‖z - z₀‖ ^ (k + 1) * C := tsum_mul_left
      have hzk_ne : (z - z₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.2 hzz)
      have hg_diff : g z - g z₀ = (f z - f z₀ - (z - z₀) ^ k * pc k) / (z - z₀) ^ k := by
        simp only [g, if_neg hzz, if_pos rfl]
        field_simp [hzk_ne]
      rw [hg_diff, norm_div, norm_pow]
      have hpow_pos : 0 < ‖z - z₀‖ ^ k := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hzz)) k
      rw [div_lt_iff₀ hpow_pos]
      have h1 : ‖z - z₀‖ ^ (k + 1) * C = ‖z - z₀‖ ^ k * (‖z - z₀‖ * C) := by rw [pow_succ]; ring
      have h2 : ‖z - z₀‖ * C < ε := by
        have hlt : ‖z - z₀‖ < ε / (C + 1) := lt_of_lt_of_le hz (min_le_right _ _)
        have h3 : ‖z - z₀‖ * (C + 1) < ε := (lt_div_iff₀ (by positivity)).1 hlt
        nlinarith only [h3, norm_nonneg (z - z₀)]
      calc ‖f z - f z₀ - (z - z₀) ^ k * pc k‖
          ≤ ‖z - z₀‖ ^ (k + 1) * C := hnorm_sub
        _ = ‖z - z₀‖ ^ k * (‖z - z₀‖ * C) := h1
        _ < ‖z - z₀‖ ^ k * ε := mul_lt_mul_of_pos_left h2 hpow_pos
        _ = ε * ‖z - z₀‖ ^ k := mul_comm _ _
  have hg_diff_compl : DifferentiableOn ℂ g (Metric.ball z₀ r₂ \ {z₀}) := by
    have hcon : Set.EqOn g (fun z => (f z - f z₀) / (z - z₀) ^ k) (Metric.ball z₀ r₂ \ {z₀}) :=
      fun z hz => by simp [g, Set.mem_singleton_iff.not.1 hz.2]
    refine DifferentiableOn.congr (fun z hz => ?_) hcon
    have hfd : DifferentiableWithinAt ℂ f (Metric.ball z₀ r₂ \ {z₀}) z :=
      (hf z (hr_sub (Metric.ball_subset_ball hr₂_le_r hz.1))).mono
        (Set.diff_subset.trans ((Metric.ball_subset_ball hr₂_le_r).trans hr_sub))
    exact (hfd.sub (differentiableWithinAt_const _)).div
      ((differentiableWithinAt_id.sub (differentiableWithinAt_const _)).pow k)
      (pow_ne_zero k (sub_ne_zero.2 hz.2))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r₂) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds z₀ hr₂_pos)).1
      ⟨hg_diff_compl, hg_cont0⟩
  let c : ℂ := (pc k)⁻¹
  let q : ℂ → ℂ := fun z => c * g z
  have hq0 : q z₀ = 1 := by simp [q, c, g, inv_mul_cancel₀ hk_spec.2]
  have hq_diff0 : DifferentiableAt ℂ q z₀ :=
    ((hg_diff.differentiableAt (Metric.ball_mem_nhds z₀ hr₂_pos)).const_mul c)
  have hq_slit : q z₀ ∈ Complex.slitPlane := by rw [hq0]; exact Or.inl zero_lt_one
  let h : ℂ → ℂ := fun z => (z - z₀) * Complex.exp (Complex.log (q z) / (k : ℂ))
  have hexp_diff0 : DifferentiableAt ℂ (fun z => Complex.exp (Complex.log (q z) / (k : ℂ))) z₀ :=
    ((hq_diff0.clog hq_slit).div_const (k : ℂ)).cexp
  have hopen_q : IsOpen (Metric.ball z₀ r₂ ∩ q ⁻¹' Complex.slitPlane) :=
    (continuousOn_const.mul hg_diff.continuousOn).isOpen_inter_preimage Metric.isOpen_ball Complex.isOpen_slitPlane
  have hz₀_q : z₀ ∈ Metric.ball z₀ r₂ ∩ q ⁻¹' Complex.slitPlane := ⟨Metric.mem_ball_self hr₂_pos, hq_slit⟩
  have hdiff_h : DifferentiableOn ℂ h (Metric.ball z₀ r₂ ∩ q ⁻¹' Complex.slitPlane) := by
    refine (differentiableOn_id.sub (differentiableOn_const z₀)).mul ?_
    intro z hz
    have hq_d : DifferentiableAt ℂ q z :=
      ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz.1)).const_mul c)
    exact ((hq_d.clog hz.2).div_const (k : ℂ)).cexp.differentiableWithinAt
  have hh_deriv : HasDerivAt h 1 z₀ := by
    have h1 := ((hasDerivAt_id z₀).sub_const z₀).mul hexp_diff0.hasDerivAt
    simpa [h, hq0, Complex.log_one] using h1
  have hh_sderiv : HasStrictDerivAt h 1 z₀ := by
    have hcd : ContDiffAt ℂ 1 h z₀ :=
      ((hdiff_h.contDiffOn hopen_q).of_le le_top).contDiffAt (hopen_q.mem_nhds hz₀_q)
    have hsf := hcd.hasStrictFDerivAt le_rfl
    rw [← hh_deriv.deriv]
    exact hsf.hasStrictDerivAt
  have hh_sfderiv : HasStrictFDerivAt h (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) z₀ := by
    have h1 := hh_sderiv.hasStrictFDerivAt
    have h2 : (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 : ℂ) :=
      ContinuousLinearMap.ext fun v => by simp
    rwa [h2]
  -- Use `hh_sfderiv.localInverse` to produce `z₁ ≠ z₂` in `ball z₀ r₂ ∩ q ⁻¹' slitPlane` with `(h z₁)^k = (h z₂)^k`!
  let h_inv := hh_sfderiv.localInverse h (ContinuousLinearEquiv.refl ℂ ℂ) z₀
  have hh0 : h z₀ = 0 := by simp [h]
  have hinv_cont : ContinuousAt h_inv 0 := by
    simpa [hh0] using hh_sfderiv.localInverse_continuousAt
  have hinv0 : h_inv 0 = z₀ := by
    simpa [hh0] using hh_sfderiv.localInverse_apply_image
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), h (h_inv w) = w :=
    hh0 ▸ hh_sfderiv.eventually_right_inverse
  have hmem_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), h_inv w ∈ Metric.ball z₀ r₂ ∩ q ⁻¹' Complex.slitPlane :=
    hinv_cont.eventually (hopen_q.mem_nhds (hinv0 ▸ hz₀_q))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.1 (hright.and hmem_nhds)
  let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  let w₂ : ℂ := w₁ * ζ
  have hw₁_norm : ‖w₁‖ = δ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le]
  have hζ_norm : ‖ζ‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I / (k : ℂ) = ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [ζ]; rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hw₁_ball : dist w₁ 0 < δ := by rw [dist_zero_right, hw₁_norm]; exact half_lt_self hδ_pos
  have hw₂_ball : dist w₂ 0 < δ := by
    rw [dist_zero_right, norm_mul, hw₁_norm, hζ_norm, mul_one]; exact half_lt_self hδ_pos
  have hw₁_p := hδ_prop hw₁_ball
  have hw₂_p := hδ_prop hw₂_ball
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hmk : (m : ℂ) * (k : ℂ) = 1 := by
      have h2 : 2 * Real.pi * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) * (k : ℂ) := by
        have := (div_eq_iff hk_ne).1 hm
        exact this
      apply mul_left_cancel₀ hpi_ne
      linear_combination -h2
    have hmk_re := congrArg Complex.re hmk
    simp only [Complex.mul_re, Complex.intCast_re, Complex.natCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hmk_re
    have hmk_int : m * (k : ℤ) = 1 := by exact_mod_cast hmk_re
    have hk_dvd : (k : ℤ) ∣ 1 := ⟨m, by linarith only [hmk_int]⟩
    have hk_le1 : k ≤ 1 := by
      have := Int.le_of_dvd zero_lt_one hk_dvd
      omega
    omega
  have hw_ne : w₁ ≠ w₂ := by
    intro h1
    have hw₁_ne : w₁ ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hδ_pos).ne'
    exact hζ_ne1 (mul_left_cancel₀ hw₁_ne (by simpa [w₂] using h1.symm))
  have hpow_eq : ∀ z ∈ Metric.ball z₀ r₂ ∩ q ⁻¹' Complex.slitPlane,
      h z ^ k = c * (f z - f z₀) := by
    intro z hz
    have hq_ne : q z ≠ 0 := Complex.slitPlane_ne_zero hz.2
    have h1 : h z ^ k = (z - z₀) ^ k * q z := by
      simp only [h, mul_pow, ← Complex.exp_nat_mul]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [mul_div_cancel₀ _ hk_ne, Complex.exp_log hq_ne]
    rw [h1]
    by_cases hzz : z = z₀
    · subst hzz; simp [zero_pow (show k ≠ 0 by omega)]
    · simp only [q, g, if_neg hzz]
      field_simp [pow_ne_zero k (sub_ne_zero.2 hzz)]
  have hζ_pow : ζ ^ k = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [mul_div_cancel₀ _ hk_ne, Complex.exp_two_pi_mul_I]
  have hf_eq : f (h_inv w₁) = f (h_inv w₂) := by
    have h1 : c * (f (h_inv w₁) - f z₀) = c * (f (h_inv w₂) - f z₀) := by
      rw [← hpow_eq _ hw₁_p.2, ← hpow_eq _ hw₂_p.2, hw₁_p.1, hw₂_p.1, mul_pow, hζ_pow, mul_one]
    have hc_ne : c ≠ 0 := inv_ne_zero hk_spec.2
    exact sub_left_inj.1 (mul_left_cancel₀ hc_ne h1)
  have hinv_eq : h_inv w₁ = h_inv w₂ :=
    hinj (hr_sub (Metric.ball_subset_ball hr₂_le_r hw₁_p.2.1))
      (hr_sub (Metric.ball_subset_ball hr₂_le_r hw₂_p.2.1)) hf_eq
  exact hw_ne (by rw [← hw₁_p.1, ← hw₂_p.1, hinv_eq])

/-- Bubble-branch piece activity decay: for a **fixed** energy threshold `δ_E > 0` (independent of `ε`),
any holomorphic injective chart `τ` of a bubble branch on `annulus c r` with total activity `≤ δ_E`
has activity `≤ ε` on `annulus c ρ` whenever `ρ ≤ κ * r`! -/
theorem bubble_piece_energy_small (σ : AN.FloerHamiltonianSimplex M.symp n)
    (hLF : FloerLocalFacts σ) :
    ∃ δ_E : ℝ, 0 < δ_E ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
          ∀ {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
            (a : FloerTrajectory σ γm γp k) (c_br : a.tree.Branch),
            c_br ≠ a.tree.main (a.tree.pieceOf c_br) →
            ∀ {c r ρ : ℝ}, 0 ≤ c → 0 < r → 0 < ρ → ρ ≤ κ * r →
            ∀ {τ : ℂ → AN.RiemannSphere},
              ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ (annulus c r) →
              Set.InjOn τ (annulus c r) →
              floerActivityOn σ a.toData ((fun z => (c_br, τ z)) '' annulus c r) ≤ ENNReal.ofReal δ_E →
              floerActivityOn σ a.toData ((fun z => (c_br, τ z)) '' annulus c ρ) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ_E, hδE_pos, hsmall⟩ := small_annulus_rescaled_energy_le σ hLF
  refine ⟨δ_E, hδE_pos, fun {ε} hε => ?_⟩
  obtain ⟨r₀, T, hr₀_pos, hT_pos, hdec⟩ := hsmall hε
  let κ : ℝ := Real.exp (-T)
  have hκ_pos : 0 < κ := Real.exp_pos _
  have hκ_lt : κ < 1 := Real.exp_lt_one_iff.2 (by linarith only [hT_pos])
  refine ⟨κ, hκ_pos, hκ_lt, fun {γm γp k} a c_br hc_ne {c r ρ} hc hr hρ hρκ {τ} hτ_sm hτ_inj hE_r => ?_⟩
  set i := a.tree.pieceOf c_br
  set p₀ := a.line.line i (a.tree.cylinder i c_br (default : AN.RiemannSphere)).2
  set J₀ := tameJAt σ p₀
  set f := a.building.map i c_br
  set u : ℂ → X := f ∘ τ
  have hcr := bubble_cr_of_equation a c_br hc_ne
  have hρr : ρ ≤ r := hρκ.trans (by nlinarith only [hr, hκ_lt])
  have hsub_ann : annulus c ρ ⊆ annulus c r := annulus_mono hc hρ hρr
  -- On a subset of `{c_br} ×ˢ Set.univ`, `floerActivityOn` equals `bubbleBranchEnergyOn c_br`.
  have hact_eq_bub : ∀ A : Set ℂ,
      floerActivityOn σ a.toData ((fun z => (c_br, τ z)) '' A) =
        bubbleBranchEnergyOn σ a.toData c_br ((fun z => (c_br, τ z)) '' A) := by
    intro A
    set S := (fun z => (c_br, τ z)) '' A
    have hmain0 : ∀ j : Fin k, mainPieceFloerEnergyOn σ a.toData j S = 0 := fun j => by
      unfold mainPieceFloerEnergyOn
      simp only [FloerTrajectory.toData]
      have hemp : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} = ∅ := by
        ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro _ ⟨z, _, heq⟩
        have hbr : c_br = a.tree.main j := congrArg Prod.fst heq
        have hj : i = j := by rw [← a.tree.main_piece j, ← hbr]
        subst hj; exact hc_ne hbr
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    have hmorse0 : morseVariationOn σ a.toData S = 0 := by
      unfold morseVariationOn
      simp only [FloerTrajectory.toData]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hemp : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} = ∅ := by
        ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro _ ⟨z, _, heq⟩
        have hbr : c_br = a.tree.main j := congrArg Prod.fst heq
        have hj : i = j := by rw [← a.tree.main_piece j, ← hbr]
        subst hj; exact hc_ne hbr
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    have hbub_other : ∀ c' : a.tree.Branch, c' ≠ c_br → bubbleBranchEnergyOn σ a.toData c' S = 0 := by
      intro c' hc'
      unfold bubbleBranchEnergyOn surfaceEnergy
      refine le_antisymm (iSup_le fun t => iSup_le fun V => iSup_le fun hV => iSup_le fun _ => ?_) (zero_le _)
      refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
      have hVemp : V z = ∅ := by
        ext w; simp only [Set.mem_empty_iff_false, iff_false]
        intro hw
        have hmem : (chartAt ℂ z).symm w ∈ {x : AN.RiemannSphere | (c', x) ∈ S} :=
          (hV z hz).2.2 ⟨w, hw, rfl⟩
        rcases hmem with ⟨u₀, _, heq⟩
        exact hc' (congrArg Prod.fst heq).symm
      unfold localEnergy; rw [hVemp, Measure.restrict_empty, lintegral_zero_measure]
    unfold floerActivityOn floerEnergyOn
    rw [Finset.sum_eq_zero fun j _ => hmain0 j, zero_add, hmorse0, add_zero]
    exact Finset.sum_eq_single c_br (fun c' _ hne => hbub_other c' hne)
      (fun hnot => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c_br, hc_ne⟩) hnot)
  -- Compare `bubbleBranchEnergyOn` with `GW.localEnergy J₀ u` on `annulus c r` and `annulus c ρ`.
  have hloc_le_r : GW.localEnergy J₀ u (annulus c r) ≤ ENNReal.ofReal δ_E := by
    have h1 : GW.localEnergy J₀ u (annulus c r) ≤
        bubbleBranchEnergyOn σ a.toData c_br ((fun z => (c_br, τ z)) '' annulus c r) := by
      unfold bubbleBranchEnergyOn
      exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.localEnergy_le_surfaceEnergy
        (S := AN.riemannSphereSurface) J₀ f hcr
        (isOpen_annulus c r) hτ_sm hτ_inj (isOpen_annulus c r).measurableSet Set.Subset.rfl
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
    exact h1.trans ((hact_eq_bub (annulus c r)).symm ▸ hE_r)
  have hbub_le_loc_ρ : floerActivityOn σ a.toData ((fun z => (c_br, τ z)) '' annulus c ρ) ≤
      GW.localEnergy J₀ u (annulus c ρ) := by
    rw [hact_eq_bub (annulus c ρ)]
    unfold bubbleBranchEnergyOn
    have hsum := surfaceEnergy_le_sum J₀ AN.riemannSphereSurface hcr.1 (fun z v => hcr.2 z v)
      (ι := Unit) (fun _ => τ) (fun _ => annulus c ρ) (fun _ => isOpen_annulus c ρ)
      (fun _ => hτ_sm.mono hsub_ann) (fun _ => hτ_inj.mono hsub_ann)
      (A := {x : AN.RiemannSphere | (c_br, x) ∈ (fun z => (c_br, τ z)) '' annulus c ρ})
      (F := ∅) Set.finite_empty
      (by rintro x ⟨z, hz, heq⟩; exact Or.inl (Set.mem_iUnion.2 ⟨(), z, hz, congrArg Prod.snd heq⟩))
    simpa [u] using hsum
  -- Relate `GW.localEnergy J₀ u` to `rescaledFloerEnergy σ (fun _ => p₀) 0 0 u`!
  let ℓ₀ : ℝ → AN.FloerSimplex n := fun _ => p₀
  have hℓ₀ : IsRescaledMorsePath 0 ℓ₀ :=
    ⟨le_rfl, zero_le_one, (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => p₀.val)), fun s j => by
      simpa only [zero_mul] using hasDerivAt_const s (p₀.val j)⟩
  have hhol_u : GW.HolomorphicOn J₀ u (annulus c r) :=
    holomorphicOn_surface J₀ AN.riemannSphereSurface hcr.1 (fun z v => hcr.2 z v) (isOpen_annulus c r) hτ_sm
  have hu_rescaled : IsRescaledFloerOn σ ℓ₀ 0 0 u (annulus c r) := by
    refine ⟨hhol_u.1, fun w hw => ?_⟩
    have h1 := hhol_u.2 w hw
    simp only [ℓ₀, zero_div, zero_smul, add_zero]
    exact h1.symm
  have hdens_eq : ∀ z ∈ annulus c r, GW.energyDensity J₀ u z = rescaledFloerDensity σ ℓ₀ 0 0 u z := by
    intro z hz
    have hcr_z : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I =
        (σ.almostComplex p₀).endo (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)) := hhol_u.2 z hz
    unfold GW.energyDensity rescaledFloerDensity
    simp only [ℓ₀, J₀, tameJAt, zero_div, zero_smul, sub_zero]
    set v₁ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)
    set Jv := (σ.almostComplex p₀).endo (u z) v₁
    have h2 : M.symp.omega (u z) Jv ((σ.almostComplex p₀).endo (u z) Jv) = M.symp.omega (u z) v₁ Jv := by
      rw [(σ.almostComplex p₀).sq (u z) v₁, map_neg, M.symp.skew (u z) Jv v₁, neg_neg]
    rw [hcr_z, h2]
    ring
  have hloc_eq_res : ∀ A : Set ℂ, MeasurableSet A → A ⊆ annulus c r →
      GW.localEnergy J₀ u A = rescaledFloerEnergy σ ℓ₀ 0 0 u A := fun A hAm hAsub => by
    unfold GW.localEnergy rescaledFloerEnergy
    exact setLIntegral_congr_fun hAm (Eventually.of_forall fun z hz => by rw [hdens_eq z (hAsub hz)])
  refine hbub_le_loc_ρ.trans ?_
  rw [hloc_eq_res (annulus c ρ) (isOpen_annulus c ρ).measurableSet hsub_ann]
  rw [hloc_eq_res (annulus c r) (isOpen_annulus c r).measurableSet Set.Subset.rfl] at hloc_le_r
  -- Apply `hdec` on sub-annuli (`c > 0` directly; `c = 0` via monotone exhaustion `⋃ m, {ρ / (m + 2) < ‖z‖ < ρ}`)!
  have hkey : ∀ s : ℝ, 0 < s → c / r ≤ s →
      rescaledFloerEnergy σ ℓ₀ 0 0 u {z : ℂ | Real.exp T * s < ‖z‖ ∧ ‖z‖ < ρ} ≤ ENNReal.ofReal ε := by
    intro s hs hcs
    by_cases hne : Real.exp T * s < Real.exp (-T) * r
    · have hsub_s : {z : ℂ | s < ‖z‖ ∧ ‖z‖ < r} ⊆ annulus c r := fun z hz => ⟨lt_of_le_of_lt hcs hz.1, hz.2⟩
      have hsub_ρ : {z : ℂ | Real.exp T * s < ‖z‖ ∧ ‖z‖ < ρ} ⊆
          {z : ℂ | Real.exp T * s < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * r} :=
        fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hρκ⟩
      exact (MeasureTheory.lintegral_mono_set hsub_ρ).trans
        (hdec ℓ₀ 0 0 hℓ₀ u s r hs (by simp [hr₀_pos.le]) hne
          ⟨hu_rescaled.1.mono hsub_s, fun w hw => hu_rescaled.2 w (hsub_s hw)⟩
          ((MeasureTheory.lintegral_mono_set hsub_s).trans hloc_le_r))
    · push_neg at hne
      have hemp : {z : ℂ | Real.exp T * s < ‖z‖ ∧ ‖z‖ < ρ} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro h1; exact (hρκ.trans hne).trans h1.le
      unfold rescaledFloerEnergy
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le _
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hmono : Monotone fun m : ℕ => {z : ℂ | ρ / ((m : ℝ) + 2) < ‖z‖ ∧ ‖z‖ < ρ} := by
      intro a b hab z hz
      refine ⟨lt_of_le_of_lt ?_ hz.1, hz.2⟩
      exact div_le_div_of_nonneg_left hρ.le (by positivity) (add_le_add_right (Nat.cast_le.2 hab) _)
    have hU : annulus 0 ρ = ⋃ m : ℕ, {z : ℂ | ρ / ((m : ℝ) + 2) < ‖z‖ ∧ ‖z‖ < ρ} := by
      ext z; rw [mem_annulus, Set.mem_iUnion, zero_div]
      constructor
      · rintro ⟨hz0, hzρ⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (ρ / ‖z‖)
        refine ⟨m, ?_, hzρ⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hz0] at hm
        nlinarith only [hm, hz0]
      · rintro ⟨m, hm, hzρ⟩
        exact ⟨lt_trans (div_pos hρ (by positivity)) hm, hzρ⟩
    have hEν : ∀ A : Set ℂ, MeasurableSet A → rescaledFloerEnergy σ ℓ₀ 0 0 u A =
        (volume.withDensity fun z => ENNReal.ofReal (rescaledFloerDensity σ ℓ₀ 0 0 u z)) A :=
      fun A hAm => (withDensity_apply _ hAm).symm
    have hmeas_m : ∀ m : ℕ, MeasurableSet {z : ℂ | ρ / ((m : ℝ) + 2) < ‖z‖ ∧ ‖z‖ < ρ} := fun m =>
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
    rw [hEν _ (isOpen_annulus 0 ρ).measurableSet, hU, hmono.directed_le.measure_iUnion]
    refine iSup_le fun m => ?_
    rw [← hEν _ (hmeas_m m)]
    have hs_pos : 0 < (ρ / ((m : ℝ) + 2)) / Real.exp T := by positivity
    have h1 := hkey ((ρ / ((m : ℝ) + 2)) / Real.exp T) hs_pos (by rw [zero_div]; exact hs_pos.le)
    rwa [mul_div_cancel₀ _ (Real.exp_pos T).ne'] at h1
  · have hsub_c : annulus c ρ ⊆ {z : ℂ | Real.exp T * (c / r) < ‖z‖ ∧ ‖z‖ < ρ} := fun z hz => by
      refine ⟨lt_of_le_of_lt ?_ hz.1, hz.2⟩
      have h1 : Real.exp T * (c / r) = c / (Real.exp (-T) * r) := by
        rw [Real.exp_neg]; field_simp [hr.ne', (Real.exp_pos T).ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_left hc_pos.le hρ hρκ
    exact (MeasureTheory.lintegral_mono_set hsub_c).trans (hkey (c / r) (div_pos hc_pos hr) le_rfl)

omit [FiniteDimensional ℝ E] in
/-- Holomorphic exponential parametrization of main cylinder `i`:
`e_cyl w = (mainHomeo a.tree i).symm (OnePoint.some (exp w))` is holomorphic, pulls back
`a.equation` to `IsRescaledFloerOn σ (a.line.line i) 0 1 uC Set.univ`, and on any measurable
`S_C ⊆ ℂ` of imaginary-part diameter `< 2π` its `rescaledFloerEnergy` equals `mainPieceFloerEnergyOn`. -/
lemma isRescaledFloerOn_mainCylinder {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    let e_cyl : ℂ → AN.RiemannSphere :=
      fun w => (mainHomeo a.tree i).symm (OnePoint.some (Complex.exp w))
    let uC : ℂ → X := fun w => a.building.map i (a.tree.main i) (e_cyl w)
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ e_cyl ∧
    IsRescaledFloerOn σ (a.line.line i) 0 1 uC Set.univ ∧
    (∀ w : ℂ, e_cyl w ≠ a.tree.negEnd i ∧ e_cyl w ≠ a.tree.posEnd i ∧
      (a.tree.cylinder i (a.tree.main i) (e_cyl w)).coord = Complex.exp w ∧
      uC w = a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro e_cyl uC
  set Z : AN.RiemannSphere → ℂ := fun x => (a.tree.cylinder i (a.tree.main i) x).coord
  set U_dom : Set AN.RiemannSphere := {a.tree.negEnd i, a.tree.posEnd i}ᶜ
  have hU_open : IsOpen U_dom :=
    ((isClosed_singleton (x := a.tree.negEnd i)).union (isClosed_singleton (x := a.tree.posEnd i))).isOpen_compl
  have hdom_eq : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i) = U_dom := by
    unfold AN.cylinderDomain; exact if_pos rfl
  have hZ_md : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z U_dom := by
    have h := a.tree.cylinder_holomorphic i (a.tree.main i) (a.tree.main_piece i)
    rwa [hdom_eq] at h
  have hZ_inj : Set.InjOn Z U_dom := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ≠ a.tree.negEnd i ∧ x₁ ≠ a.tree.posEnd i := ⟨fun h => hx₁ (Or.inl h), fun h => hx₁ (Or.inr h)⟩
    have h2 : x₂ ≠ a.tree.negEnd i ∧ x₂ ≠ a.tree.posEnd i := ⟨fun h => hx₂ (Or.inl h), fun h => hx₂ (Or.inr h)⟩
    have hc : a.tree.cylinder i (a.tree.main i) x₁ = a.tree.cylinder i (a.tree.main i) x₂ :=
      AN.Cylinder.coord_injective heq
    have hinj := (a.tree.cylinder_main_bijective i).1
    exact congrArg Subtype.val (@hinj ⟨x₁, h1⟩ ⟨x₂, h2⟩ hc)
  have he_props : ∀ w : ℂ, e_cyl w ≠ a.tree.negEnd i ∧ e_cyl w ≠ a.tree.posEnd i ∧
      Z (e_cyl w) = Complex.exp w ∧
      uC w = a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re) := by
    intro w
    have hw_eq : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by apply Complex.ext <;> simp
    have he_eq : e_cyl w = ((a.tree.mainEquiv i).symm ((w.im : AN.AngleCircle), w.re)).1 := by
      have h := mainHomeo_symm_eq a.tree i (w.im, w.re)
      simpa only [hw_eq, e_cyl] using h
    have hmem := ((a.tree.mainEquiv i).symm ((w.im : AN.AngleCircle), w.re)).2
    refine ⟨he_eq ▸ hmem.1, he_eq ▸ hmem.2, ?_, ?_⟩
    · have h1 : a.tree.cylinder i (a.tree.main i) (e_cyl w) = ((w.im : AN.AngleCircle), w.re) := by
        rw [he_eq]; exact (a.tree.mainEquiv i).apply_symm_apply _
      rw [show Z (e_cyl w) = (a.tree.cylinder i (a.tree.main i) (e_cyl w)).coord from rfl, h1,
        AN.Cylinder.coord_mk, mul_comm (w.im : ℂ) Complex.I, hw_eq]
    · simp only [uC, AN.FloerCylinderTree.mainCylinderMap, he_eq]
  have he_cont : Continuous e_cyl :=
    (mainHomeo a.tree i).symm.continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_exp)
  have he_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ e_cyl := by
    intro w₀
    set x₀ := e_cyl w₀
    set ch := chartAt ℂ x₀
    have hx₀_U : x₀ ∈ U_dom := by
      rintro (h | h); exact (he_props w₀).1 h; exact (he_props w₀).2.1 h
    have hx₀_s : x₀ ∈ ch.source := mem_chart_source ℂ x₀
    set z₀ : ℂ := ch x₀
    have hz₀_t : z₀ ∈ ch.target := ch.map_source hx₀_s
    set V : Set ℂ := ch.target ∩ ch.symm ⁻¹' U_dom
    have hV_open : IsOpen V := ch.continuousOn_symm.isOpen_inter_preimage ch.open_target hU_open
    have hz₀_V : z₀ ∈ V := ⟨hz₀_t, by rw [Set.mem_preimage, ch.left_inv hx₀_s]; exact hx₀_U⟩
    set Z_ch : ℂ → ℂ := Z ∘ ch.symm
    have hZch_diff : DifferentiableOn ℂ Z_ch V := by
      intro z hz
      have hch_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ch.symm z :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x₀) z hz.1).mdifferentiableWithinAt le_top |>.mdifferentiableAt
          (ch.open_target.mem_nhds hz.1)
      have hZ_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (ch.symm z) :=
        (hZ_md (ch.symm z) hz.2).mdifferentiableAt (hU_open.mem_nhds hz.2)
      exact (mdifferentiableAt_iff_differentiableAt.1 (hZ_at.comp z hch_md)).differentiableWithinAt
    have hZch_inj : Set.InjOn Z_ch V := fun z₁ hz₁ z₂ hz₂ heq =>
      ch.symm.injOn hz₁.1 hz₂.1 (hZ_inj hz₁.2 hz₂.2 heq)
    have hdz_ne : deriv Z_ch z₀ ≠ 0 := deriv_ne_zero_of_injOn hV_open hZch_diff hZch_inj hz₀_V
    have hZch_cd : ContDiffAt ℂ ⊤ Z_ch z₀ :=
      (hZch_diff.contDiffOn hV_open).contDiffAt (hV_open.mem_nhds hz₀_V)
    let f' : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv Z_ch z₀) hdz_ne)
    have hsd : HasStrictFDerivAt Z_ch (f' : ℂ →L[ℂ] ℂ) z₀ := by
      have h1 : HasStrictDerivAt Z_ch (deriv Z_ch z₀) z₀ := (hZch_cd.of_le le_top).hasStrictDerivAt le_rfl
      have hfeq : (f' : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Z_ch z₀) :=
        ContinuousLinearMap.ext fun v => by simp [f', ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
      rw [hfeq]; exact h1.hasStrictFDerivAt
    have hinv_cd : ContDiffAt ℂ ⊤ (hsd.localInverse Z_ch f' z₀) (Z_ch z₀) :=
      hZch_cd.to_localInverse hsd.hasFDerivAt (by simp)
    have hZch_z0 : Z_ch z₀ = Complex.exp w₀ := by
      simp only [Z_ch, Function.comp_apply, z₀, ch.left_inv hx₀_s]; exact (he_props w₀).2.2.1
    rw [hZch_z0] at hinv_cd
    have hleft := hsd.eventually_left_inverse
    have hch_ev : ∀ᶠ w in 𝓝 w₀, ch (e_cyl w) = hsd.localInverse Z_ch f' z₀ (Complex.exp w) := by
      have h1 : ∀ᶠ w in 𝓝 w₀, e_cyl w ∈ ch.source := he_cont.continuousAt.eventually (ch.open_source.mem_nhds hx₀_s)
      have h2 : ∀ᶠ w in 𝓝 w₀, ch (e_cyl w) ∈ {z | hsd.localInverse Z_ch f' z₀ (Z_ch z) = z} :=
        ((ch.continuousAt hx₀_s).comp he_cont.continuousAt).eventually hleft
      filter_upwards [h1, h2] with w hw1 hw2
      have hZ_eq : Z_ch (ch (e_cyl w)) = Complex.exp w := by
        simp only [Z_ch, Function.comp_apply, ch.left_inv hw1]; exact (he_props w).2.2.1
      rw [← hZ_eq, hw2]
    have hcomp_cd : ContDiffAt ℂ ∞ (ch ∘ e_cyl) w₀ :=
      ((hinv_cd.comp w₀ (Complex.contDiff_exp.contDiffAt)).of_le le_top).congr_of_eventuallyEq hch_ev
    rw [contMDiffAt_iff]
    refine ⟨he_cont.continuousAt, ?_⟩
    simp only [extChartAt, PartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, chartAt_self_eq, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply,
      Set.range_id, contDiffWithinAt_univ]
    exact hcomp_cd
  -- Pull back `a.equation` via `e_cyl`!
  have he_sm_R : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e_cyl := by
    rw [contMDiff_iff]
    have hC := contMDiff_iff.1 he_smooth
    refine ⟨hC.1, fun x y => (hC.2 x y).restrict_scalars ℝ⟩
  have huC_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC Set.univ := by
    have hmap_sm := a.building.map_smooth i (a.tree.main i) (a.tree.main_piece i)
    rw [hdom_eq] at hmap_sm
    exact hmap_sm.comp he_sm_R.contMDiffOn fun w _ => by
      rintro (h | h); exact (he_props w).1 h; exact (he_props w).2.1 h
  refine ⟨he_smooth, ⟨huC_sm, fun w _ => ?_⟩, he_props⟩
  -- Compute `mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (e_cyl w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w v) = exp w * v`!
  have he_C_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e_cyl w := (he_smooth w).mdifferentiableAt (by simp)
  have he_R_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w := (he_sm_R w).mdifferentiableAt (by simp)
  have hZ_R_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (e_cyl w) := by
    have hmem : e_cyl w ∈ U_dom := by rintro (h | h); exact (he_props w).1 h; exact (he_props w).2.1 h
    have hC := (hZ_md (e_cyl w) hmem).mdifferentiableAt (hU_open.mem_nhds hmem)
    rw [mdifferentiableAt_iff] at hC ⊢
    exact ⟨hC.1, hC.2.restrictScalars ℝ⟩
  have hZe_eq : Z ∘ e_cyl = Complex.exp := funext fun z => (he_props z).2.2.1
  have hZ_comp : ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (e_cyl w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w v) : ℂ) = Complex.exp w * v := by
    intro v
    have hc := DFunLike.congr_fun (mfderiv_comp w hZ_R_md he_R_md) v
    rw [hZe_eq, mfderiv_eq_fderiv] at hc
    change fderiv ℝ Complex.exp w v =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (e_cyl w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w v) : ℂ) at hc
    rw [← hc, ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_comm]
  set v₀ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w (1 : ℂ)
  set vI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w Complex.I
  -- `e_cyl` is `ℂ`-holomorphic, so `vI = I * v₀`!
  have he_I : vI = Complex.I * v₀ := by
    have hdiffC : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w e_cyl) w := by
      have h := he_C_md
      rw [mdifferentiableAt_iff] at h
      have h2 := h.2
      simp only [extChartAt_self_apply, modelWithCornersSelf_coe, Set.range_id] at h2
      exact h2.differentiableAt Filter.univ_mem
    have hmfR : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_cyl w v : ℂ) =
        fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w e_cyl) w v := fun v => by
      rw [mfderiv, if_pos he_R_md]
      simp only [extChartAt_self_apply, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      rfl
    have h1 : vI = fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w e_cyl) w Complex.I := hmfR Complex.I
    have h2 : v₀ = fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w e_cyl) w (1 : ℂ) := hmfR (1 : ℂ)
    rw [h1, h2, hdiffC.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    have hlin := (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w e_cyl) w).map_smul Complex.I (1 : ℂ)
    simpa only [smul_eq_mul, mul_one] using hlin
  -- Evaluate `a.equation` at `e_cyl w` and `v₀`!
  have he_U : e_cyl w ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i) := by
    rw [hdom_eq]; rintro (h | h); exact (he_props w).1 h; exact (he_props w).2.1 h
  have heq := congrArg Prod.fst (a.equation i (a.tree.main i) (a.tree.main_piece i) (e_cyl w) he_U v₀)
  -- Simplify `cylinderDifferential` at `v₀`: `dZ / Z = exp w * 1 / exp w = 1`, so `(im, re) = (0, 1)`!
  have hcd : cylinderDifferential a.tree i (a.tree.main i) (e_cyl w) v₀ = (0, 1) := by
    unfold cylinderDifferential
    set dz : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (e_cyl w) v₀
    have hZ_v0 : dz = Complex.exp w := by
      simpa [dz, v₀] using hZ_comp (1 : ℂ)
    change ((dz / Z (e_cyl w)).im, (dz / Z (e_cyl w)).re) = (0, 1)
    rw [hZ_v0, (he_props w).2.2.1, div_self (Complex.exp_ne_zero w)]
    simp
  have hmap_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i (a.tree.main i)) (e_cyl w) :=
    ((a.building.map_smooth i (a.tree.main i) (a.tree.main_piece i)).contMDiffAt
      (hdom_eq ▸ hU_open.mem_nhds (by rwa [← hdom_eq]))).mdifferentiableAt (by simp)
  have hdu1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i (a.tree.main i)) (e_cyl w) v₀ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ) := by
    have hc := DFunLike.congr_fun (mfderiv_comp w hmap_md he_R_md) (1 : ℂ)
    exact hc.symm
  have hduI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i (a.tree.main i)) (e_cyl w) (Complex.I * v₀) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I := by
    have hc := DFunLike.congr_fun (mfderiv_comp w hmap_md he_R_md) Complex.I
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i (a.tree.main i)) (e_cyl w) vI at hc
    rw [hc, he_I]
  have hcyl_val : a.tree.cylinder i (a.tree.main i) (e_cyl w) = ((w.im : AN.AngleCircle), w.re) := by
    apply AN.Cylinder.coord_injective
    rw [AN.Cylinder.coord_mk]
    have h1 := (he_props w).2.2.1
    simpa only [Z, show (w.re : ℂ) + (w.im : ℂ) * Complex.I = w by apply Complex.ext <;> simp] using h1
  have htime_eq : AN.unitCircleToAngle.symm (w.im : AN.AngleCircle) =
      (((0 + 1 * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    apply AN.unitCircleToAngle.injective
    rw [AN.unitCircleToAngle.apply_symm_apply]
    unfold AN.unitCircleToAngle
    simp only [AddCircle.equivAddCircle, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      QuotientAddGroup.map_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add, one_mul]
    congr 1; field_simp [Real.pi_ne_zero]
  simp only [floerJ, cylinderJ, cylinderA, hcd, hdu1, hduI, hcyl_val, htime_eq,
    one_smul, zero_smul, sub_zero] at heq
  exact heq

omit [FiniteDimensional ℝ E] in
/-- On any subset `S` contained in `{a.tree.main i} ×ˢ Set.univ`, `floerActivityOn σ a.toData S`
reduces to main-piece `i` Floer energy plus main-piece `i` Morse variation. -/
private lemma floerActivityOn_main_subset {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) {S : Set a.tree.Preimage}
    (hS : ∀ p ∈ S, p.1 = a.tree.main i) :
    floerActivityOn σ a.toData S =
      (∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
          (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) +
      (∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) := by
  have hmain_other : ∀ j : Fin k, j ≠ i →
      {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} = ∅ := by
    intro j hj; ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hm; exact hj (a.tree.main_injective (hS _ hm))
  have hbub0 : ∀ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a.toData c S = 0 := by
    intro c hc
    have hc_ne : c ≠ a.tree.main (a.tree.pieceOf c) := (Finset.mem_filter.1 hc).2
    have hnot : ∀ x : AN.RiemannSphere, (c, x) ∉ S := fun x hx => by
      have h1 : c = a.tree.main i := hS _ hx
      have hi : a.tree.pieceOf c = i := by rw [h1, a.tree.main_piece]
      exact hc_ne (hi ▸ h1)
    unfold bubbleBranchEnergyOn surfaceEnergy
    refine le_antisymm (iSup_le fun t => iSup_le fun V => iSup_le fun hV => iSup_le fun _ => ?_) (zero_le _)
    refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
    have hVemp : V z = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      intro hw; exact hnot _ ((hV z hz).2.2 ⟨w, hw, rfl⟩)
    unfold localEnergy; rw [hVemp, Measure.restrict_empty, lintegral_zero_measure]
  unfold floerActivityOn floerEnergyOn mainPieceFloerEnergyOn morseVariationOn
  rw [show ∑ c ∈ Finset.univ.filter (fun c => c ≠ a.toData.tree.main (a.toData.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a.toData c S = 0 from Finset.sum_eq_zero fun c hc => hbub0 c hc, add_zero]
  have hsum1 : ∑ j : Fin k, ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line j)
        (fun r => a.tree.mainCylinderMap a.building.map j ((r.1 : AN.AngleCircle), r.2)) q.1 q.2) =
      ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
        (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2) :=
    Finset.sum_eq_single i (fun j _ hj => by rw [hmain_other j hj, Measure.restrict_empty, lintegral_zero_measure])
      (fun h => absurd (Finset.mem_univ i) h)
  have hsum2 : ∑ j : Fin k, ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line j) q.2) =
      ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2) :=
    Finset.sum_eq_single i (fun j _ hj => by rw [hmain_other j hj, Measure.restrict_empty, lintegral_zero_measure])
      (fun h => absurd (Finset.mem_univ i) h)
  simp only [FloerTrajectory.toData]
  rw [hsum1, hsum2]

omit [FiniteDimensional ℝ E] in
/-- Continuity from below of `floerActivityOn` along a monotone sequence of subsets of a main branch
(requiring no measurability of the sets, using `Directed.measure_iUnion` on `volume.withDensity`). -/
private lemma floerActivityOn_main_iUnion_le {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    {S : ℕ → Set a.tree.Preimage} (hmono : Monotone S)
    (hS : ∀ m, ∀ p ∈ S m, p.1 = a.tree.main i)
    {B : ℝ≥0∞} (hB : ∀ m : ℕ, floerActivityOn σ a.toData (S m) ≤ B) :
    floerActivityOn σ a.toData (⋃ m : ℕ, S m) ≤ B := by
  have hU_sub : ∀ p ∈ ⋃ m : ℕ, S m, p.1 = a.tree.main i := fun p hp => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hp; exact hS m p hm
  rw [floerActivityOn_main_subset a i hU_sub]
  let Q : Set a.tree.Preimage → Set (ℝ × ℝ) := fun T =>
    {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ T}
  have hQU : Q (⋃ m : ℕ, S m) = ⋃ m : ℕ, Q (S m) := by ext q; simp [Q]
  have hQ_mono : Monotone (fun m => Q (S m)) := fun a₁ b₁ hab q hq => ⟨hq.1, hmono hab hq.2⟩
  let f₁ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
    (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)
  let f₂ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)
  change (∫⁻ q in Q (⋃ m, S m), f₁ q) + (∫⁻ q in Q (⋃ m, S m), f₂ q) ≤ B
  rw [hQU, ← withDensity_apply' f₁, ← withDensity_apply' f₂,
    hQ_mono.directed_le.measure_iUnion, hQ_mono.directed_le.measure_iUnion]
  rw [ENNReal.iSup_add]
  refine iSup_le fun m₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun m₂ => ?_
  let m := max m₁ m₂
  have h1 : (volume.withDensity f₁) (Q (S m₁)) ≤ (volume.withDensity f₁) (Q (S m)) :=
    measure_mono (hQ_mono (le_max_left m₁ m₂))
  have h2 : (volume.withDensity f₂) (Q (S m₂)) ≤ (volume.withDensity f₂) (Q (S m)) :=
    measure_mono (hQ_mono (le_max_right m₁ m₂))
  refine (add_le_add h1 h2).trans ?_
  rw [withDensity_apply', withDensity_apply']
  exact (floerActivityOn_main_subset a i (hS m)).symm.le.trans (hB m)

omit [FiniteDimensional ℝ E] in
/-- Helper: on a vertical strip `Ioo a b`, `AN.floerEnergyDensity` equals `rescaledFloerDensity 0 1 uC`
and is `2πi`-periodic in the imaginary direction. -/
private lemma mainCylinder_density_eq_and_per {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    let e_cyl : ℂ → AN.RiemannSphere :=
      fun w => (mainHomeo a.tree i).symm (OnePoint.some (Complex.exp w))
    let uC : ℂ → X := fun w => a.building.map i (a.tree.main i) (e_cyl w)
    let uR : ℝ × ℝ → X := fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)
    (∀ t s : ℝ, AN.floerEnergyDensity σ (a.line.line i) uR t s =
      rescaledFloerDensity σ (a.line.line i) 0 1 uC ((s : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∀ (w : ℂ) (m : ℤ),
      rescaledFloerDensity σ (a.line.line i) 0 1 uC (w + ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I) =
      rescaledFloerDensity σ (a.line.line i) 0 1 uC w) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro e_cyl uC uR
  obtain ⟨_, huC, hprops⟩ := isRescaledFloerOn_mainCylinder a i
  have huC_eq : ∀ w : ℂ, uC w = uR (w.im, w.re) := fun w => (hprops w).2.2.2
  constructor
  · intro t s
    set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw₀_re : w₀.re = s := by simp [w₀]
    have hw₀_im : w₀.im = t := by simp [w₀]
    have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
      (huC.1.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    have hιs_d : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
    have hιt_d : HasDerivAt (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) Complex.I t := by
      have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact h1.const_add (s : ℂ)
    have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uR (t, s')) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ) := by
      have hfun : (fun s' => uR (t, s')) = uC ∘ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) := by
        funext s'; rw [Function.comp_apply, huC_eq]; simp
      rw [hfun]
      have hιs_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s :=
        hιs_d.differentiableAt.mdifferentiableAt
      have hc := DFunLike.congr_fun (mfderiv_comp s huC_md hιs_md) (1 : ℝ)
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ) := by
        rw [mfderiv_eq_fderiv]
        exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hιs_d.hasFDerivAt.fderiv).trans
          (by change (1 : ℝ) • (1 : ℂ) = 1; exact one_smul ℝ (1 : ℂ))
      exact hc.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀) h1)
    have hdt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uR (t', s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I := by
      have hfun : (fun t' => uR (t', s)) = uC ∘ (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) := by
        funext t'; rw [Function.comp_apply, huC_eq]; simp
      rw [hfun]
      have hιt_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t :=
        hιt_d.differentiableAt.mdifferentiableAt
      have hc := DFunLike.congr_fun (mfderiv_comp t huC_md hιt_md) (1 : ℝ)
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = Complex.I := by
        rw [mfderiv_eq_fderiv]
        exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hιt_d.hasFDerivAt.fderiv).trans
          (by change (1 : ℝ) • Complex.I = Complex.I; exact one_smul ℝ Complex.I)
      exact hc.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀) h1)
    unfold AN.floerEnergyDensity rescaledFloerDensity
    have hu_eq : uR (t, s) = uC w₀ := by rw [huC_eq, hw₀_re, hw₀_im]
    simp only [hw₀_re, hw₀_im, zero_add, one_mul, hds, hdt]
    have hcon : ∀ (x₁ x₂ : X), x₁ = x₂ →
        ∀ (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x₁) (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x₂),
          HEq v₁ w₁ → HEq v₂ w₂ →
          (((M.symp.omega x₁) v₁ ((σ.almostComplex (a.line.line i s)).endo x₁ v₁) +
            (M.symp.omega x₁)
              (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (a.line.line i s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁)
              ((σ.almostComplex (a.line.line i s)).endo x₁
                (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (a.line.line i s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁))) / 2) =
          (((M.symp.omega x₂) w₁ ((σ.almostComplex (a.line.line i s)).endo x₂ w₁) +
            (M.symp.omega x₂)
              (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (a.line.line i s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂)
              ((σ.almostComplex (a.line.line i s)).endo x₂
                (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (a.line.line i s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂))) / 2) := by
      rintro x₁ _ rfl v₁ v₂ w₁ w₂ h1 h2; cases eq_of_heq h1; cases eq_of_heq h2; rfl
    exact hcon _ _ hu_eq (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I) HEq.rfl HEq.rfl
  · intro w m
    set shift : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
    have hre : (w + shift).re = w.re := by simp [shift]
    have him : (w + shift).im = w.im + (m : ℝ) * (2 * Real.pi) := by simp [shift]
    have hu_shift : ∀ z : ℂ, uC (z + shift) = uC z := fun z => by
      rw [huC_eq, huC_eq]; simp only [uR]
      have hz_re : (z + shift).re = z.re := by simp [shift]
      have hz_im : (z + shift).im = z.im + (m : ℝ) * (2 * Real.pi) := by simp [shift]
      rw [hz_re, hz_im]
      congr 1; refine Prod.ext ?_ rfl
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by simp [zsmul_eq_mul]⟩
    have hmd_shift : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w := by
      have hfun : (uC ∘ fun z : ℂ => z + shift) = uC := funext fun z => hu_shift z
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift) :=
        (huC.1.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp w (g := uC) (f := fun z : ℂ => z + shift) hmd
        ((differentiableAt_id.add_const shift).mdifferentiableAt)
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + shift) w = ContinuousLinearMap.id ℝ ℂ := by
        rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id (𝕜 := ℝ) w).add_const shift).fderiv
      ext v
      have hv := DFunLike.congr_fun h1 v
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ fun z : ℂ => z + shift) w v =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + shift) w v) at hv
      rw [hfun, h2] at hv; exact hv.symm
    have htau : (((w.im + (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AN.FloerTime) =
        (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, neg_mul]; field_simp [Real.pi_ne_zero]
    unfold rescaledFloerDensity
    simp only [hre, him, hmd_shift, zero_add, one_mul, htau]
    have hcon : ∀ (x₁ x₂ : X), x₁ = x₂ →
        ∀ (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x₁) (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x₂),
          HEq v₁ w₁ → HEq v₂ w₂ →
          (((M.symp.omega x₁) v₁ ((σ.almostComplex (a.line.line i w.re)).endo x₁ v₁) +
            (M.symp.omega x₁)
              (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (a.line.line i w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁)
              ((σ.almostComplex (a.line.line i w.re)).endo x₁
                (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (a.line.line i w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁))) / 2) =
          (((M.symp.omega x₂) w₁ ((σ.almostComplex (a.line.line i w.re)).endo x₂ w₁) +
            (M.symp.omega x₂)
              (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (a.line.line i w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂)
              ((σ.almostComplex (a.line.line i w.re)).endo x₂
                (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (a.line.line i w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂))) / 2) := by
      rintro x₁ _ rfl v₁ v₂ w₁ w₂ h1 h2; cases eq_of_heq h1; cases eq_of_heq h2; rfl
    exact hcon _ _ (hu_shift w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I) HEq.rfl HEq.rfl

omit [FiniteDimensional ℝ E] in
/-- For any `S_C ⊆ ℂ` contained in a horizontal strip `t_min < w.im < t_min + 2π`, the main-piece
Floer energy and Morse variation of `(fun w => (a.tree.main i, e_cyl w)) '' S_C` equal the
corresponding integrals directly over `S_C ⊆ ℂ`! -/
private lemma main_strip_subset_activity_eq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    {S_C : Set ℂ} {t_min : ℝ} (hS_im : ∀ w ∈ S_C, t_min < w.im ∧ w.im < t_min + 2 * Real.pi) :
    let e_cyl : ℂ → AN.RiemannSphere :=
      fun w => (mainHomeo a.tree i).symm (OnePoint.some (Complex.exp w))
    let uC : ℂ → X := fun w => a.building.map i (a.tree.main i) (e_cyl w)
    floerActivityOn σ a.toData ((fun w => (a.tree.main i, e_cyl w)) '' S_C) =
      rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_C +
      ∫⁻ w in S_C, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re) := by
  intro e_cyl uC
  obtain ⟨_, _, hprops⟩ := isRescaledFloerOn_mainCylinder a i
  obtain ⟨hdens_eq, hdens_per⟩ := mainCylinder_density_eq_and_per a i
  rw [floerActivityOn_main_subset a i (by rintro _ ⟨w, _, rfl⟩; rfl)]
  -- Split `S_C` at the unique integer multiple `m₀ * 2π ∈ [t_min, t_min + 2π)`!
  let m₀ : ℤ := Int.ceil (t_min / (2 * Real.pi))
  have hm₀_ge : t_min ≤ (m₀ : ℝ) * (2 * Real.pi) := by
    have := Int.le_ceil (t_min / (2 * Real.pi))
    rwa [div_le_iff₀ (by positivity)] at this
  have hm₀_lt : (m₀ : ℝ) * (2 * Real.pi) < t_min + 2 * Real.pi := by
    have h1 := Int.ceil_lt_add_one (t_min / (2 * Real.pi))
    have h2 : (m₀ : ℝ) - 1 < t_min / (2 * Real.pi) := by linarith only [h1]
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith only [h2]
  -- Define the two disjoint strips `A₁ := {w | w.im < m₀ * 2π}` (shifted by `-(m₀ - 1) * 2π`)
  -- and `A₂ := {w | m₀ * 2π ≤ w.im}` (shifted by `-m₀ * 2π`)!
  let A₁ : Set ℂ := {w : ℂ | w.im < (m₀ : ℝ) * (2 * Real.pi)}
  let A₂ : Set ℂ := {w : ℂ | (m₀ : ℝ) * (2 * Real.pi) ≤ w.im}
  have hA₁_meas : MeasurableSet A₁ := (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hA₂_meas : MeasurableSet A₂ := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  -- Define measure-preserving maps `φ₁, φ₂ : ℝ × ℝ → ℂ` mapping `Q ∩ ...` to `S_C ∩ A₁`, `S_C ∩ A₂`:
  let φ₁ : ℝ × ℝ → ℂ := fun q => (q.2 : ℂ) + ((q.1 + ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  let φ₂ : ℝ × ℝ → ℂ := fun q => (q.2 : ℂ) + ((q.1 + (m₀ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  have hmp_φ : ∀ m : ℤ,
      MeasurePreserving (fun q : ℝ × ℝ => (q.2 : ℂ) + ((q.1 + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        (volume.prod volume) volume ∧
      MeasurableEmbedding (fun q : ℝ × ℝ => (q.2 : ℂ) + ((q.1 + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    intro m
    let shift : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
    have heq1 : (fun q : ℝ × ℝ => (q.2 : ℂ) + ((q.1 + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (fun w => w + shift) ∘ Complex.measurableEquivRealProd.symm ∘ Prod.swap := by
      funext q; apply Complex.ext <;> simp [shift]
    have heq2 : (fun q : ℝ × ℝ => (q.2 : ℂ) + ((q.1 + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ⇑(Homeomorph.addRight shift) ∘ ⇑Complex.equivRealProdCLM.symm.toHomeomorph ∘ ⇑(Homeomorph.prodComm ℝ ℝ) := by
      funext q; apply Complex.ext <;> simp [shift]
    refine ⟨?_, ?_⟩
    · rw [heq1]
      exact (MeasureTheory.measurePreserving_add_right volume shift).comp
        ((Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
          MeasureTheory.Measure.measurePreserving_swap)
    · rw [heq2]
      exact (Homeomorph.addRight shift).measurableEmbedding.comp
        (Complex.equivRealProdCLM.symm.toHomeomorph.measurableEmbedding.comp
          (Homeomorph.prodComm ℝ ℝ).measurableEmbedding)
  -- Identify `Q := {q | q.1 ∈ Ico 0 (2π) ∧ mainParam q ∈ image S_C}` as disjoint union `Q₁ ∪ Q₂`!
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
    (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
      (fun w => (a.tree.main i, e_cyl w)) '' S_C}
  let B₁ : Set (ℝ × ℝ) := {q : ℝ × ℝ | t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < q.1}
  let B₂ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)}
  have hB₁_meas : MeasurableSet B₁ := (isOpen_lt continuous_const continuous_fst).measurableSet
  have hB₂_meas : MeasurableSet B₂ := (isClosed_le continuous_fst continuous_const).measurableSet
  have himg1 : φ₁ '' (Q ∩ B₁) = S_C ∩ A₁ := by
    ext w; constructor
    · rintro ⟨q, ⟨⟨⟨hq1, hq2⟩, w', hw', heq⟩, hqB⟩, rfl⟩
      have heq_cyl : ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 = e_cyl w' :=
        (congrArg Prod.snd heq).symm
      have hcyl : a.tree.cylinder i (a.tree.main i) (e_cyl w') = ((q.1 : AN.AngleCircle), q.2) := by
        rw [← heq_cyl]; exact (a.tree.mainEquiv i).apply_symm_apply _
      have hexp : Complex.exp w' = Complex.exp ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) := by
        rw [← (hprops w').2.2.1, hcyl, AN.Cylinder.coord_mk]
      obtain ⟨k, hk_c⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      have hre : w'.re = q.2 := by
        have h := congrArg Complex.re hk_c
        simpa using h
      have hk : w'.im = q.1 + (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk_c
        simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at h
        linear_combination h
      have hw'_im := hS_im w' hw'
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_eq : k = m₀ - 1 := by
        have hlt1 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by
          have : t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < q.1 := hqB
          have h3 : t_min < (m₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi := by linarith only [hm₀_ge, hpi]
          have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by
            push_cast; ring
          linarith only [hw'_im.1, hq2, hk, hm₀_lt, h4]
        have hlt2 : (k : ℝ) * (2 * Real.pi) < ((m₀ : ℝ) * (2 * Real.pi)) := by
          have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by
            push_cast; ring
          have : t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < q.1 := hqB
          linarith only [hw'_im.2, hk, this, h4]
        have hk1 : (m₀ - 2 : ℤ) < k := by
          have : ((m₀ - 2 : ℤ) : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
            have : ((m₀ - 2 : ℤ) : ℝ) * (2 * Real.pi) = ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi := by
              push_cast; ring
            linarith only [hlt1, this]
          exact_mod_cast (mul_lt_mul_right hpi).1 this
        have hk2 : k < m₀ := by exact_mod_cast (mul_lt_mul_right hpi).1 hlt2
        omega
      have hw'_eq : φ₁ q = w' := by apply Complex.ext <;> simp [φ₁, hre, hk, hk_eq]
      rw [hw'_eq]
      refine ⟨hw', ?_⟩
      change w'.im < (m₀ : ℝ) * (2 * Real.pi)
      have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by push_cast; ring
      rw [hk, hk_eq, h4]; linarith only [hq2]
    · rintro ⟨hwS, hwA⟩
      have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by push_cast; ring
      let q : ℝ × ℝ := (w.im - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi), w.re)
      have hq1 : 0 ≤ q.1 := by
        dsimp only [q]; rw [h4]; linarith only [(hS_im w hwS).1, hm₀_lt]
      have hq2 : q.1 < 2 * Real.pi := by
        dsimp only [q]; rw [h4]; have : w.im < (m₀ : ℝ) * (2 * Real.pi) := hwA; linarith only [this]
      have hqB : t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < q.1 := by
        dsimp only [q]; linarith only [(hS_im w hwS).1]
      have hφq : φ₁ q = w := by apply Complex.ext <;> simp [φ₁, q]
      have hmain_eq : ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 = e_cyl w := by
        rw [← mainHomeo_symm_eq]
        congr 2; apply Complex.exp_eq_exp_iff_exists_int.2
        refine ⟨-(m₀ - 1), ?_⟩
        apply Complex.ext <;> simp [q]; ring
      exact ⟨q, ⟨⟨⟨hq1, hq2⟩, w, hwS, by simp [hmain_eq]⟩, hqB⟩, hφq⟩
  have himg2 : φ₂ '' (Q ∩ B₂) = S_C ∩ A₂ := by
    ext w; constructor
    · rintro ⟨q, ⟨⟨⟨hq1, hq2⟩, w', hw', heq⟩, hqB⟩, rfl⟩
      have heq_cyl : ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 = e_cyl w' :=
        (congrArg Prod.snd heq).symm
      have hcyl : a.tree.cylinder i (a.tree.main i) (e_cyl w') = ((q.1 : AN.AngleCircle), q.2) := by
        rw [← heq_cyl]; exact (a.tree.mainEquiv i).apply_symm_apply _
      have hexp : Complex.exp w' = Complex.exp ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) := by
        rw [← (hprops w').2.2.1, hcyl, AN.Cylinder.coord_mk]
      obtain ⟨k, hk_c⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      have hre : w'.re = q.2 := by
        have h := congrArg Complex.re hk_c
        simpa using h
      have hk : w'.im = q.1 + (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk_c
        simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at h
        linear_combination h
      have hw'_im := hS_im w' hw'
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_eq : k = m₀ := by
        have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by push_cast; ring
        have hqB' : q.1 ≤ t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := hqB
        have hlt1 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          linarith only [hw'_im.1, hk, hqB']
        have hlt2 : (k : ℝ) * (2 * Real.pi) < ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          have h5 : ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
          linarith only [hw'_im.2, hk, hq1, hm₀_ge, h5]
        have hk1 : m₀ - 1 < k := by exact_mod_cast (mul_lt_mul_right hpi).1 hlt1
        have hk2 : k < m₀ + 1 := by exact_mod_cast (mul_lt_mul_right hpi).1 hlt2
        omega
      have hw'_eq : φ₂ q = w' := by apply Complex.ext <;> simp [φ₂, hre, hk, hk_eq]
      rw [hw'_eq]
      refine ⟨hw', ?_⟩
      change (m₀ : ℝ) * (2 * Real.pi) ≤ w'.im
      rw [hk, hk_eq]; linarith only [hq1]
    · rintro ⟨hwS, hwA⟩
      have h4 : ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) = (m₀ : ℝ) * (2 * Real.pi) - 2 * Real.pi := by push_cast; ring
      let q : ℝ × ℝ := (w.im - (m₀ : ℝ) * (2 * Real.pi), w.re)
      have hq1 : 0 ≤ q.1 := by dsimp only [q]; have : (m₀ : ℝ) * (2 * Real.pi) ≤ w.im := hwA; linarith only [this]
      have hq2 : q.1 < 2 * Real.pi := by dsimp only [q]; linarith only [(hS_im w hwS).2, hm₀_ge]
      have hqB : q.1 ≤ t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [q]; rw [h4]; linarith only [(hS_im w hwS).2]
      have hφq : φ₂ q = w := by apply Complex.ext <;> simp [φ₂, q]
      have hmain_eq : ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 = e_cyl w := by
        rw [← mainHomeo_symm_eq]
        congr 2; apply Complex.exp_eq_exp_iff_exists_int.2
        refine ⟨-m₀, ?_⟩
        apply Complex.ext <;> simp [q]; ring
      exact ⟨q, ⟨⟨⟨hq1, hq2⟩, w, hwS, by simp [hmain_eq]⟩, hqB⟩, hφq⟩
  -- Split any periodic integrand over `Q = (Q ∩ B₁) ∪ (Q ∩ B₂)` into `S_C = (S_C ∩ A₁) ∪ (S_C ∩ A₂)`!
  have hsplit : ∀ (f_R : ℝ × ℝ → ℝ≥0∞) (f_C : ℂ → ℝ≥0∞),
      (∀ q : ℝ × ℝ, f_C (φ₁ q) = f_R q) → (∀ q : ℝ × ℝ, f_C (φ₂ q) = f_R q) →
      ∫⁻ q in Q, f_R q = ∫⁻ w in S_C, f_C w := by
    intro f_R f_C h1 h2
    have hQ_union : Q = (Q ∩ B₁) ∪ (Q ∩ B₂) := by
      ext q; simp only [Set.mem_union, Set.mem_inter_iff, B₁, B₂, Set.mem_setOf_eq]
      constructor
      · intro hq; rcases lt_or_ge (t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi)) q.1 with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hS_union : S_C = (S_C ∩ A₁) ∪ (S_C ∩ A₂) := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, A₁, A₂, Set.mem_setOf_eq]
      constructor
      · intro hw; rcases lt_or_ge w.im ((m₀ : ℝ) * (2 * Real.pi)) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hQ_disj : Disjoint (Q ∩ B₁) (Q ∩ B₂) := Set.disjoint_left.2 fun q hq1 hq2 => by
      have ha : t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < q.1 := hq1.2
      have hb : q.1 ≤ t_min - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := hq2.2
      linarith only [ha, hb]
    have hS_disj : Disjoint (S_C ∩ A₁) (S_C ∩ A₂) := Set.disjoint_left.2 fun w hw1 hw2 => by
      have ha : w.im < (m₀ : ℝ) * (2 * Real.pi) := hw1.2
      have hb : (m₀ : ℝ) * (2 * Real.pi) ≤ w.im := hw2.2
      linarith only [ha, hb]
    have hpart1 : ∫⁻ q in Q ∩ B₁, f_R q = ∫⁻ w in S_C ∩ A₁, f_C w := by
      rw [← himg1, Measure.volume_eq_prod, ← (hmp_φ (m₀ - 1)).1.setLIntegral_comp_emb (hmp_φ (m₀ - 1)).2 f_C (Q ∩ B₁)]
      congr 1; funext q; exact (h1 q).symm
    have hpart2 : ∫⁻ q in Q ∩ B₂, f_R q = ∫⁻ w in S_C ∩ A₂, f_C w := by
      rw [← himg2, Measure.volume_eq_prod, ← (hmp_φ m₀).1.setLIntegral_comp_emb (hmp_φ m₀).2 f_C (Q ∩ B₂)]
      congr 1; funext q; exact (h2 q).symm
    have hQ_split : ∫⁻ q in Q, f_R q = (∫⁻ q in Q ∩ B₁, f_R q) + (∫⁻ q in Q ∩ B₂, f_R q) := by
      have h1 : Q ∩ B₁ = Q ∩ B₂ᶜ := by ext q; simp [B₁, B₂]
      have h2 : ∫⁻ q in Q, f_R q = (∫⁻ q in Q ∩ B₂, f_R q) + (∫⁻ q in Q \ B₂, f_R q) := by
        rw [← lintegral_inter_add_diff f_R Q hB₂_meas]
      rw [add_comm, show Q \ B₂ = Q ∩ B₁ by rw [Set.diff_eq, ← h1]] at h2
      exact h2
    have hS_split : ∫⁻ w in S_C, f_C w = (∫⁻ w in S_C ∩ A₁, f_C w) + (∫⁻ w in S_C ∩ A₂, f_C w) := by
      have h1 : S_C ∩ A₁ = S_C ∩ A₂ᶜ := by ext w; simp [A₁, A₂]
      have h2 : ∫⁻ w in S_C, f_C w = (∫⁻ w in S_C ∩ A₂, f_C w) + (∫⁻ w in S_C \ A₂, f_C w) := by
        rw [← lintegral_inter_add_diff f_C S_C hA₂_meas]
      rw [add_comm, show S_C \ A₂ = S_C ∩ A₁ by rw [Set.diff_eq, ← h1]] at h2
      exact h2
    rw [hQ_split, hS_split, hpart1, hpart2]
  congr 1
  · refine hsplit _ _ (fun q => ?_) (fun q => ?_)
    · have hs : φ₁ q = ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) + (((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [φ₁]
      rw [hs, hdens_per, ← hdens_eq]
    · have hs : φ₂ q = ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) + ((m₀ : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [φ₂]
      rw [hs, hdens_per, ← hdens_eq]
  · refine hsplit _ _ (fun q => by simp [φ₁]) (fun q => by simp [φ₂])

set_option maxHeartbeats 800000 in
/-- Main-branch zero-winding piece activity decay: for a **fixed** energy threshold `δ_E > 0`
(independent of `ε`), any holomorphic injective chart `τ` of a main branch avoiding `{negEnd, posEnd}`
whose cylinder coordinate `ψ = coord ∘ cylinder ∘ τ` has winding `0` on `annulus c r` and total
activity `≤ δ_E` has activity `≤ ε` on `annulus c ρ` whenever `ρ ≤ κ * r`! -/
theorem main_piece_activity_winding_zero (σ : AN.FloerHamiltonianSimplex M.symp n)
    (hLF : FloerLocalFacts σ) :
    ∃ δ_E : ℝ, 0 < δ_E ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
          ∀ {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
            (a : FloerTrajectory σ γm γp k) (i : Fin k)
            {c r ρ : ℝ}, 0 ≤ c → 0 < r → 0 < ρ → ρ ≤ κ * r →
            ∀ {τ : ℂ → AN.RiemannSphere},
              ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ (annulus c r) →
              Set.InjOn τ (annulus c r) →
              (∀ z ∈ annulus c r, τ z ≠ a.tree.negEnd i ∧ τ z ≠ a.tree.posEnd i) →
              (∀ R : ℝ, c / r < R → R < r →
                winding (fun z => (a.tree.cylinder i (a.tree.main i) (τ z)).coord) R = 0) →
              floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' annulus c r) ≤ ENNReal.ofReal δ_E →
              floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' annulus c ρ) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ_E, hδE_pos, hsmall⟩ := small_annulus_rescaled_energy_le σ hLF
  refine ⟨δ_E, hδE_pos, fun {ε} hε => ?_⟩
  obtain ⟨r₀, T₀, hr₀_pos, hT₀_pos, hdec⟩ := hsmall (half_pos hε)
  -- Choose diameter bound `d_max` so `d_max / 2 ≤ min r₀ (min (π / 2) (√(ε / (4 * (n + 1)))))`!
  let d_max : ℝ := min r₀ (min (Real.pi / 2) (Real.sqrt (ε / (4 * ((n : ℝ) + 1)))))
  have hd_pos : 0 < d_max := lt_min hr₀_pos (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity)))
  obtain ⟨κ_d, hκd_pos, hκd_lt, hdiam⟩ := diam_log_le_of_winding_zero hd_pos
  obtain ⟨C_buf, hCbuf_gt, hround⟩ := exists_round_annulus_of_winding_ne_zero (Real.exp T₀) (Real.one_le_exp hT₀_pos.le)
  let κ : ℝ := κ_d / (2 * C_buf)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt : κ < 1 := by
    rw [div_lt_one (by positivity)]; linarith only [hκd_lt, hCbuf_gt]
  refine ⟨κ, hκ_pos, hκ_lt, fun {γm γp k} a i {c r ρ} hc hr hρ hρκ {τ} hτ_sm hτ_inj hτ_ne hwind0 hE_r => ?_⟩
  set Z : AN.RiemannSphere → ℂ := fun x => (a.tree.cylinder i (a.tree.main i) x).coord
  set ψ : ℂ → ℂ := fun z => Z (τ z)
  set e_cyl : ℂ → AN.RiemannSphere := fun w => (mainHomeo a.tree i).symm (OnePoint.some (Complex.exp w))
  set uC : ℂ → X := fun w => a.building.map i (a.tree.main i) (e_cyl w)
  obtain ⟨_, huC_res, hprops⟩ := isRescaledFloerOn_mainCylinder a i
  have hρr : ρ < r := lt_of_le_of_lt hρκ (by nlinarith only [hr, hκ_lt])
  by_cases hemp : annulus c ρ = ∅
  · rw [hemp, Set.image_empty]
    have h0 : floerActivityOn σ a.toData ∅ = 0 := by
      letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
      rw [← floerActivityMeasure_apply a MeasurableSet.empty, measure_empty]
    rw [h0]; exact zero_le _
  obtain ⟨z_ex, hz_ex1, hz_ex2⟩ := Set.nonempty_iff_ne_empty.2 hemp
  have hcρ_lt : c / ρ < ρ := hz_ex1.trans hz_ex2
  have hcr_lt : c / r < r := lt_trans (div_le_div_of_nonneg_left hc hρ hρr.le |>.trans_lt hcρ_lt) hρr
  -- `ψ` is holomorphic, nonvanishing, and injective on `annulus c r`!
  have hψ_diff : DifferentiableOn ℂ ψ (annulus c r) := by
    set U_dom : Set AN.RiemannSphere := {a.tree.negEnd i, a.tree.posEnd i}ᶜ
    have hU_open : IsOpen U_dom :=
      ((isClosed_singleton (x := a.tree.negEnd i)).union (isClosed_singleton (x := a.tree.posEnd i))).isOpen_compl
    have hZ_md : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z U_dom := by
      have h := a.tree.cylinder_holomorphic i (a.tree.main i) (a.tree.main_piece i)
      unfold AN.cylinderDomain at h; rwa [if_pos rfl] at h
    intro z hz
    have hτ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ z :=
      ((hτ_sm z hz).mdifferentiableWithinAt le_top).mdifferentiableAt ((isOpen_annulus c r).mem_nhds hz)
    have hτz_U : τ z ∈ U_dom := by rintro (h | h); exact (hτ_ne z hz).1 h; exact (hτ_ne z hz).2 h
    have hZ_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (τ z) := (hZ_md (τ z) hτz_U).mdifferentiableAt (hU_open.mem_nhds hτz_U)
    exact (mdifferentiableAt_iff_differentiableAt.1 (hZ_at.comp z hτ_md)).differentiableWithinAt
  have hψ_nz : ∀ z, c / r < ‖z‖ → ‖z‖ < r → ψ z ≠ 0 := fun z h1 h2 => AN.Cylinder.coord_ne_zero _
  have hψ_inj : Set.InjOn ψ (annulus c r) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hc_eq := AN.Cylinder.coord_injective heq
    have hinj := (a.tree.cylinder_main_bijective i).1
    have hx := @hinj ⟨τ z₁, hτ_ne z₁ hz₁⟩ ⟨τ z₂, hτ_ne z₂ hz₂⟩ hc_eq
    exact hτ_inj hz₁ hz₂ (congrArg Subtype.val hx)
  -- Extract global holomorphic logarithm `F` on `annulus c r` (`exp ∘ F = ψ`)!
  let R₀ : ℝ := (c / r + r) / 2
  have hR₀1 : c / r < R₀ := left_lt_add_div_two.2 hcr_lt
  have hR₀2 : R₀ < r := add_div_two_lt_right.2 hcr_lt
  obtain ⟨F, hF_diff, hF_exp⟩ := exists_holomorphic_log_of_winding_zero (div_nonneg hc hr.le)
    hψ_diff hψ_nz hR₀1 hR₀2 (hwind0 R₀ hR₀1 hR₀2)
  have hF_inj : Set.InjOn F (annulus c r) := fun z₁ hz₁ z₂ hz₂ heq =>
    hψ_inj hz₁ hz₂ (by rw [← hF_exp z₁ hz₁.1 hz₁.2, ← hF_exp z₂ hz₂.1 hz₂.2, heq])
  have hτ_eq_eF : ∀ z ∈ annulus c r, τ z = e_cyl (F z) := by
    intro z hz
    have hZ_eq : Z (τ z) = Z (e_cyl (F z)) := by
      dsimp only [Z]; rw [(hprops (F z)).2.2.1]; exact (hF_exp z hz.1 hz.2).symm
    have hinj := (a.tree.cylinder_main_bijective i).1
    have hx := @hinj ⟨τ z, hτ_ne z hz⟩ ⟨e_cyl (F z), (hprops (F z)).1, (hprops (F z)).2.1⟩
      (AN.Cylinder.coord_injective hZ_eq)
    exact congrArg Subtype.val hx
  -- Diameter bound on `annulus c (κ_d * r)`: `∀ z₁ z₂ ∈ annulus c (κ_d * r), ‖F z₁ - F z₂‖ < d_max`!
  let r_d : ℝ := κ_d * r
  have hrd_pos : 0 < r_d := mul_pos hκd_pos hr
  have hrd_lt_r : r_d < r := by dsimp only [r_d]; nlinarith only [hr, hκd_lt]
  have hdiam_rd : ∀ z₁ ∈ annulus c r_d, ∀ z₂ ∈ annulus c r_d, ‖F z₁ - F z₂‖ < d_max :=
    hdiam hc hr hrd_pos le_rfl hF_diff (fun z₁ hz₁ z₂ hz₂ heq => by
      dsimp only at heq
      rw [hF_exp z₁ hz₁.1 hz₁.2, hF_exp z₂ hz₂.1 hz₂.2] at heq; exact hψ_inj hz₁ hz₂ heq)
  -- Core sub-annulus bound: for any `a_m, R₁, R₂` with `0 < a_m`, `c / r_d ≤ a_m`, `a_m * C_buf < R₁ < R₂`, `R₂ * C_buf < r_d`:
  have hsub_bound : ∀ a_m R₁ R₂ : ℝ, 0 < a_m → c / r_d ≤ a_m → R₁ < R₂ →
      a_m * C_buf < R₁ → R₂ * C_buf < r_d →
      floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}) ≤
        ENNReal.ofReal ε := by
    intro a_m R₁ R₂ ham_pos hcam hR₁₂ hbuf1 hbuf2
    have hR₁_pos : 0 < R₁ := lt_trans (mul_pos ham_pos (by linarith only [hCbuf_gt])) hbuf1
    have ham_lt_R₁ : a_m < R₁ := lt_trans (by nlinarith only [ham_pos, hCbuf_gt]) hbuf1
    have hR₂_lt_rd : R₂ < r_d := lt_trans (by nlinarith only [hR₁_pos, hR₁₂, hCbuf_gt]) hbuf2
    have hsub_am : {z : ℂ | a_m < ‖z‖ ∧ ‖z‖ < r_d} ⊆ annulus c r_d := fun z hz =>
      ⟨lt_of_le_of_lt hcam hz.1, hz.2⟩
    have hsub_ann_r : annulus c r_d ⊆ annulus c r := annulus_mono hc hrd_pos hrd_lt_r.le
    have hF_am : DifferentiableOn ℂ F {z : ℂ | a_m < ‖z‖ ∧ ‖z‖ < r_d} := hF_diff.mono (hsub_am.trans hsub_ann_r)
    have hF_am_inj : Set.InjOn F {z : ℂ | a_m < ‖z‖ ∧ ‖z‖ < r_d} := hF_inj.mono (hsub_am.trans hsub_ann_r)
    obtain ⟨w₀, hw₀_not, hw₀_wind⟩ := exists_hole_center_of_injOn ham_pos.le (ham_lt_R₁.trans (hR₁₂.trans hR₂_lt_rd))
      hF_am hF_am_inj
    obtain ⟨r_in, r_mid1, r_mid2, r_out, hrin_pos, hK1, hmid12, hK2, hcont, hsurj⟩ :=
      hround ham_pos (hF_am.sub (differentiableOn_const w₀))
        (fun z₁ hz₁ z₂ hz₂ heq => hF_am_inj hz₁ hz₂ (sub_left_inj.1 heq))
        (fun z h1 h2 h0 => hw₀_not ⟨z, ⟨h1, h2⟩, sub_eq_zero.1 h0⟩)
        hw₀_wind hR₁₂ hbuf1 hbuf2
    have hrin_lt_rout : r_in < r_out := by
      have he1 : 1 ≤ Real.exp T₀ := Real.one_le_exp hT₀_pos.le
      have hmid1_pos : 0 < r_mid1 := lt_of_lt_of_le (mul_pos hrin_pos (Real.exp_pos T₀)) hK1
      have hmid2_pos : 0 < r_mid2 := hmid1_pos.trans hmid12
      calc r_in ≤ r_in * Real.exp T₀ := le_mul_of_one_le_right hrin_pos.le he1
        _ ≤ r_mid1 := hK1
        _ < r_mid2 := hmid12
        _ ≤ r_mid2 * Real.exp T₀ := le_mul_of_one_le_right hmid2_pos.le he1
        _ ≤ r_out := hK2
    have hrout_pos : 0 < r_out := hrin_pos.trans hrin_lt_rout
    -- Prove `r_out ≤ d_max / 2`! (Pick `s` arbitrarily close to `r_out`: both `w₀ + s` and `w₀ - s` lie in `F '' {a_m < ‖z‖ < r_d}`!)
    have hrout_le : r_out ≤ d_max / 2 := by
      by_contra hgt; push_neg at hgt
      let s : ℝ := (max r_in (d_max / 2) + r_out) / 2
      have hs_gt_in : r_in < s := lt_of_le_of_lt (le_max_left _ _) (left_lt_add_div_two.2 (max_lt hrin_lt_rout hgt))
      have hs_gt_d : d_max / 2 < s := lt_of_le_of_lt (le_max_right _ _) (left_lt_add_div_two.2 (max_lt hrin_lt_rout hgt))
      have hs_lt_out : s < r_out := add_div_two_lt_right.2 (max_lt hrin_lt_rout hgt)
      have hs_pos : 0 < s := hrin_pos.trans hs_gt_in
      obtain ⟨z₁, hz₁1, hz₁2, hFz₁⟩ := hsurj (s : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le])
        (by rwa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le])
      obtain ⟨z₂, hz₂1, hz₂2, hFz₂⟩ := hsurj (-(s : ℂ))
        (by rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le])
        (by rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le])
      have hdist_eq : ‖F z₁ - F z₂‖ = 2 * s := by
        have h1 : F z₁ - F z₂ = (F z₁ - w₀) - (F z₂ - w₀) := by ring
        rw [h1, hFz₁, hFz₂, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have hlt := hdiam_rd z₁ (hsub_am ⟨hz₁1, hz₁2⟩) z₂ (hsub_am ⟨hz₂1, hz₂2⟩)
      linarith only [hdist_eq, hlt, hs_gt_d]
    have hrout_le_r0 : r_out ≤ r₀ := hrout_le.trans (by linarith only [min_le_left r₀ (min (Real.pi / 2) (Real.sqrt (ε / (4 * ((n : ℝ) + 1))))), hd_pos])
    have hrout_lt_pi : r_out < Real.pi := by
      have h1 : d_max ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hrout_le, h1, Real.pi_pos]
    -- Translate `uC` by `w₀`: `u_sh ζ := uC (w₀ + ζ)` on `{r_in < ‖ζ‖ < r_out}`!
    let S_out : Set ℂ := {w : ℂ | r_in < ‖w - w₀‖ ∧ ‖w - w₀‖ < r_out}
    let S_mid : Set ℂ := {w : ℂ | Real.exp T₀ * r_in < ‖w - w₀‖ ∧ ‖w - w₀‖ < Real.exp (-T₀) * r_out}
    have hS_out_im : ∀ w ∈ S_out, w₀.im - Real.pi < w.im ∧ w.im < (w₀.im - Real.pi) + 2 * Real.pi := by
      intro w hw
      have h1 : |w.im - w₀.im| < Real.pi := by
        have h2 := Complex.abs_im_le_abs (w - w₀)
        rw [← Complex.norm_eq_abs, Complex.sub_im] at h2
        exact lt_of_le_of_lt h2 (hw.2.trans hrout_lt_pi)
      have h2 := abs_lt.1 h1
      exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
    have hS_mid_sub_out : S_mid ⊆ S_out := fun w hw =>
      ⟨lt_of_le_of_lt (le_mul_of_one_le_left hrin_pos.le (Real.one_le_exp hT₀_pos.le)) hw.1,
       lt_of_lt_of_le hw.2 (mul_le_of_le_one_left hrout_pos.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hT₀_pos.le)))⟩
    have hS_out_img_sub : (fun w => (a.tree.main i, e_cyl w)) '' S_out ⊆
        (fun z => (a.tree.main i, τ z)) '' annulus c r := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      obtain ⟨z, hz1, hz2, hFz⟩ := hsurj (w - w₀) hw1 hw2
      have hzr : z ∈ annulus c r := hsub_ann_r (hsub_am ⟨hz1, hz2⟩)
      have hw_eq : F z = w := by linear_combination hFz
      exact ⟨z, hzr, by dsimp only; rw [hτ_eq_eF z hzr, hw_eq]⟩
    have hR_img_sub : (fun z => (a.tree.main i, τ z)) '' {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂} ⊆
        (fun w => (a.tree.main i, e_cyl w)) '' S_mid := by
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hzr : z ∈ annulus c r := hsub_ann_r (hsub_am ⟨ham_lt_R₁.trans hz1, hz2.trans hR₂_lt_rd⟩)
      have hcm := hcont z hz1 hz2
      refine ⟨F z, ⟨lt_of_le_of_lt (by linarith only [hK1]) hcm.1, ?_⟩, by dsimp only; rw [hτ_eq_eF z hzr]⟩
      have h2 : r_mid2 ≤ Real.exp (-T₀) * r_out := by
        rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos T₀)]; exact hK2
      exact lt_of_lt_of_le hcm.2 h2
    -- Total `rescaledFloerEnergy` on `S_out` is `≤ δ_E`, so `small_annulus_rescaled_energy_le` gives `≤ ε / 2` on `S_mid`!
    have hE_out_le : rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_out ≤ ENNReal.ofReal δ_E := by
      have h1 := main_strip_subset_activity_eq a i hS_out_im
      calc rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_out
          ≤ rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_out + _ := le_self_add
        _ = floerActivityOn σ a.toData ((fun w => (a.tree.main i, e_cyl w)) '' S_out) := h1.symm
        _ ≤ floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' annulus c r) :=
            floerActivityOn_mono _ hS_out_img_sub
        _ ≤ ENNReal.ofReal δ_E := hE_r
    -- Shift by `w₀` to apply `hdec` on `{r_in < ‖ζ‖ < r_out}`!
    let u_sh : ℂ → X := fun ζ => uC (w₀ + ζ)
    let ℓ_sh : ℝ → AN.FloerSimplex n := fun s => a.line.line i (w₀.re + s)
    have hℓ_orig : IsRescaledMorsePath 1 (a.line.line i) :=
      ⟨zero_le_one, le_rfl, a.line.smooth i, fun s j => by simpa only [one_mul] using a.line.flow i s j⟩
    have hℓ_sh : IsRescaledMorsePath 1 ℓ_sh := by
      have h := isRescaledMorsePath_shift_scale (s₀ := w₀.re) (lam := 1) hℓ_orig zero_le_one (by norm_num)
      simpa only [one_mul] using h
    have hu_sh : IsRescaledFloerOn σ ℓ_sh w₀.im 1 u_sh {ζ : ℂ | r_in < ‖ζ‖ ∧ ‖ζ‖ < r_out} := by
      have huC_res' : IsRescaledFloerOn σ (a.line.line i) 0 1 uC Set.univ := huC_res
      have h := isRescaledFloerOn_shift_scale (M := M) (lam := 1) (s₀ := w₀.re) (t₁ := w₀.im) isOpen_univ huC_res'
      have hw₀_eq : (w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I = w₀ := by apply Complex.ext <;> simp
      have hfun : (uC ∘ fun ζ : ℂ => ((w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I) + (1 : ℝ) * ζ) = u_sh := by
        funext ζ; simp [u_sh, hw₀_eq]
      have hℓeq : (fun s => a.line.line i (w₀.re + 1 * s)) = ℓ_sh := by funext s; simp [ℓ_sh]
      dsimp only at h
      rw [hfun, hℓeq, Set.preimage_univ] at h
      simp only [one_mul, zero_add] at h
      exact ⟨h.1.mono (Set.subset_univ _), fun ζ _ => h.2 ζ trivial⟩
    have hsh_en : ∀ (A : Set ℂ), MeasurableSet A →
        rescaledFloerEnergy σ ℓ_sh w₀.im 1 u_sh A =
          rescaledFloerEnergy σ (a.line.line i) 0 1 uC ((fun ζ => w₀ + ζ) '' A) := by
      intro A hAm
      have h := rescaledFloerEnergy_shift_scale (σ := σ) (ℓ := a.line.line i) (t₀ := 0) (r := 1)
        (s₀ := w₀.re) (t₁ := w₀.im) (lam := 1)
        zero_lt_one isOpen_univ huC_res.1 hAm (fun _ _ => trivial)
      have hw₀_eq : (w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I = w₀ := by apply Complex.ext <;> simp
      have hfun : (uC ∘ fun ζ : ℂ => ((w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I) + (1 : ℝ) * ζ) = u_sh := by
        funext ζ; simp [u_sh, hw₀_eq]
      have hφ : (fun ζ : ℂ => ((w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I) + (1 : ℝ) * ζ) = fun ζ => w₀ + ζ := by
        funext ζ; simp [hw₀_eq]
      have hℓeq : (fun s => a.line.line i (w₀.re + 1 * s)) = ℓ_sh := by funext s; simp [ℓ_sh]
      dsimp only at h
      rw [hfun, hφ, hℓeq] at h
      simpa only [one_mul, zero_add] using h
    have hmeas_out : MeasurableSet {ζ : ℂ | r_in < ‖ζ‖ ∧ ‖ζ‖ < r_out} :=
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hmeas_mid : MeasurableSet {ζ : ℂ | Real.exp T₀ * r_in < ‖ζ‖ ∧ ‖ζ‖ < Real.exp (-T₀) * r_out} :=
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
    have himg_out : (fun ζ => w₀ + ζ) '' {ζ : ℂ | r_in < ‖ζ‖ ∧ ‖ζ‖ < r_out} = S_out := by
      ext w; constructor
      · rintro ⟨ζ, hζ, rfl⟩; simpa [S_out] using hζ
      · intro hw; exact ⟨w - w₀, hw, add_sub_cancel w₀ w⟩
    have himg_mid : (fun ζ => w₀ + ζ) '' {ζ : ℂ | Real.exp T₀ * r_in < ‖ζ‖ ∧ ‖ζ‖ < Real.exp (-T₀) * r_out} = S_mid := by
      ext w; constructor
      · rintro ⟨ζ, hζ, rfl⟩; simpa [S_mid] using hζ
      · intro hw; exact ⟨w - w₀, hw, add_sub_cancel w₀ w⟩
    have hE_mid_le : rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_mid ≤ ENNReal.ofReal (ε / 2) := by
      rw [← himg_mid, ← hsh_en _ hmeas_mid]
      have hne_mid : Real.exp T₀ * r_in < Real.exp (-T₀) * r_out := by
        have h1 : Real.exp T₀ * r_in ≤ r_mid1 := by linarith only [hK1]
        have h2 : r_mid2 ≤ Real.exp (-T₀) * r_out := by
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos T₀)]; exact hK2
        linarith only [h1, hmid12, h2]
      exact hdec ℓ_sh w₀.im 1 hℓ_sh u_sh r_in r_out hrin_pos (by linarith only [hrout_le_r0]) hne_mid
        hu_sh (by rw [hsh_en _ hmeas_out, himg_out]; exact hE_out_le)
    -- Bound Morse variation on `S_mid` by `(n / 2) * volume (square of side 2 * r_out) ≤ 2 * n * r_out^2 ≤ ε / 2`!
    have hM_mid_le : ∫⁻ w in S_mid, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re) ≤
        ENNReal.ofReal (ε / 2) := by
      have hvel_le : ∀ w : ℂ,
          ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re) ≤ ENNReal.ofReal ((n : ℝ) / 2) := by
        intro w; refine ENNReal.ofReal_le_ofReal ?_
        have hmv : morseVelocityNorm (a.line.line i) w.re ≤ (n : ℝ) * Real.pi := by
          unfold morseVelocityNorm
          calc ∑ j : Fin n, AN.FloerSimplex.velocity (a.line.line i w.re).val j
              ≤ ∑ _j : Fin n, Real.pi := Finset.sum_le_sum fun j _ => by
                unfold AN.FloerSimplex.velocity
                have h1 := Real.sin_le_one (Real.pi * (a.line.line i w.re).val j)
                nlinarith only [h1, Real.pi_pos]
            _ = (n : ℝ) * Real.pi := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have h1 : (1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re ≤ (1 / (2 * Real.pi)) * ((n : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
        have h2 : (1 / (2 * Real.pi)) * ((n : ℝ) * Real.pi) = (n : ℝ) / 2 := by
          field_simp [Real.pi_ne_zero]; ring
        linarith only [h1, h2]
      have hS_sub_box : S_mid ⊆ Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (w₀.re - r_out) (w₀.re + r_out) ×ˢ Set.Icc (w₀.im - r_out) (w₀.im + r_out)) := by
        intro w hw
        have hlt : ‖w - w₀‖ < r_out := (hS_mid_sub_out hw).2
        have hre : |w.re - w₀.re| < r_out := by
          have h1 := Complex.abs_re_le_abs (w - w₀); rw [← Complex.norm_eq_abs, Complex.sub_re] at h1
          exact lt_of_le_of_lt h1 hlt
        have him : |w.im - w₀.im| < r_out := by
          have h1 := Complex.abs_im_le_abs (w - w₀); rw [← Complex.norm_eq_abs, Complex.sub_im] at h1
          exact lt_of_le_of_lt h1 hlt
        have h1 := abs_lt.1 hre; have h2 := abs_lt.1 him
        change (w.re ∈ Set.Icc (w₀.re - r_out) (w₀.re + r_out)) ∧ (w.im ∈ Set.Icc (w₀.im - r_out) (w₀.im + r_out))
        exact ⟨⟨by linarith only [h1.1], by linarith only [h1.2]⟩, ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
      have hvol_box : volume (Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (w₀.re - r_out) (w₀.re + r_out) ×ˢ Set.Icc (w₀.im - r_out) (w₀.im + r_out))) =
          ENNReal.ofReal (4 * r_out ^ 2) := by
        rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
          (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        have h1 : w₀.re + r_out - (w₀.re - r_out) = 2 * r_out := by ring
        have h2 : w₀.im + r_out - (w₀.im - r_out) = 2 * r_out := by ring
        rw [h1, h2, ← ENNReal.ofReal_mul (by linarith only [hrout_pos] : (0 : ℝ) ≤ 2 * r_out)]
        congr 1; ring
      have hrout_sq : 2 * (n : ℝ) * r_out ^ 2 ≤ ε / 2 := by
        have hd_sqrt : d_max ≤ Real.sqrt (ε / (4 * ((n : ℝ) + 1))) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h1 : r_out ≤ Real.sqrt (ε / (4 * ((n : ℝ) + 1))) := by linarith only [hrout_le, hd_sqrt, hd_pos]
        have h2 : r_out ^ 2 ≤ ε / (4 * ((n : ℝ) + 1)) := by
          have hsq : r_out ^ 2 ≤ (Real.sqrt (ε / (4 * ((n : ℝ) + 1)))) ^ 2 :=
            sq_le_sq.2 (by rw [abs_of_nonneg hrout_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h1)
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have h3 : 2 * (n : ℝ) * r_out ^ 2 ≤ 2 * (n : ℝ) * (ε / (4 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        refine h3.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith only [hε, Nat.cast_nonneg (α := ℝ) n]
      have hS_mid_meas : MeasurableSet S_mid :=
        ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)).measurableSet
      calc ∫⁻ w in S_mid, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re)
          ≤ ∫⁻ _w in S_mid, ENNReal.ofReal ((n : ℝ) / 2) := setLIntegral_mono' hS_mid_meas fun w _ => hvel_le w
        _ = ENNReal.ofReal ((n : ℝ) / 2) * volume S_mid := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((n : ℝ) / 2) * ENNReal.ofReal (4 * r_out ^ 2) :=
            mul_le_mul_left' ((measure_mono hS_sub_box).trans_eq hvol_box) _
        _ = ENNReal.ofReal (2 * (n : ℝ) * r_out ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hrout_sq
    calc floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂})
        ≤ floerActivityOn σ a.toData ((fun w => (a.tree.main i, e_cyl w)) '' S_mid) :=
          floerActivityOn_mono _ hR_img_sub
      _ = rescaledFloerEnergy σ (a.line.line i) 0 1 uC S_mid +
          ∫⁻ w in S_mid, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) w.re) :=
          main_strip_subset_activity_eq a i (fun w hw => hS_out_im w (hS_mid_sub_out hw))
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hE_mid_le hM_mid_le
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  -- Finish for both `c > 0` (directly) and `c = 0` (monotone union `⋃ m, {ρ / (m + 2) < ‖z‖ < ρ}`)!
  rcases hc.eq_or_lt with rfl | hc_pos
  · let S_m : ℕ → Set a.tree.Preimage := fun m =>
      (fun z => (a.tree.main i, τ z)) '' {z : ℂ | ρ / ((m : ℝ) + 2) < ‖z‖ ∧ ‖z‖ < ρ}
    have hS_mono : Monotone S_m := by
      intro a₁ b₁ hab
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨z, ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hρ.le (by positivity)
        (add_le_add_right (Nat.cast_le.2 hab) _)) hz1, hz2⟩, rfl⟩
    have hS_union : (fun z => (a.tree.main i, τ z)) '' annulus 0 ρ = ⋃ m : ℕ, S_m m := by
      ext p; simp only [Set.mem_image, Set.mem_iUnion, S_m, mem_annulus, zero_div]
      constructor
      · rintro ⟨z, ⟨hz0, hzρ⟩, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (ρ / ‖z‖)
        refine ⟨m, z, ⟨?_, hzρ⟩, rfl⟩
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hz0] at hm; nlinarith only [hm, hz0]
      · rintro ⟨m, z, ⟨hm, hzρ⟩, rfl⟩
        exact ⟨z, ⟨lt_trans (div_pos hρ (by positivity)) hm, hzρ⟩, rfl⟩
    rw [hS_union]
    refine floerActivityOn_main_iUnion_le a i hS_mono (fun m _ hp => by rcases hp with ⟨_, _, rfl⟩; rfl) fun m => ?_
    have ham_pos : 0 < (ρ / ((m : ℝ) + 2)) / (2 * C_buf) := by positivity
    have hR12 : ρ / ((m : ℝ) + 2) < ρ := div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hbuf1 : ((ρ / ((m : ℝ) + 2)) / (2 * C_buf)) * C_buf < ρ / ((m : ℝ) + 2) := by
      have h1 : ((ρ / ((m : ℝ) + 2)) / (2 * C_buf)) * C_buf = (ρ / ((m : ℝ) + 2)) / 2 := by
        field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      rw [h1]; exact half_lt_self (by positivity)
    have hbuf2 : ρ * C_buf < r_d := by
      have h1 : (κ_d / (2 * C_buf)) * r * C_buf = r_d / 2 := by
        dsimp only [r_d]; field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      have h2 : ρ * C_buf ≤ (κ_d / (2 * C_buf)) * r * C_buf :=
        mul_le_mul_of_nonneg_right hρκ (by linarith only [hCbuf_gt])
      linarith only [h1, h2, hrd_pos]
    exact hsub_bound _ (ρ / ((m : ℝ) + 2)) ρ ham_pos (by rw [zero_div]; exact ham_pos.le) hR12 hbuf1 hbuf2
  · -- `c > 0`: apply `hsub_bound` directly with `a_m := c / r_d`, `R₁ := c / ρ`, `R₂ := ρ`!
    have hbuf2 : ρ * C_buf < r_d := by
      have h1 : (κ_d / (2 * C_buf)) * r * C_buf = r_d / 2 := by
        dsimp only [r_d]; field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      have h2 : ρ * C_buf ≤ (κ_d / (2 * C_buf)) * r * C_buf :=
        mul_le_mul_of_nonneg_right hρκ (by linarith only [hCbuf_gt])
      linarith only [h1, h2, hrd_pos]
    have hbuf1 : (c / r_d) * C_buf < c / ρ := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hrd_pos hρ]
      nlinarith only [hbuf2, hc_pos]
    exact hsub_bound (c / r_d) (c / ρ) ρ (div_pos hc_pos hrd_pos) le_rfl hcρ_lt hbuf1 hbuf2

set_option maxHeartbeats 800000 in
/-- Main-branch nonzero-winding piece activity decay (breaking neck): for a **fixed** energy
threshold `δ_E > 0` (independent of `ε`), any holomorphic injective chart `τ` of a main branch
avoiding `{negEnd, posEnd}` whose cylinder coordinate `ψ = coord ∘ cylinder ∘ τ` has nonzero winding
on `annulus c r` and total activity `≤ δ_E` has activity `≤ ε` on `annulus c ρ` whenever `ρ ≤ κ * r`! -/
theorem main_piece_activity_winding_ne_zero (σ : AN.FloerHamiltonianSimplex M.symp n)
    (hLF : FloerLocalFacts σ) :
    ∃ δ_E : ℝ, 0 < δ_E ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
          ∀ {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
            (a : FloerTrajectory σ γm γp k) (i : Fin k)
            {c r ρ : ℝ}, 0 ≤ c → 0 < r → 0 < ρ → ρ ≤ κ * r →
            ∀ {τ : ℂ → AN.RiemannSphere},
              ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ (annulus c r) →
              Set.InjOn τ (annulus c r) →
              (∀ z ∈ annulus c r, τ z ≠ a.tree.negEnd i ∧ τ z ≠ a.tree.posEnd i) →
              (∀ R : ℝ, c / r < R → R < r →
                winding (fun z => (a.tree.cylinder i (a.tree.main i) (τ z)).coord) R ≠ 0) →
              floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' annulus c r) ≤ ENNReal.ofReal δ_E →
              floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' annulus c ρ) ≤ ENNReal.ofReal ε := by
  have hbr_all : ∀ v : Fin (n + 1), ∃ δ_v : ℝ, 0 < δ_v ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (δ_m : ℝ) (W : Set (AN.FloerSimplex n)) (T : ℝ),
          0 < δ_m ∧ IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧ 0 < T ∧
          ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
            (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
            IsRescaledMorsePath 1 ℓ →
            IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
              {w : ℂ | a < w.re ∧ w.re < b} →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ_v →
            ∫ s in (a + T)..(b - T), morseVelocityNorm ℓ s ≤ δ_m →
            a + T < b - T →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a + T) (b - T),
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal ε :=
    fun v => breaking_neck_energy_small σ hLF v
  choose δ_v hδv_pos hbr using hbr_all
  let δ_E : ℝ := min (1 / 4) (Finset.univ.inf' Finset.univ_nonempty δ_v)
  have hδE_pos : 0 < δ_E := lt_min (by norm_num) ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun v _ => hδv_pos v)
  have hδE_le_quarter : δ_E ≤ 1 / 4 := min_le_left _ _
  have hδE_le_v : ∀ v : Fin (n + 1), δ_E ≤ δ_v v := fun v =>
    (min_le_right _ _).trans (Finset.inf'_le δ_v (Finset.mem_univ v))
  refine ⟨δ_E, hδE_pos, fun {ε} hε => ?_⟩
  have hbr_eps : ∀ v : Fin (n + 1),
      ∃ (δ_m : ℝ) (W : Set (AN.FloerSimplex n)) (T : ℝ),
        0 < δ_m ∧ IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧ 0 < T ∧
        ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
          (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
          IsRescaledMorsePath 1 ℓ →
          IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
            {w : ℂ | a < w.re ∧ w.re < b} →
          (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
            ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
              (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal (δ_v v) →
          ∫ s in (a + T)..(b - T), morseVelocityNorm ℓ s ≤ δ_m →
          a + T < b - T →
          (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a + T) (b - T),
            ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
              (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal (ε / 2) :=
    fun v => hbr v (half_pos hε)
  choose δ_m W_v T_v hδm_pos hW_open hW_mem hTv_pos hbr_est using hbr_eps
  -- For each `v`, find `η_v > 0` so the coordinate ball `{p | ∀ j, |p.val j - (vertex v).val j| < η_v} ⊆ W_v`!
  have hex_η : ∀ v : Fin (n + 1), ∃ η_v : ℝ, 0 < η_v ∧
      ∀ p : AN.FloerSimplex n, (∀ j : Fin n, |p.val j - (AN.FloerSimplex.vertex v).val j| < η_v) → p ∈ W_v v := by
    intro v
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.1 (hW_open v)
    have hmem_U : (AN.FloerSimplex.vertex v).val ∈ U := by
      have : AN.FloerSimplex.vertex v ∈ Subtype.val ⁻¹' U := hU_eq.symm ▸ hW_mem v
      exact this
    obtain ⟨η_v, hηv_pos, hηv_sub⟩ := Metric.isOpen_iff.1 hUo _ hmem_U
    refine ⟨η_v, hηv_pos, fun p hp => ?_⟩
    rw [← hU_eq]
    refine hηv_sub ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hηv_pos]
    intro j; rw [Real.dist_eq]; exact hp j
  choose η_v hηv_pos hηv_sub using hex_η
  let δ_m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_m
  let η_min : ℝ := Finset.univ.inf' Finset.univ_nonempty η_v
  have hδm_min_pos : 0 < δ_m_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun v _ => hδm_pos v
  have hη_min_pos : 0 < η_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun v _ => hηv_pos v
  let ε_M : ℝ := min (min (1 / 4) η_min) (min (ε / 2) δ_m_min / (2 * ((n : ℝ) + 1)))
  have hεM_pos : 0 < ε_M := lt_min (lt_min (by norm_num) hη_min_pos) (by positivity)
  have hεM_le_q : ε_M ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεM_le_η : ∀ v : Fin (n + 1), ε_M ≤ η_v v := fun v =>
    ((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le η_v (Finset.mem_univ v))
  have h2nεM_le : 2 * (n : ℝ) * ε_M ≤ min (ε / 2) δ_m_min := by
    have h1 : ε_M ≤ min (ε / 2) δ_m_min / (2 * ((n : ℝ) + 1)) := min_le_right _ _
    have h2 : 2 * (n : ℝ) * ε_M ≤ 2 * (n : ℝ) * (min (ε / 2) δ_m_min / (2 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hmin_nn : 0 ≤ min (ε / 2) δ_m_min := le_min (half_pos hε).le hδm_min_pos.le
    nlinarith only [hmin_nn, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨T_M, hTM_pos, hmv_gap⟩ := morse_velocity_gap n hεM_pos hεM_le_q
  let T_tot : ℝ := T_M + (∑ v : Fin (n + 1), T_v v) + 1
  have hTtot_pos : 0 < T_tot := by
    have hsum_nn : 0 ≤ ∑ v : Fin (n + 1), T_v v := Finset.sum_nonneg fun v _ => (hTv_pos v).le
    dsimp only [T_tot]; linarith only [hTM_pos, hsum_nn]
  have hTv_le : ∀ v : Fin (n + 1), T_M + T_v v < T_tot := fun v => by
    have h1 : T_v v ≤ ∑ w : Fin (n + 1), T_v w :=
      Finset.single_le_sum (fun w _ => (hTv_pos w).le) (Finset.mem_univ v)
    dsimp only [T_tot]; linarith only [h1]
  obtain ⟨C_buf, hCbuf_gt, hround⟩ := exists_round_annulus_of_winding_ne_zero (Real.exp T_tot) (Real.one_le_exp hTtot_pos.le)
  let κ : ℝ := 1 / (2 * C_buf)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt : κ < 1 := by rw [div_lt_one (by positivity)]; linarith only [hCbuf_gt]
  refine ⟨κ, hκ_pos, hκ_lt, fun {γm γp k} a i {c r ρ} hc hr hρ hρκ {τ} hτ_sm hτ_inj hτ_ne hwind_ne hE_r => ?_⟩
  set Z : AN.RiemannSphere → ℂ := fun x => (a.tree.cylinder i (a.tree.main i) x).coord
  set ψ : ℂ → ℂ := fun z => Z (τ z)
  set e_cyl : ℂ → AN.RiemannSphere := fun w => (mainHomeo a.tree i).symm (OnePoint.some (Complex.exp w))
  set uC : ℂ → X := fun w => a.building.map i (a.tree.main i) (e_cyl w)
  obtain ⟨_, huC_res, hprops⟩ := isRescaledFloerOn_mainCylinder a i
  have hρr : ρ < r := lt_of_le_of_lt hρκ (by nlinarith only [hr, hκ_lt])
  by_cases hemp : annulus c ρ = ∅
  · rw [hemp, Set.image_empty]
    have h0 : floerActivityOn σ a.toData ∅ = 0 := by
      letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
      rw [← floerActivityMeasure_apply a MeasurableSet.empty, measure_empty]
    rw [h0]; exact zero_le _
  obtain ⟨z_ex, hz_ex1, hz_ex2⟩ := Set.nonempty_iff_ne_empty.2 hemp
  have hcρ_lt : c / ρ < ρ := hz_ex1.trans hz_ex2
  have hψ_diff : DifferentiableOn ℂ ψ (annulus c r) := by
    set U_dom : Set AN.RiemannSphere := {a.tree.negEnd i, a.tree.posEnd i}ᶜ
    have hU_open : IsOpen U_dom :=
      ((isClosed_singleton (x := a.tree.negEnd i)).union (isClosed_singleton (x := a.tree.posEnd i))).isOpen_compl
    have hZ_md : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z U_dom := by
      have h := a.tree.cylinder_holomorphic i (a.tree.main i) (a.tree.main_piece i)
      unfold AN.cylinderDomain at h; rwa [if_pos rfl] at h
    intro z hz
    have hτ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ z :=
      ((hτ_sm z hz).mdifferentiableWithinAt le_top).mdifferentiableAt ((isOpen_annulus c r).mem_nhds hz)
    have hτz_U : τ z ∈ U_dom := by rintro (h | h); exact (hτ_ne z hz).1 h; exact (hτ_ne z hz).2 h
    have hZ_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (τ z) := (hZ_md (τ z) hτz_U).mdifferentiableAt (hU_open.mem_nhds hτz_U)
    exact (mdifferentiableAt_iff_differentiableAt.1 (hZ_at.comp z hτ_md)).differentiableWithinAt
  have hψ_nz : ∀ z, c / r < ‖z‖ → ‖z‖ < r → ψ z ≠ 0 := fun z _ _ => AN.Cylinder.coord_ne_zero _
  have hψ_inj : Set.InjOn ψ (annulus c r) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hc_eq := AN.Cylinder.coord_injective heq
    have hinj := (a.tree.cylinder_main_bijective i).1
    have hx := @hinj ⟨τ z₁, hτ_ne z₁ hz₁⟩ ⟨τ z₂, hτ_ne z₂ hz₂⟩ hc_eq
    exact hτ_inj hz₁ hz₂ (congrArg Subtype.val hx)
  -- Core sub-annulus bound for `0 < a_m`, `c / r ≤ a_m`, `a_m * C_buf < R₁ < R₂`, `R₂ * C_buf < r`:
  have hsub_bound : ∀ a_m R₁ R₂ : ℝ, 0 < a_m → c / r ≤ a_m → R₁ < R₂ →
      a_m * C_buf < R₁ → R₂ * C_buf < r →
      floerActivityOn σ a.toData ((fun z => (a.tree.main i, τ z)) '' {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}) ≤
        ENNReal.ofReal ε := by
    intro a_m R₁ R₂ ham_pos hcam hR₁₂ hbuf1 hbuf2
    have hR₁_pos : 0 < R₁ := lt_trans (mul_pos ham_pos (by linarith only [hCbuf_gt])) hbuf1
    have ham_lt_R₁ : a_m < R₁ := lt_trans (by nlinarith only [ham_pos, hCbuf_gt]) hbuf1
    have hR₂_lt_r : R₂ < r := lt_trans (by nlinarith only [hR₁_pos, hR₁₂, hCbuf_gt]) hbuf2
    have hsub_am : {z : ℂ | a_m < ‖z‖ ∧ ‖z‖ < r} ⊆ annulus c r := fun z hz => ⟨lt_of_le_of_lt hcam hz.1, hz.2⟩
    obtain ⟨r_in, r_mid1, r_mid2, r_out, hrin_pos, hK1, hmid12, hK2, hcont, hsurj⟩ :=
      hround ham_pos (hψ_diff.mono hsub_am) (hψ_inj.mono hsub_am)
        (fun z h1 h2 => hψ_nz z (lt_of_le_of_lt hcam h1) h2)
        (fun R h1 h2 => hwind_ne R (lt_of_le_of_lt hcam h1) h2)
        hR₁₂ hbuf1 hbuf2
    have hrmid1_pos : 0 < r_mid1 := lt_of_lt_of_le (by positivity) hK1
    have hrmid2_pos : 0 < r_mid2 := hrmid1_pos.trans hmid12
    have hrout_pos : 0 < r_out := lt_of_lt_of_le (by positivity) hK2
    let s_in : ℝ := Real.log r_in
    let s_mid1 : ℝ := Real.log r_mid1
    let s_mid2 : ℝ := Real.log r_mid2
    let s_out : ℝ := Real.log r_out
    have hs1 : s_in + T_tot ≤ s_mid1 := by
      have := Real.log_le_log (by positivity) hK1
      rwa [Real.log_mul hrin_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hs12 : s_mid1 < s_mid2 := Real.log_lt_log hrmid1_pos hmid12
    have hs2 : s_mid2 + T_tot ≤ s_out := by
      have := Real.log_le_log (by positivity) hK2
      rwa [Real.log_mul hrmid2_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    -- Every point of `Ico 0 (2π) ×ˢ Ioo s_in s_out` lands in `(fun z => (a.tree.main i, τ z)) '' annulus c r`!
    have hcyl_in_ann : ∀ q ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo s_in s_out,
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
          (fun z => (a.tree.main i, τ z)) '' annulus c r := by
      intro q hq
      let w : ℂ := Complex.exp ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)
      have hwnorm : ‖w‖ = Real.exp q.2 := by
        simp only [w, Complex.norm_eq_abs, Complex.abs_exp, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_self, add_zero]
      have hw1 : r_in < ‖w‖ := by rw [hwnorm, ← Real.exp_log hrin_pos]; exact Real.exp_lt_exp.2 hq.2.1
      have hw2 : ‖w‖ < r_out := by rw [hwnorm, ← Real.exp_log hrout_pos]; exact Real.exp_lt_exp.2 hq.2.2
      obtain ⟨z, hz1, hz2, hψz⟩ := hsurj w hw1 hw2
      have hzr : z ∈ annulus c r := hsub_am ⟨hz1, hz2⟩
      refine ⟨z, hzr, Prod.ext rfl ?_⟩
      have hZ_eq : Z (τ z) = Z (((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) := by
        change ψ z = (a.tree.mainEquiv i ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2))).coord
        rw [(a.tree.mainEquiv i).apply_symm_apply, AN.Cylinder.coord_mk, hψz]
      have hinj := (a.tree.cylinder_main_bijective i).1
      have hx := @hinj ⟨τ z, hτ_ne z hzr⟩
        ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)) (AN.Cylinder.coord_injective hZ_eq)
      exact congrArg Subtype.val hx
    -- Consequently BOTH Floer energy AND Morse variation on `Ico 0 (2π) ×ˢ Ioo s_in s_out` are `≤ ENNReal.ofReal δ_E`!
    have hact_split := floerActivityOn_main_subset a i (S := (fun z => (a.tree.main i, τ z)) '' annulus c r)
      (by rintro _ ⟨_, _, rfl⟩; rfl)
    have hQ_sup : Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo s_in s_out ⊆
        {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
            (fun z => (a.tree.main i, τ z)) '' annulus c r} := fun q hq => ⟨hq.1, hcyl_in_ann q hq⟩
    have hFE_in_le : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo s_in s_out,
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
          (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤
        ENNReal.ofReal δ_E := by
      refine (MeasureTheory.lintegral_mono_set hQ_sup).trans ?_
      exact (le_self_add.trans hact_split.symm.le).trans hE_r
    have hMV_in_le : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo s_in s_out,
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) ≤
        ENNReal.ofReal δ_E := by
      refine (MeasureTheory.lintegral_mono_set hQ_sup).trans ?_
      exact (le_add_self.trans hact_split.symm.le).trans hE_r
    -- Evaluate the 2D Morse variation integral over `Ico 0 (2π) ×ˢ Ioo a' b'` as `ENNReal.ofReal (∫ s in a'..b', morseVelocityNorm)`!
    have hmv_rect_eq : ∀ a' b' : ℝ, a' ≤ b' →
        (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a' b',
          ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) =
        ENNReal.ofReal (∫ s in a'..b', morseVelocityNorm (a.line.line i) s) := by
      intro a' b' hab'
      have hcont_mv : Continuous (fun s : ℝ => morseVelocityNorm (a.line.line i) s) := by
        unfold morseVelocityNorm
        refine continuous_finset_sum _ fun j _ => ?_
        unfold AN.FloerSimplex.velocity
        exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_apply j).comp (a.line.smooth i).continuous)))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.lintegral_prod _ (by
          exact (ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul
            (hcont_mv.comp continuous_snd)).measurable).aemeasurable)]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      have hpull : ∀ s : ℝ, ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) s) =
          ENNReal.ofReal (morseVelocityNorm (a.line.line i) s) := fun s => by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]
      have hm_mv : Measurable (fun s : ℝ =>
          ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) s)) :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul hcont_mv)).measurable
      rw [mul_comm, ← MeasureTheory.lintegral_const_mul _ hm_mv]
      simp_rw [hpull]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_mv.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
        (Filter.Eventually.of_forall fun s => morseVelocityNorm_nonneg (a.line.line i) s),
        intervalIntegral.integral_of_le hab',
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsin_lt_sout : s_in + T_M < s_out - T_M := by
      have hsum_nn : 0 ≤ ∑ v : Fin (n + 1), T_v v := Finset.sum_nonneg fun v _ => (hTv_pos v).le
      dsimp only [T_tot] at hs1 hs2
      linarith only [hs1, hs12, hs2, hTM_pos, hsum_nn]
    have hmv_le_quarter : ∫ s in s_in..s_out, morseVelocityNorm (a.line.line i) s ≤ 1 / 4 := by
      have h1 := hmv_rect_eq s_in s_out (by linarith only [hsin_lt_sout, hTM_pos])
      rw [h1] at hMV_in_le
      have h2 := (ENNReal.ofReal_le_ofReal_iff hδE_pos.le).1 hMV_in_le
      exact h2.trans hδE_le_quarter
    have hℓ_orig : IsRescaledMorsePath 1 (a.line.line i) :=
      ⟨zero_le_one, le_rfl, a.line.smooth i, fun s j => by simpa only [one_mul] using a.line.flow i s j⟩
    obtain ⟨v, hv_close, hv_int⟩ := hmv_gap hℓ_orig hsin_lt_sout hmv_le_quarter
    -- Apply `hbr_est v` on `(a₁, b₁) := (s_in + T_M, s_out - T_M)`!
    let a₁ : ℝ := s_in + T_M
    let b₁ : ℝ := s_out - T_M
    have ha1_lt_b1 : a₁ + T_v v < b₁ - T_v v := by
      have h1 := hTv_le v
      dsimp only [a₁, b₁]
      linarith only [hs1, hs12, hs2, h1]
    have hℓ_in_W : ∀ s ∈ Set.Ioo a₁ b₁, a.line.line i s ∈ W_v v := fun s hs =>
      hηv_sub v _ fun j => (hv_close s ⟨hs.1.le, hs.2.le⟩ j).trans_le (hεM_le_η v)
    have hE_a1b1_le : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a₁ b₁,
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
          (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤
        ENNReal.ofReal (δ_v v) := by
      have hsub : Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a₁ b₁ ⊆
          Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo s_in s_out :=
        Set.prod_mono Set.Subset.rfl fun s hs =>
          ⟨by dsimp only [a₁] at hs; linarith only [hs.1, hTM_pos],
           by dsimp only [b₁] at hs; linarith only [hs.2, hTM_pos]⟩
      exact (MeasureTheory.lintegral_mono_set hsub).trans (hFE_in_le.trans (ENNReal.ofReal_le_ofReal (hδE_le_v v)))
    have hmv_inner_le : ∫ s in (a₁ + T_v v)..(b₁ - T_v v), morseVelocityNorm (a.line.line i) s ≤
        2 * (n : ℝ) * ε_M := by
      have hcont_mv : Continuous (fun s : ℝ => morseVelocityNorm (a.line.line i) s) := by
        unfold morseVelocityNorm
        refine continuous_finset_sum _ fun j _ => ?_
        unfold AN.FloerSimplex.velocity
        exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_apply j).comp (a.line.smooth i).continuous)))
      have hle_big : ∫ s in (a₁ + T_v v)..(b₁ - T_v v), morseVelocityNorm (a.line.line i) s ≤
          ∫ s in a₁..b₁, morseVelocityNorm (a.line.line i) s := by
        rw [intervalIntegral.integral_of_le ha1_lt_b1.le,
          intervalIntegral.integral_of_le (by linarith only [ha1_lt_b1, hTv_pos v])]
        exact MeasureTheory.setIntegral_mono_set (hcont_mv.integrableOn_Ioc)
          (Filter.Eventually.of_forall fun s => morseVelocityNorm_nonneg (a.line.line i) s)
          (Filter.Eventually.of_forall fun s hs => ⟨by linarith only [hs.1, hTv_pos v], by linarith only [hs.2, hTv_pos v]⟩)
      exact hle_big.trans hv_int
    have hFE_inner_le : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a₁ + T_v v) (b₁ - T_v v),
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
          (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤
        ENNReal.ofReal (ε / 2) := by
      have hu_eq_fun : (fun w : ℂ => a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)) = uC :=
        funext fun w => (hprops w).2.2.2.symm
      refine hbr_est v a₁ b₁ (a.line.line i) (a.tree.mainCylinderMap a.building.map i) hℓ_in_W hℓ_orig
        (by rw [hu_eq_fun]; exact ⟨huC_res.1.mono (Set.subset_univ _), fun w _ => huC_res.2 w trivial⟩)
        hE_a1b1_le (hmv_inner_le.trans (h2nεM_le.trans ((min_le_right _ _).trans (Finset.inf'_le δ_m (Finset.mem_univ v)))))
        ha1_lt_b1
    have hMV_inner_le : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a₁ + T_v v) (b₁ - T_v v),
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) ≤
        ENNReal.ofReal (ε / 2) := by
      rw [hmv_rect_eq (a₁ + T_v v) (b₁ - T_v v) ha1_lt_b1.le]
      exact ENNReal.ofReal_le_ofReal (hmv_inner_le.trans (h2nεM_le.trans (min_le_left _ _)))
    -- Finally, `(fun z => (a.tree.main i, τ z)) '' {R₁ < ‖z‖ < R₂}` lands inside `Ico 0 (2π) ×ˢ Ioo (a₁ + T_v v) (b₁ - T_v v)`!
    rw [floerActivityOn_main_subset a i (by rintro _ ⟨_, _, rfl⟩; rfl)]
    have hQ_sub : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
          (fun z => (a.tree.main i, τ z)) '' {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}} ⊆
        Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a₁ + T_v v) (b₁ - T_v v) := by
      rintro q ⟨hq1, z, ⟨hz1, hz2⟩, heq⟩
      refine ⟨hq1, ?_, ?_⟩
      · have hτz : τ z = ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 := congrArg Prod.snd heq
        have hψn : ‖ψ z‖ = Real.exp q.2 := by
          show ‖(a.tree.cylinder i (a.tree.main i) (τ z)).coord‖ = Real.exp q.2
          rw [hτz]
          change ‖(a.tree.mainEquiv i ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2))).coord‖ = _
          rw [(a.tree.mainEquiv i).apply_symm_apply, AN.Cylinder.norm_coord]
        have hcm := hcont z hz1 hz2
        have hgt : s_mid1 < q.2 := by
          rw [← Real.exp_lt_exp, Real.exp_log hrmid1_pos, ← hψn]; exact hcm.1
        have h1 := hTv_le v
        dsimp only [a₁]; linarith only [hgt, hs1, h1]
      · have hτz : τ z = ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 := congrArg Prod.snd heq
        have hψn : ‖ψ z‖ = Real.exp q.2 := by
          show ‖(a.tree.cylinder i (a.tree.main i) (τ z)).coord‖ = Real.exp q.2
          rw [hτz]
          change ‖(a.tree.mainEquiv i ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2))).coord‖ = _
          rw [(a.tree.mainEquiv i).apply_symm_apply, AN.Cylinder.norm_coord]
        have hcm := hcont z hz1 hz2
        have hlt : q.2 < s_mid2 := by
          rw [← Real.exp_lt_exp, Real.exp_log hrmid2_pos, ← hψn]; exact hcm.2
        have h1 := hTv_le v
        dsimp only [b₁]; linarith only [hlt, hs2, h1]
    calc (∫⁻ q in _, _) + (∫⁻ q in _, _)
        ≤ (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a₁ + T_v v) (b₁ - T_v v), _) +
          (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a₁ + T_v v) (b₁ - T_v v), _) :=
          add_le_add (MeasureTheory.lintegral_mono_set hQ_sub) (MeasureTheory.lintegral_mono_set hQ_sub)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hFE_inner_le hMV_inner_le
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  -- Finish for both `c = 0` (monotone exhaustion) and `c > 0` (directly)!
  rcases hc.eq_or_lt with rfl | hc_pos
  · let S_m : ℕ → Set a.tree.Preimage := fun m =>
      (fun z => (a.tree.main i, τ z)) '' {z : ℂ | ρ / ((m : ℝ) + 2) < ‖z‖ ∧ ‖z‖ < ρ}
    have hS_mono : Monotone S_m := by
      intro a₁ b₁ hab
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨z, ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hρ.le (by positivity)
        (add_le_add_right (Nat.cast_le.2 hab) _)) hz1, hz2⟩, rfl⟩
    have hS_union : (fun z => (a.tree.main i, τ z)) '' annulus 0 ρ = ⋃ m : ℕ, S_m m := by
      ext p; simp only [Set.mem_image, Set.mem_iUnion, S_m, mem_annulus, zero_div]
      constructor
      · rintro ⟨z, ⟨hz0, hzρ⟩, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (ρ / ‖z‖)
        refine ⟨m, z, ⟨?_, hzρ⟩, rfl⟩
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hz0] at hm; nlinarith only [hm, hz0]
      · rintro ⟨m, z, ⟨hm, hzρ⟩, rfl⟩
        exact ⟨z, ⟨lt_trans (div_pos hρ (by positivity)) hm, hzρ⟩, rfl⟩
    rw [hS_union]
    refine floerActivityOn_main_iUnion_le a i hS_mono (fun m _ hp => by rcases hp with ⟨_, _, rfl⟩; rfl) fun m => ?_
    have ham_pos : 0 < (ρ / ((m : ℝ) + 2)) / (2 * C_buf) := by positivity
    have hR12 : ρ / ((m : ℝ) + 2) < ρ := div_lt_self hρ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hbuf1 : ((ρ / ((m : ℝ) + 2)) / (2 * C_buf)) * C_buf < ρ / ((m : ℝ) + 2) := by
      have h1 : ((ρ / ((m : ℝ) + 2)) / (2 * C_buf)) * C_buf = (ρ / ((m : ℝ) + 2)) / 2 := by
        field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      rw [h1]; exact half_lt_self (by positivity)
    have hbuf2 : ρ * C_buf < r := by
      have h1 : (1 / (2 * C_buf)) * r * C_buf = r / 2 := by
        field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      have h2 : ρ * C_buf ≤ (1 / (2 * C_buf)) * r * C_buf :=
        mul_le_mul_of_nonneg_right hρκ (by linarith only [hCbuf_gt])
      linarith only [h1, h2, hr]
    exact hsub_bound _ (ρ / ((m : ℝ) + 2)) ρ ham_pos (by rw [zero_div]; exact ham_pos.le) hR12 hbuf1 hbuf2
  · have hbuf2 : ρ * C_buf < r := by
      have h1 : (1 / (2 * C_buf)) * r * C_buf = r / 2 := by
        field_simp [(by linarith only [hCbuf_gt] : C_buf ≠ 0)]; ring
      have h2 : ρ * C_buf ≤ (1 / (2 * C_buf)) * r * C_buf :=
        mul_le_mul_of_nonneg_right hρκ (by linarith only [hCbuf_gt])
      linarith only [h1, h2, hr]
    have hbuf1 : (c / r) * C_buf < c / ρ := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hr hρ]
      nlinarith only [hbuf2, hc_pos]
    exact hsub_bound (c / r) (c / ρ) ρ (div_pos hc_pos hr) le_rfl hcρ_lt hbuf1 hbuf2

end PieceActivityBounds

section MainQuantization

open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM

/-- Every marked section `P.F.mark m b` lies in `NodalSmooth P` (since `P.F.proj ∘ P.F.mark m = id`,
so `mfderiv P.F.proj (P.F.mark m b)` has a right inverse and is therefore surjective). -/
private lemma mark_mem_nodalSmooth {g m : ℕ} (P : CurvePatch g m) (i : Fin m) (b : P.B) :
    P.F.mark i b ∈ NodalSmooth P := by
  by_contra hnot
  have hproj : P.F.proj (P.F.mark i b) = b := P.F.mark_section i b
  obtain ⟨z₁, z₂, hne, hiff⟩ := (P.geom.norm b).two_lifts ⟨P.F.mark i b, hproj⟩ hnot
  have h1 : (P.obj b).val.curve.ν ((P.norm b).symm z₁) = (P.obj b).val.mark i := by
    apply (P.realise b).injective
    rw [P.descent, (P.norm b).apply_symm_apply, (hiff z₁).mpr (Or.inl rfl)]
    exact Subtype.ext (P.mark b i).symm
  have h2 : (P.obj b).val.curve.ν ((P.norm b).symm z₂) = (P.obj b).val.mark i := by
    apply (P.realise b).injective
    rw [P.descent, (P.norm b).apply_symm_apply, (hiff z₂).mpr (Or.inr rfl)]
    exact Subtype.ext (P.mark b i).symm
  exact (P.obj b).val.legal.2 i ⟨(P.norm b).symm z₁, (P.norm b).symm z₂,
    fun h => hne ((P.norm b).symm.injective h), h1, h2⟩

/-- Every point of the total space of a genus-0 `(2 + r)`-marked patch has a basis of neighbourhoods
whose intersection with each nearby fibre is covered, up to finitely many points, by two annular
charts landing inside `O` and avoiding the two endpoint sections `mark 0` and `mark 1`. -/
theorem local_pieces_avoiding_ends {r_aux : ℕ} (P : CurvePatch 0 (2 + r_aux))
    (hP : CurvePatchHolomorphic P) (hsr : stableRange 0 (2 + r_aux))
    (y0 : P.T) (O : Set P.T) (hO : IsOpen O) (hy0 : y0 ∈ O) :
    let m₀ : Fin (2 + r_aux) := ⟨0, by omega⟩
    let m₁ : Fin (2 + r_aux) := ⟨1, by omega⟩
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∃ N : Set P.T, IsOpen N ∧ y0 ∈ N ∧
      ∀ y ∈ N, ∃ (Q : Bool → Piece P O (P.F.proj y) r) (F : Set P.T), F.Finite ∧
        (∀ i : Bool, ∀ z ∈ annulus (Q i).c r,
          (Q i).Ψ z ≠ P.F.mark m₀ (P.F.proj y) ∧ (Q i).Ψ z ≠ P.F.mark m₁ (P.F.proj y)) ∧
        ∀ y' ∈ N, P.F.proj y' = P.F.proj y → y' ∈ F ∨
          ∃ i, ∃ z ∈ annulus (Q i).c ρ, (Q i).Ψ z = y' := by
  classical
  haveI : T2Space P.T := P.geom.total_hausdorff
  intro m₀ m₁
  have hm01 : m₀ ≠ m₁ := by intro h; have := congrArg Fin.val h; norm_num at this
  have hcont_m : ∀ i : Fin (2 + r_aux), Continuous (fun y : P.T => P.F.mark i (P.F.proj y)) := fun i =>
    (P.sections i).continuous.comp P.F.proj_continuous
  have hisOpen_avoid : ∀ i : Fin (2 + r_aux), IsOpen {y : P.T | y ≠ P.F.mark i (P.F.proj y)} := fun i =>
    isOpen_ne_fun continuous_id (hcont_m i)
  have hmark_ne : ∀ b : P.B, P.F.mark m₀ b ≠ P.F.mark m₁ b := fun b heq => by
    rw [← P.mark b m₀, ← P.mark b m₁] at heq
    have h1 := (P.realise b).injective (Subtype.ext heq)
    exact hm01 ((P.obj b).val.legal.1 h1)
  by_cases havoid : y0 ≠ P.F.mark m₀ (P.F.proj y0) ∧ y0 ≠ P.F.mark m₁ (P.F.proj y0)
  · -- `y0` is not on either endpoint section: shrink `O` to avoid both sections and call `local_pieces`!
    let O' : Set P.T := O ∩ ({y | y ≠ P.F.mark m₀ (P.F.proj y)} ∩ {y | y ≠ P.F.mark m₁ (P.F.proj y)})
    have hO'_open : IsOpen O' := hO.inter ((hisOpen_avoid m₀).inter (hisOpen_avoid m₁))
    have hy0' : y0 ∈ O' := ⟨hy0, havoid.1, havoid.2⟩
    obtain ⟨r, hr, hpieces⟩ := local_pieces P hP hsr y0 O' hO'_open hy0'
    refine ⟨r, hr, fun ρ hρ hρr => ?_⟩
    obtain ⟨N, hNo, hy0N, hN⟩ := hpieces ρ hρ hρr
    refine ⟨N, hNo, hy0N, fun y hy => ?_⟩
    obtain ⟨Q, F, hF, hcov⟩ := hN y hy
    let Q' : Bool → Piece P O (P.F.proj y) r := fun i =>
      { c := (Q i).c
        c_nonneg := (Q i).c_nonneg
        Ψ := (Q i).Ψ
        smooth := (Q i).smooth
        inj := (Q i).inj
        mem := fun z hz => ⟨((Q i).mem z hz).1, ((Q i).mem z hz).2.1, ((Q i).mem z hz).2.2.1⟩ }
    refine ⟨Q', F, hF, fun i z hz => ?_, hcov⟩
    have hm : (Q i).Ψ z ≠ P.F.mark m₀ (P.F.proj ((Q i).Ψ z)) ∧
        (Q i).Ψ z ≠ P.F.mark m₁ (P.F.proj ((Q i).Ψ z)) := ((Q i).mem z hz).2.2.2
    rw [((Q i).mem z hz).1] at hm
    exact hm
  · -- `y0` lies on one of the two endpoint sections `m_a` (`m_a ∈ {m₀, m₁}`), hence `y0 ∈ NodalSmooth P`!
    have hcases : ∃ m_a m_b : Fin (2 + r_aux),
        ({m_a, m_b} : Set (Fin (2 + r_aux))) = {m₀, m₁} ∧ m_a ≠ m_b ∧ y0 = P.F.mark m_a (P.F.proj y0) := by
      by_cases h0 : y0 = P.F.mark m₀ (P.F.proj y0)
      · exact ⟨m₀, m₁, rfl, hm01, h0⟩
      · have h1 : y0 = P.F.mark m₁ (P.F.proj y0) := by tauto
        exact ⟨m₁, m₀, Set.pair_comm m₁ m₀, hm01.symm, h1⟩
    obtain ⟨m_a, m_b, hpair_eq, hne_ab, hy0_eq⟩ := hcases
    have hsm : y0 ∈ NodalSmooth P := hy0_eq ▸ mark_mem_nodalSmooth P m_a (P.F.proj y0)
    have hy0_neb : y0 ≠ P.F.mark m_b (P.F.proj y0) := by
      set b₀ := P.F.proj y0
      rw [hy0_eq]; intro heq
      rw [← P.mark b₀ m_a, ← P.mark b₀ m_b] at heq
      exact hne_ab ((P.obj b₀).val.legal.1 ((P.realise b₀).injective (Subtype.ext heq)))
    let O' : Set P.T := O ∩ {y | y ≠ P.F.mark m_b (P.F.proj y)}
    have hO'_open : IsOpen O' := hO.inter (hisOpen_avoid m_b)
    have hy0' : y0 ∈ O' := ⟨hy0, hy0_neb⟩
    obtain ⟨Φ, τ, V, B0, r0, hr0, hVo, hyV, hB0o, hbB0, hτc, hτ0, hΦc, hΦ0, hinv, hfam⟩ :=
      exists_smooth_coords P y0 hsm
    have h1 : ∀ᶠ q : P.B × ℂ in 𝓝 (P.F.proj y0, 0), Φ q.1 q.2 ∈ O' :=
      hΦc.preimage_mem_nhds (hO'_open.mem_nhds (show Φ (P.F.proj y0) 0 ∈ O' by rwa [hΦ0]))
    rw [nhds_prod_eq] at h1
    obtain ⟨pb, hpb, pt, hpt, hprod⟩ := eventually_prod_iff.1 h1
    obtain ⟨r1, hr1, hr1t⟩ := Metric.eventually_nhds_iff.1 hpt
    obtain ⟨B1, hB1, hB1o, hbB1⟩ := eventually_nhds_iff.1 hpb
    let r : ℝ := min r0 r1 / 2
    have hr : 0 < r := half_pos (lt_min hr0 hr1)
    -- Shrink base neighbourhood `B2 ⊆ B0 ∩ B1` so `P.F.mark m_a b ∈ V` and `‖τ (P.F.mark m_a b)‖ < r`!
    have hcb_cont : ContinuousAt (fun b : P.B => τ (P.F.mark m_a b)) (P.F.proj y0) := by
      have h1' : ContinuousAt τ (P.F.mark m_a (P.F.proj y0)) := hy0_eq ▸ hτc
      exact h1'.comp (P.sections m_a).continuous.continuousAt
    have hcb_0 : τ (P.F.mark m_a (P.F.proj y0)) = 0 := by rw [← hy0_eq]; exact hτ0
    have hB2_ev : ∀ᶠ b in 𝓝 (P.F.proj y0), (b ∈ B0 ∧ b ∈ B1) ∧ (P.F.mark m_a b ∈ V ∧ ‖τ (P.F.mark m_a b)‖ < r) := by
      refine Filter.inter_mem (Filter.inter_mem (hB0o.mem_nhds hbB0) (hB1o.mem_nhds hbB1)) ?_
      refine Filter.inter_mem
        ((P.sections m_a).continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hy0_eq ▸ hyV))) ?_
      have hmem := hcb_cont.preimage_mem_nhds (by rw [hcb_0]; exact Metric.ball_mem_nhds (0 : ℂ) hr)
      filter_upwards [hmem] with b hb
      simpa [Metric.mem_ball, dist_zero_right] using hb
    obtain ⟨B2, hB2_sub, hB2o, hbB2⟩ := eventually_nhds_iff.1 hB2_ev
    refine ⟨r, hr, fun ρ hρ hρr => ?_⟩
    -- Open neighbourhood `N`: `y' ∈ V`, `P.F.proj y' ∈ B2`, and `‖τ y' - τ (P.F.mark m_a (P.F.proj y'))‖ < ρ`!
    set N : Set P.T := interior (V ∩ {y' | ‖τ y' - τ (P.F.mark m_a (P.F.proj y'))‖ < ρ} ∩ P.F.proj ⁻¹' B2) with hN
    have hy0N : y0 ∈ N := by
      rw [hN, mem_interior_iff_mem_nhds]
      refine inter_mem (inter_mem (hVo.mem_nhds hyV) ?_) (P.F.proj_continuous.continuousAt.preimage_mem_nhds (hB2o.mem_nhds hbB2))
      have hdiff_c : ContinuousAt (fun y' : P.T => τ y' - τ (P.F.mark m_a (P.F.proj y'))) y0 :=
        hτc.sub (hcb_cont.comp P.F.proj_continuous.continuousAt)
      have hdiff_0 : τ y0 - τ (P.F.mark m_a (P.F.proj y0)) = 0 := by rw [hτ0, hcb_0, sub_self]
      have hmem := hdiff_c.preimage_mem_nhds (by rw [hdiff_0]; exact Metric.ball_mem_nhds (0 : ℂ) hρ)
      filter_upwards [hmem] with y' hy'
      simpa [Metric.mem_ball, dist_zero_right] using hy'
    refine ⟨N, isOpen_interior, hy0N, fun y hy => ?_⟩
    have hyB2 := hB2_sub (P.F.proj y) (interior_subset hy).2
    set b := P.F.proj y
    set c_b : ℂ := τ (P.F.mark m_a b)
    have hcb_norm : ‖c_b‖ < r := hyB2.2.2
    have hshift_in_r0 : ∀ z ∈ annulus 0 r, z + c_b ∈ Metric.ball (0 : ℂ) r0 := fun z hz => by
      rw [mem_ball_zero_iff]
      calc ‖z + c_b‖ ≤ ‖z‖ + ‖c_b‖ := norm_add_le z c_b
        _ < r + r := add_lt_add hz.2 hcb_norm
        _ = min r0 r1 := add_halves _
        _ ≤ r0 := min_le_left _ _
    have hshift_in_r1 : ∀ z ∈ annulus 0 r, z + c_b ∈ Metric.ball (0 : ℂ) r1 := fun z hz => by
      rw [mem_ball_zero_iff]
      calc ‖z + c_b‖ ≤ ‖z‖ + ‖c_b‖ := norm_add_le z c_b
        _ < r + r := add_lt_add hz.2 hcb_norm
        _ = min r0 r1 := add_halves _
        _ ≤ r1 := min_le_right _ _
    obtain ⟨hf1, hf2, hf3⟩ := hfam b hyB2.1.1
    have hO'_img : ∀ z ∈ annulus 0 r, Φ b (z + c_b) ∈ O' := fun z hz =>
      hprod (hB1 b hyB2.1.2) (hr1t (by simpa [Metric.mem_ball, dist_zero_right] using hshift_in_r1 z hz))
    have hcb_in_r0 : c_b ∈ Metric.ball (0 : ℂ) r0 := by
      rw [mem_ball_zero_iff]
      calc ‖c_b‖ < r := hcb_norm
        _ ≤ r0 := (half_le_self (lt_min hr0 hr1).le).trans (min_le_left _ _)
    have hΦ_cb : Φ b c_b = P.F.mark m_a b := by
      have hproj_ma : P.F.proj (P.F.mark m_a b) = b := by
        have h1' := (P.realise b ((P.obj b).val.mark m_a)).property
        change P.F.proj (P.realise b ((P.obj b).val.mark m_a)).val = b at h1'
        rwa [P.mark b m_a] at h1'
      have := hinv (P.F.mark m_a b) hyB2.2.1
      rwa [hproj_ma] at this
    let Q : Piece P O b r :=
      { c := 0
        c_nonneg := le_rfl
        Ψ := fun z => Φ b (z + c_b)
        smooth := hf2.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun z hz => hshift_in_r0 z hz)
        inj := fun z₁ hz₁ z₂ hz₂ heq => add_right_cancel (hf3 (hshift_in_r0 z₁ hz₁) (hshift_in_r0 z₂ hz₂) heq)
        mem := fun z hz => ⟨(hf1 _ (hshift_in_r0 z hz)).1, (hf1 _ (hshift_in_r0 z hz)).2, (hO'_img z hz).1⟩ }
    refine ⟨fun _ => Q, {P.F.mark m_a b}, Set.finite_singleton _, fun _ z hz => ?_, fun y' hy' hyy => ?_⟩
    · have hne_a : Φ b (z + c_b) ≠ P.F.mark m_a b := by
        intro heq
        rw [← hΦ_cb] at heq
        have hz0 : z + c_b = c_b := hf3 (hshift_in_r0 z hz) hcb_in_r0 heq
        have hz_eq : z = 0 := by linear_combination hz0
        have hpos : 0 < ‖z‖ := by have := hz.1; rwa [zero_div] at this
        rw [hz_eq, norm_zero] at hpos; exact lt_irrefl _ hpos
      have hne_b : Φ b (z + c_b) ≠ P.F.mark m_b b := by
        have h1' := (hO'_img z hz).2
        change Φ b (z + c_b) ≠ P.F.mark m_b (P.F.proj (Φ b (z + c_b))) at h1'
        rw [(hf1 _ (hshift_in_r0 z hz)).1] at h1'
        exact h1'
      have hm0_in : m₀ ∈ ({m_a, m_b} : Set (Fin (2 + r_aux))) := hpair_eq ▸ Set.mem_insert m₀ {m₁}
      have hm1_in : m₁ ∈ ({m_a, m_b} : Set (Fin (2 + r_aux))) := hpair_eq ▸ Set.mem_insert_of_mem m₀ (Set.mem_singleton m₁)
      constructor
      · rcases hm0_in with rfl | rfl; exact hne_a; exact hne_b
      · rcases hm1_in with rfl | rfl; exact hne_a; exact hne_b
    · have h3 := interior_subset hy'
      have h4 : Φ b (τ y') = y' := by rw [← hyy]; exact hinv y' h3.1.1
      by_cases h5 : τ y' - c_b = 0
      · left
        rw [Set.mem_singleton_iff, ← hΦ_cb, ← h4, sub_eq_zero.1 h5]
      · right
        refine ⟨true, τ y' - c_b, mem_annulus.2 ⟨?_, ?_⟩, ?_⟩
        · show (0 : ℝ) / ρ < ‖τ y' - c_b‖; rw [zero_div]; exact norm_pos_iff.2 h5
        · have hlt := h3.1.2
          change ‖τ y' - τ (P.F.mark m_a (P.F.proj y'))‖ < ρ at hlt
          rwa [hyy] at hlt
        · show Φ b ((τ y' - c_b) + c_b) = y'
          rw [sub_add_cancel, h4]

/-- **Main Activity Quantization Theorem**: there exists a uniform positive quantum `h > 0`
(independent of the marked sequence `S` and concentration point `q`) such that for any
`S : FloerMarkedSeq D x` and `q : DM.PointedClasses 0 (2 + S.r)`, either `concentration S q = 0`
or `ENNReal.ofReal h ≤ concentration S q`. -/
theorem exists_activity_quantum {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hCF : GW.ContinuousFibres D.curves)
    (hLF : FloerLocalFacts σ) (x : ℕ → FloerModuli σ γm γp) :
    ∃ h : ℝ, 0 < h ∧ ActivityQuantized D σ γm γp x h := by
  classical
  -- Equip `X` with the compatible metric induced from `D.metric` (whose topology is defeq to `[TopologicalSpace X]`)!
  letI : MetricSpace X := metricSpaceOfGraphMetric D
  obtain ⟨δ_bub, hδbub_pos, hbub_est⟩ := bubble_piece_energy_small (M := M) σ hLF
  obtain ⟨δ_w0, hδw0_pos, hw0_est⟩ := main_piece_activity_winding_zero (M := M) σ hLF
  obtain ⟨δ_wne, hδwne_pos, hwne_est⟩ := main_piece_activity_winding_ne_zero (M := M) σ hLF
  let δ : ℝ := min δ_bub (min δ_w0 δ_wne)
  have hδ_pos : 0 < δ := lt_min hδbub_pos (lt_min hδw0_pos hδwne_pos)
  refine ⟨δ, hδ_pos, fun S q => ?_⟩
  by_cases hlt : concentration S q < ENNReal.ofReal δ
  swap
  · exact Or.inr (not_lt.1 hlt)
  left
  obtain ⟨δ0, hδ0⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hδ0p, hlim⟩ := iInf_lt_iff.1 hδ0
  have hfreq : ∃ᶠ k in atTop, ballActivity S q δ0 k < ENNReal.ofReal δ :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlim
  obtain ⟨φ, hφ, hφE⟩ := extraction_of_frequently_atTop hfreq
  suffices key : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
      ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ k, ballActivity S q ρ' (φ k) ≤ ε by
    by_contra hne
    obtain ⟨ε, hε0, hε⟩ := exists_between (pos_iff_ne_zero.2 hne)
    obtain ⟨ρ', hρ', h⟩ := key ε hε0 (ne_top_of_lt hε)
    have h1 : concentration S q ≤ ε := by
      refine iInf₂_le_of_le ρ' hρ' ?_
      exact liminf_le_of_frequently_le (frequently_atTop.2 fun N => ⟨φ N, hφ.id_le N, h N⟩)
        (by isBoundedDefault)
    exact absurd (h1.trans_lt hε) (lt_irrefl _)
  intro ε hε0 hεt
  haveI := M.compact
  haveI := M.hausdorff
  letI := D.curves.points 0 (2 + S.r)
  letI := D.curves.curves 0 (2 + S.r)
  have hsr : stableRange 0 (2 + S.r) := by
    have hr_pos : 0 < S.r := S.r_pos
    unfold stableRange; omega
  obtain ⟨x0, hx0⟩ : ∃ x0 : StableClasses 0 (2 + S.r),
      UniversalCurve.coarseProjQuot (markedRelation 0 (2 + S.r)) q = x0 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : CurvePatch 0 (2 + S.r), A 0 (2 + S.r) hsr x0 = P := ⟨_, rfl⟩
  have hPh : CurvePatchHolomorphic P := hPdef ▸ hData.holomorphic S.r hsr x0
  obtain ⟨-, -, -, -, -, hpatch, -, -⟩ := hData.atlas S.r hsr
  have hp := hpatch x0
  rw [hPdef] at hp
  obtain ⟨⟨b0, hb0⟩, -, -, htc, hto, -, -⟩ := hp
  haveI : T2Space P.T := P.geom.total_hausdorff
  obtain ⟨y0, hy0⟩ : ∃ y0 : P.T, P.total y0 = q := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep q
    have h1 : DMcoarsePoint (markedRelation 0 (2 + S.r)) (P.obj b0) =
        DMcoarsePoint (markedRelation 0 (2 + S.r)) A' := by
      have h2 : DMcoarsePoint (markedRelation 0 (2 + S.r)) A' = x0 := by
        rw [← hx0, ← hA']; rfl
      rw [h2]; exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, ?_⟩
    rw [Basic.total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + S.r)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  obtain ⟨O, hOdef⟩ : ∃ O : Set P.T, P.total ⁻¹' Metric.ball q δ0 = O := ⟨_, rfl⟩
  have hOo : IsOpen O := hOdef ▸ Metric.isOpen_ball.preimage htc
  have hy0O : y0 ∈ O := by rw [← hOdef, Set.mem_preimage, hy0]; exact Metric.mem_ball_self hδ0p
  obtain ⟨r, hr, hpieces⟩ := local_pieces_avoiding_ends P hPh hsr y0 O hOo hy0O
  letI := Fintype.ofFinite P.G
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε0.ne' hεt
  let M_cnt : ℝ := (2 * Fintype.card P.G : ℕ) + 1
  have hM_pos : 0 < M_cnt := by positivity
  let ε_p : ℝ := ε.toReal / M_cnt
  have hεp_pos : 0 < ε_p := div_pos hεr hM_pos
  obtain ⟨κ_bub, hκbub_pos, hκbub_lt, hbub_k⟩ := hbub_est hεp_pos
  obtain ⟨κ_w0, hκw0_pos, hκw0_lt, hw0_k⟩ := hw0_est hεp_pos
  obtain ⟨κ_wne, hκwne_pos, hκwne_lt, hwne_k⟩ := hwne_est hεp_pos
  let κ : ℝ := min κ_bub (min κ_w0 κ_wne)
  have hκ_pos : 0 < κ := lt_min hκbub_pos (lt_min hκw0_pos hκwne_pos)
  have hκ_lt : κ < 1 := lt_of_le_of_lt (min_le_left _ _) hκbub_lt
  let ρ : ℝ := κ * r
  have hρ0 : 0 < ρ := mul_pos hκ_pos hr
  have hρr : ρ ≤ r := by dsimp only [ρ]; nlinarith only [hr, hκ_lt]
  obtain ⟨N, hNo, hy0N, hN⟩ := hpieces ρ hρ0 hρr
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 (hto N hNo) q ⟨y0, hy0N, hy0⟩
  refine ⟨ρ', hρ', fun k => ?_⟩
  set a' := (S.rep (φ k)).1.2 with ha'
  set L : FloerAuxMarks a'.tree S.r := S.L (φ k) with hL
  set Bk : Set a'.tree.Preimage := {p | dist (L.point p) q < ρ'} with hBk
  have hgoal : ballActivity S q ρ' (φ k) = floerActivityOn σ a'.toData Bk := rfl
  have hδ0E : floerActivityOn σ a'.toData {p | dist (L.point p) q < δ0} < ENNReal.ofReal δ := hφE k
  rw [hgoal]
  rcases Bk.eq_empty_or_nonempty with he | ⟨w1, hw1⟩
  · rw [he]
    letI : MeasurableSpace a'.tree.Preimage := borel a'.tree.Preimage
    rw [← floerActivityMeasure_apply a' MeasurableSet.empty, measure_empty]
    exact zero_le _
  have hlift : ∀ p ∈ Bk, ∃ y ∈ N, P.total y = L.point p := fun p hp =>
    hball (Metric.mem_ball.2 hp)
  have hiso : ∀ (y : P.T) (b : P.B) (h : P.F.proj y = b) (x_c : L.presentation.marked.curve.C),
      P.total y = intoUniversal L.markedCurve x_c →
      ∃ e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val,
        e.hom ((P.realise b).symm ⟨y, h⟩) = x_c := by
    intro y b h x_c hx
    rw [Basic.total_eq P y b h] at hx
    obtain ⟨f, hf, hfm, hfx⟩ := Quotient.exact hx
    obtain ⟨e, he⟩ := iso_mem_iff.1 hf
    exact ⟨e, by rw [he]; exact hfx⟩
  obtain ⟨y1, -, hy1⟩ := hlift w1 hw1
  obtain ⟨b1, hb1⟩ : ∃ b1 : P.B, P.F.proj y1 = b1 := ⟨_, rfl⟩
  obtain ⟨e, -⟩ := hiso y1 b1 hb1 _ hy1
  have hE : ∀ γ : P.G, ∃ E' : MarkedCurve.Iso (P.obj (γ • b1)).val (P.obj b1).val,
      ∀ x_c, (P.realise b1 (E'.hom x_c)).val = γ⁻¹ • (P.realise (γ • b1) x_c).val := by
    intro γ
    have key' : ∀ c : P.B, γ⁻¹ • (γ • b1) = c →
        ∃ E' : MarkedCurve.Iso (P.obj (γ • b1)).val (P.obj c).val,
          ∀ x_c, (P.realise c (E'.hom x_c)).val = γ⁻¹ • (P.realise (γ • b1) x_c).val := by
      rintro c rfl
      exact ⟨P.lift γ⁻¹ (γ • b1), fun x_c => (P.transport γ⁻¹ (γ • b1) x_c).symm⟩
    exact key' b1 (inv_smul_smul γ b1)
  choose E' hE' using hE
  obtain ⟨eγ, heγ⟩ : ∃ eγ : ∀ γ : P.G, MarkedCurve.Iso (P.obj (γ • b1)).val L.markedCurve.val,
      ∀ γ x_c, (eγ γ).hom x_c = e.hom ((E' γ).hom x_c) :=
    ⟨fun γ => (E' γ).trans e, fun _ _ => rfl⟩
  have hrep : ∀ p ∈ Bk, ∃ γ : P.G, ∃ y ∈ N, ∃ h : P.F.proj y = γ • b1,
      (eγ γ).hom ((P.realise (γ • b1)).symm ⟨y, h⟩) = L.presentation.curve.symm (a'.tree.curveMk p) := by
    intro p hp
    obtain ⟨y, hyN, hyw⟩ := hlift p hp
    obtain ⟨e', he'⟩ := hiso y (P.F.proj y) rfl _ hyw
    obtain ⟨γ, ⟨hγ, hγx⟩, -⟩ := P.full b1 (P.F.proj y) (e.trans e'.symm)
    refine ⟨γ, y, hyN, hγ.symm, ?_⟩
    have h1 : (P.realise b1 (e.hom.symm (L.presentation.curve.symm (a'.tree.curveMk p)))).val = γ⁻¹ • y := by
      have h2 := hγx (e.hom.symm (L.presentation.curve.symm (a'.tree.curveMk p)))
      have h3 : (e.trans e'.symm).hom (e.hom.symm (L.presentation.curve.symm (a'.tree.curveMk p))) =
          (P.realise (P.F.proj y)).symm ⟨y, rfl⟩ := by
        show e'.hom.symm (e.hom (e.hom.symm (L.presentation.curve.symm (a'.tree.curveMk p)))) = _
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
        exact he'.symm
      rw [h3, Homeomorph.apply_symm_apply] at h2
      exact eq_inv_smul_iff.2 h2
    have h4 : (E' γ).hom ((P.realise (γ • b1)).symm ⟨y, hγ.symm⟩) =
        e.hom.symm (L.presentation.curve.symm (a'.tree.curveMk p)) := by
      apply (P.realise b1).injective
      apply Subtype.ext
      rw [hE' γ, Homeomorph.apply_symm_apply, h1]
    rw [heγ, h4]
    exact e.hom.apply_symm_apply _
  haveI : DecidablePred (fun γ : P.G => ∃ y ∈ N, P.F.proj y = γ • b1) := Classical.decPred _
  obtain ⟨I, hI⟩ : ∃ I : Finset P.G, ∀ γ, γ ∈ I ↔ ∃ y ∈ N, P.F.proj y = γ • b1 :=
    ⟨Finset.univ.filter fun γ => ∃ y ∈ N, P.F.proj y = γ • b1, fun γ => by simp⟩
  let m₀ : Fin (2 + S.r) := ⟨0, by omega⟩
  let m₁ : Fin (2 + S.r) := ⟨1, by omega⟩
  have hdata : ∀ γ : I, ∃ (Q : Bool → Piece P O (γ.1 • b1) r) (F : Set P.T), F.Finite ∧
      (∀ i : Bool, ∀ z ∈ annulus (Q i).c r,
        (Q i).Ψ z ≠ P.F.mark m₀ (γ.1 • b1) ∧ (Q i).Ψ z ≠ P.F.mark m₁ (γ.1 • b1)) ∧
      ∀ y' ∈ N, P.F.proj y' = γ.1 • b1 → y' ∈ F ∨
        ∃ i, ∃ z ∈ annulus (Q i).c ρ, (Q i).Ψ z = y' := by
    intro γ
    obtain ⟨y, hyN, hy⟩ := (hI γ.1).1 γ.2
    have h := hN y hyN
    rw [hy] at h
    exact h
  choose Q F hF hQ_avoid hcov using hdata
  have hlifts : ∀ j : I × Bool, ∃ σ_l : ℂ → (P.geom.norm (j.1.1 • b1)).surface.carrier,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ_l (annulus (Q j.1 j.2).c r) ∧
      Set.InjOn σ_l (annulus (Q j.1 j.2).c r) ∧
      ∀ t ∈ annulus (Q j.1 j.2).c r,
        ((P.geom.norm (j.1.1 • b1)).ν (σ_l t)).val = (Q j.1 j.2).Ψ t := fun j =>
    exists_lift P hPh _ _ _ (isOpen_annulus _ _) (Q j.1 j.2).smooth (Q j.1 j.2).inj
      (fun t ht => ⟨((Q j.1 j.2).mem t ht).1, ((Q j.1 j.2).mem t ht).2.1⟩)
  choose σ_l hσ hσi hσν using hlifts
  let σ_N : I × Bool → ℂ → L.presentation.marked.curve.N := fun j t =>
    (eγ j.1.1).lift ((P.norm (j.1.1 • b1)).symm (σ_l j t))
  let σ' : I × Bool → ℂ → a'.tree.Preimage := fun j t => L.presentation.normal (σ_N j t)
  have hpt : ∀ j : I × Bool, ∀ t ∈ annulus (Q j.1 j.2).c r,
      ∀ h : P.F.proj ((Q j.1 j.2).Ψ t) = j.1.1 • b1,
      L.presentation.marked.curve.ν (σ_N j t) =
        (eγ j.1.1).hom ((P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, h⟩) := by
    intro j t ht h
    have h1 : P.realise (j.1.1 • b1) ((P.obj (j.1.1 • b1)).val.curve.ν
        ((P.norm (j.1.1 • b1)).symm (σ_l j t))) = ⟨(Q j.1 j.2).Ψ t, h⟩ := by
      rw [P.descent, (P.norm _).apply_symm_apply]
      exact Subtype.ext (hσν j t ht)
    have h2 : (P.obj (j.1.1 • b1)).val.curve.ν ((P.norm (j.1.1 • b1)).symm (σ_l j t)) =
        (P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, h⟩ := by
      rw [← h1, (P.realise _).symm_apply_apply]
    rw [← h2]
    exact ((eγ j.1.1).hom_ν _).symm
  have hσN_h : ∀ j : I × Bool, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (σ_N j) (annulus (Q j.1 j.2).c r) := fun j =>
    ((eγ j.1.1).lift.contMDiff.comp (P.norm (j.1.1 • b1)).symm.contMDiff).comp_contMDiffOn (hσ j)
  have hσ'_inj : ∀ j : I × Bool, Set.InjOn (σ' j) (annulus (Q j.1 j.2).c r) := fun j s hs t ht heq =>
    hσi j hs ht ((P.norm _).symm.injective ((eγ j.1.1).lift.injective (L.presentation.normal.injective heq)))
  -- Each lifted piece `σ' j` on `annulus (Q j.1 j.2).c r` maps into `{p | dist (L.point p) q < δ0}`!
  have hσ'_in_δ0 : ∀ j : I × Bool, ∀ t ∈ annulus (Q j.1 j.2).c r, dist (L.point (σ' j t)) q < δ0 := by
    intro j t ht
    have hmem := (Q j.1 j.2).mem t ht
    have hpt' := hpt j t ht hmem.1
    have hLpt : L.point (σ' j t) = P.total ((Q j.1 j.2).Ψ t) := by
      unfold FloerAuxMarks.point
      rw [← L.presentation.commute (σ_N j t), L.presentation.curve.symm_apply_apply, hpt',
        Basic.total_eq P ((Q j.1 j.2).Ψ t) (j.1.1 • b1) hmem.1]
      exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + S.r)))
        (a := ⟨P.obj (j.1.1 • b1), (P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, hmem.1⟩⟩)
        (b := ⟨L.markedCurve, (eγ j.1.1).hom ((P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, hmem.1⟩)⟩)
        ⟨(eγ j.1.1).hom, iso_mem_iff.2 ⟨eγ j.1.1, rfl⟩, (eγ j.1.1).hom_mark, rfl⟩).symm
    rw [hLpt]
    have h5 : (Q j.1 j.2).Ψ t ∈ P.total ⁻¹' Metric.ball q δ0 := hOdef.symm ▸ hmem.2.2
    exact h5
  -- For EVERY `j : I × Bool`, bound `floerActivityOn σ a'.toData (σ' j '' annulus (Q j.1 j.2).c ρ) ≤ ENNReal.ofReal ε_p`!
  have hbound : ∀ j : I × Bool,
      floerActivityOn σ a'.toData (σ' j '' annulus (Q j.1 j.2).c ρ) ≤ ENNReal.ofReal ε_p := by
    intro j
    by_cases hemp : annulus (Q j.1 j.2).c ρ = ∅
    · rw [hemp, Set.image_empty]
      letI : MeasurableSpace a'.tree.Preimage := borel a'.tree.Preimage
      rw [← floerActivityMeasure_apply a' MeasurableSet.empty, measure_empty]; exact zero_le _
    obtain ⟨z_ex, hz_ex⟩ := Set.nonempty_iff_ne_empty.2 hemp
    have hz_ex_r : z_ex ∈ annulus (Q j.1 j.2).c r := annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr hz_ex
    -- Connectedness of `annulus c r` forces `(σ' j t).1` to be a constant branch `c_br`!
    have hcr_lt : (Q j.1 j.2).c / r < r :=
      ((div_le_div_of_nonneg_left (Q j.1 j.2).c_nonneg hρ0 hρr).trans_lt (hz_ex.1.trans hz_ex.2)).trans_le hρr
    have hconn : IsConnected (annulus (Q j.1 j.2).c r) := by
      let circPt : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
      have hcont_c : Continuous circPt :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have himg_eq : circPt '' (Set.Ioo ((Q j.1 j.2).c / r) r ×ˢ Set.univ) = annulus (Q j.1 j.2).c r := by
        ext z; constructor
        · rintro ⟨⟨ρ₁, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩
          have hρ1_pos : 0 < ρ₁ := lt_of_le_of_lt (div_nonneg (Q j.1 j.2).c_nonneg hr.le) h1
          have hn : ‖circPt (ρ₁, θ)‖ = ρ₁ := by
            simp only [circPt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ1_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩
        · intro hz
          refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz.1, hz.2⟩, trivial⟩, ?_⟩
          simp only [circPt, Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I]
      rw [← himg_eq]
      exact ((isConnected_Ioo hcr_lt).prod isConnected_univ).image circPt hcont_c.continuousOn
    set c_br : a'.tree.Branch := (σ' j z_ex).1
    have hbr_const : ∀ t ∈ annulus (Q j.1 j.2).c r, (σ' j t).1 = c_br := by
      have hcont_br : ContinuousOn (fun t => (σ' j t).1) (annulus (Q j.1 j.2).c r) :=
        continuous_fst.comp_continuousOn (L.presentation.normal.continuous.comp_continuousOn (hσN_h j).continuousOn)
      have hpre : IsPreconnected ((fun t => (σ' j t).1) '' annulus (Q j.1 j.2).c r) :=
        hconn.isPreconnected.image _ hcont_br
      intro t ht
      by_contra hne
      have hsub : (fun t => (σ' j t).1) '' annulus (Q j.1 j.2).c r ⊆ ({c_br} : Set _) ∪ ({c_br} : Set _)ᶜ := by
        intro x _; by_cases hx : x ∈ ({c_br} : Set _); exact Or.inl hx; exact Or.inr hx
      have hne1 : (((fun t => (σ' j t).1) '' annulus (Q j.1 j.2).c r) ∩ {c_br}).Nonempty :=
        ⟨c_br, ⟨z_ex, hz_ex_r, rfl⟩, rfl⟩
      have hne2 : (((fun t => (σ' j t).1) '' annulus (Q j.1 j.2).c r) ∩ {c_br}ᶜ).Nonempty :=
        ⟨(σ' j t).1, ⟨t, ht, rfl⟩, hne⟩
      obtain ⟨x, _, hx1, hx2⟩ := hpre {c_br} {c_br}ᶜ (isOpen_discrete _) (isOpen_discrete _) hsub hne1 hne2
      exact hx2 hx1
    let τ : ℂ → AN.RiemannSphere := fun t => (σ' j t).2
    have hσ'_eq : ∀ t ∈ annulus (Q j.1 j.2).c r, σ' j t = (c_br, τ t) := fun t ht =>
      Prod.ext (hbr_const t ht) rfl
    have hτ_sm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ (annulus (Q j.1 j.2).c r) :=
      (L.presentation.forwardHolomorphic c_br).comp (hσN_h j) fun t ht => hbr_const t ht
    have hτ_inj : Set.InjOn τ (annulus (Q j.1 j.2).c r) := fun t₁ ht₁ t₂ ht₂ heq =>
      hσ'_inj j ht₁ ht₂ (by rw [hσ'_eq t₁ ht₁, hσ'_eq t₂ ht₂, heq])
    have himg_r : σ' j '' annulus (Q j.1 j.2).c r = (fun z => (c_br, τ z)) '' annulus (Q j.1 j.2).c r :=
      Set.image_congr hσ'_eq
    have himg_ρ : σ' j '' annulus (Q j.1 j.2).c ρ = (fun z => (c_br, τ z)) '' annulus (Q j.1 j.2).c ρ :=
      Set.image_congr fun t ht => hσ'_eq t (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr ht)
    have hE_r : floerActivityOn σ a'.toData ((fun z => (c_br, τ z)) '' annulus (Q j.1 j.2).c r) ≤ ENNReal.ofReal δ := by
      rw [← himg_r]
      exact (floerActivityOn_mono _ (by rintro _ ⟨t, ht, rfl⟩; exact hσ'_in_δ0 j t ht)).trans hδ0E.le
    rw [himg_ρ]
    by_cases hmain : c_br = a'.tree.main (a'.tree.pieceOf c_br)
    · -- Main branch `i := a'.tree.pieceOf c_br`: prove `τ` avoids `{negEnd i, posEnd i}`!
      set i := a'.tree.pieceOf c_br
      rw [hmain] at hE_r ⊢
      have hτ_ne : ∀ t ∈ annulus (Q j.1 j.2).c r, τ t ≠ a'.tree.negEnd i ∧ τ t ≠ a'.tree.posEnd i := by
        intro t ht
        have hmem := (Q j.1 j.2).mem t ht
        have hpt' := hpt j t ht hmem.1
        have huniq : ∀ p₂ : a'.tree.Preimage, a'.tree.curveMk p₂ = a'.tree.curveMk (σ' j t) → p₂ = σ' j t := by
          intro p₂ hp₂
          let u₁ : L.presentation.marked.curve.N := σ_N j t
          let u₂ : L.presentation.marked.curve.N := L.presentation.normal.symm p₂
          have hν_eq : L.presentation.marked.curve.ν u₂ = L.presentation.marked.curve.ν u₁ := by
            apply L.presentation.curve.injective
            rw [L.presentation.commute, L.presentation.commute, L.presentation.normal.apply_symm_apply]
            exact hp₂
          let w₁ := P.norm (j.1.1 • b1) ((eγ j.1.1).lift.symm u₁)
          let w₂ := P.norm (j.1.1 • b1) ((eγ j.1.1).lift.symm u₂)
          have hνw_eq : (P.geom.norm (j.1.1 • b1)).ν w₂ = (P.geom.norm (j.1.1 • b1)).ν w₁ := by
            rw [← P.descent, ← P.descent]
            congr 1; apply (eγ j.1.1).hom.injective
            rw [(eγ j.1.1).hom_ν, (eγ j.1.1).hom_ν, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
            exact hν_eq
          have hw1_sm : ((P.geom.norm (j.1.1 • b1)).ν w₁).val ∈ NodalSmooth P := by
            have hw1_eq : w₁ = σ_l j t := by
              dsimp only [w₁, u₁, σ_N]
              rw [Diffeomorph.symm_apply_apply, (P.norm _).apply_symm_apply]
            rw [hw1_eq, hσν j t ht]; exact hmem.2.1
          have hw_eq : w₂ = w₁ := (P.geom.norm (j.1.1 • b1)).unique_lift w₂ w₁ (hνw_eq.symm ▸ hw1_sm) hνw_eq
          have hu_eq : u₂ = u₁ := (eγ j.1.1).lift.symm.injective ((P.norm _).injective hw_eq)
          have := congrArg L.presentation.normal hu_eq
          rwa [L.presentation.normal.apply_symm_apply] at this
        have hmark_pt : ∀ (idx : Fin (2 + S.r)),
            L.presentation.marked.curve.ν (σ_N j t) ≠ L.markedCurve.val.mark idx →
            a'.tree.curveMk (σ' j t) ≠ L.presentation.curve (L.markedCurve.val.mark idx) := fun idx hne heq =>
          hne (L.presentation.curve.injective (by rw [L.presentation.commute]; exact heq))
        have hnot_m : ∀ (idx : Fin (2 + S.r)), (Q j.1 j.2).Ψ t ≠ P.F.mark idx (j.1.1 • b1) →
            L.presentation.marked.curve.ν (σ_N j t) ≠ L.markedCurve.val.mark idx := by
          intro idx hne heq
          rw [hpt'] at heq
          have h1 : (P.realise (j.1.1 • b1)).symm ⟨(Q j.1 j.2).Ψ t, hmem.1⟩ = (P.obj (j.1.1 • b1)).val.mark idx := by
            apply (eγ j.1.1).hom.injective
            rw [heq, (eγ j.1.1).hom_mark idx]
          have h2 := congrArg (fun u => (P.realise (j.1.1 • b1) u).val) h1
          dsimp only at h2
          rw [(P.realise (j.1.1 • b1)).apply_symm_apply, P.mark] at h2
          exact hne h2
        have hnot_m0 : a'.tree.curveMk (σ' j t) ≠ a'.tree.markPoint 0 := by
          have h1 := hmark_pt m₀ (hnot_m m₀ (hQ_avoid j.1 j.2 t ht).1)
          have h2 : L.markedCurve.val.mark m₀ = L.presentation.marked.mark 0 := by
            change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm) m₀ = _
            have hcast : m₀ = finSumFinEquiv (Sum.inl (0 : Fin 2)) := by ext; simp [m₀, finSumFinEquiv]
            rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rwa [h2, L.presentation.minus] at h1
        have hnot_m1 : a'.tree.curveMk (σ' j t) ≠ a'.tree.markPoint (Fin.last _) := by
          have h1 := hmark_pt m₁ (hnot_m m₁ (hQ_avoid j.1 j.2 t ht).2)
          have h2 : L.markedCurve.val.mark m₁ = L.presentation.marked.mark 1 := by
            change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm) m₁ = _
            have hcast : m₁ = finSumFinEquiv (Sum.inl (1 : Fin 2)) := by ext; simp [m₁, finSumFinEquiv]
            rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rwa [h2, L.presentation.plus] at h1
        have hi_lt : i.val < (S.rep (φ k)).1.1 := i.isLt
        have hk_pos : 1 ≤ (S.rep (φ k)).1.1 := a'.tree.one_le
        constructor
        · intro heq_neg
          have hσ_neg : σ' j t = a'.tree.negPoint i := by
            rw [hσ'_eq t ht, hmain, heq_neg]; rfl
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, a'.tree.one_le⟩ := Fin.ext hi0
            have hmk : a'.tree.curveMk (σ' j t) = a'.tree.markPoint 0 := by
              rw [hσ_neg, hi_eq]; unfold AN.FloerCylinderTree.markPoint
              rw [dif_pos (show (0 : Fin (_ + 1)).val < _ from a'.tree.one_le)]; rfl
            exact hnot_m0 hmk
          · let i_prev : Fin (S.rep (φ k)).1.1 := ⟨i.val - 1, by omega⟩
            have hsucc : i_prev.val + 1 < (S.rep (φ k)).1.1 := by dsimp [i_prev]; omega
            have hglu := a'.tree.curveMk_posPoint_eq_negPoint i_prev hsucc
            have hi_eq : (⟨i_prev.val + 1, hsucc⟩ : Fin _) = i := by ext; dsimp [i_prev]; omega
            rw [hi_eq, ← hσ_neg] at hglu
            have hp_eq := huniq (a'.tree.posPoint i_prev) hglu
            rw [hσ_neg] at hp_eq
            have hbr_eq : a'.tree.main i_prev = a'.tree.main i := congrArg Prod.fst hp_eq
            have hi_contra : i_prev = i := a'.tree.main_injective hbr_eq
            have := congrArg Fin.val hi_contra; dsimp [i_prev] at this; omega
        · intro heq_pos
          have hσ_pos : σ' j t = a'.tree.posPoint i := by
            rw [hσ'_eq t ht, hmain, heq_pos]; rfl
          by_cases hilast : i.val + 1 < (S.rep (φ k)).1.1
          · have hglu := (a'.tree.curveMk_posPoint_eq_negPoint i hilast).symm
            rw [← hσ_pos] at hglu
            have hp_eq := huniq (a'.tree.negPoint ⟨i.val + 1, hilast⟩) hglu
            rw [hσ_pos] at hp_eq
            have hbr_eq : a'.tree.main ⟨i.val + 1, hilast⟩ = a'.tree.main i := congrArg Prod.fst hp_eq
            have hi_contra := congrArg Fin.val (a'.tree.main_injective hbr_eq)
            dsimp at hi_contra; omega
          · have hi_eq : i = ⟨(S.rep (φ k)).1.1 - 1, by omega⟩ := by
              ext; simp only; omega
            have hmk : a'.tree.curveMk (σ' j t) = a'.tree.markPoint (Fin.last _) := by
              rw [hσ_pos, hi_eq]; unfold AN.FloerCylinderTree.markPoint
              rw [dif_neg (show ¬ (Fin.last _).val < _ by simp)]
            exact hnot_m1 hmk
      -- Branch on whether the winding number of `ψ := coord ∘ cylinder ∘ τ` on `annulus c r` is `0` or `≠ 0`!
      set ψ_j : ℂ → ℂ := fun z => (a'.tree.cylinder i (a'.tree.main i) (τ z)).coord
      have hψj_diff : DifferentiableOn ℂ ψ_j (annulus (Q j.1 j.2).c r) := by
        set U_dom : Set AN.RiemannSphere := {a'.tree.negEnd i, a'.tree.posEnd i}ᶜ
        have hU_open : IsOpen U_dom :=
          ((isClosed_singleton (x := a'.tree.negEnd i)).union (isClosed_singleton (x := a'.tree.posEnd i))).isOpen_compl
        have hZ_md : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => (a'.tree.cylinder i (a'.tree.main i) x).coord) U_dom := by
          have h := a'.tree.cylinder_holomorphic i (a'.tree.main i) (a'.tree.main_piece i)
          unfold AN.cylinderDomain at h; rwa [if_pos rfl] at h
        intro z hz
        have hτ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ z :=
          ((hτ_sm z hz).mdifferentiableWithinAt le_top).mdifferentiableAt ((isOpen_annulus _ _).mem_nhds hz)
        have hτz_U : τ z ∈ U_dom := by rintro (h | h); exact (hτ_ne z hz).1 h; exact (hτ_ne z hz).2 h
        have hZ_at := (hZ_md (τ z) hτz_U).mdifferentiableAt (hU_open.mem_nhds hτz_U)
        exact (mdifferentiableAt_iff_differentiableAt.1 (hZ_at.comp z hτ_md)).differentiableWithinAt
      have hψj_nz : ∀ z, (Q j.1 j.2).c / r < ‖z‖ → ‖z‖ < r → ψ_j z ≠ 0 := fun _ _ _ => AN.Cylinder.coord_ne_zero _
      let R_mid : ℝ := ((Q j.1 j.2).c / r + r) / 2
      have hRm1 : (Q j.1 j.2).c / r < R_mid := left_lt_add_div_two.2 hcr_lt
      have hRm2 : R_mid < r := add_div_two_lt_right.2 hcr_lt
      by_cases hw0 : winding ψ_j R_mid = 0
      · exact hw0_k a' i (Q j.1 j.2).c_nonneg hr hρ0
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hr.le)
          hτ_sm hτ_inj hτ_ne
          (fun R h1 h2 => by
            rw [winding_eq_of_annulus_symm (div_nonneg (Q j.1 j.2).c_nonneg hr.le) hψj_diff hψj_nz h1 h2 hRm1 hRm2, hw0])
          (hE_r.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _))))
      · exact hwne_k a' i (Q j.1 j.2).c_nonneg hr hρ0
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hr.le)
          hτ_sm hτ_inj hτ_ne
          (fun R h1 h2 => by
            rw [winding_eq_of_annulus_symm (div_nonneg (Q j.1 j.2).c_nonneg hr.le) hψj_diff hψj_nz h1 h2 hRm1 hRm2]; exact hw0)
          (hE_r.trans (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))))
    · -- Bubble branch: apply `hbub_k` directly!
      exact hbub_k a' c_br hmain (Q j.1 j.2).c_nonneg hr hρ0
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
        hτ_sm hτ_inj (hE_r.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  -- Cover `Bk ⊆ (⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) ∪ F'` with `F'` finite (hence measure 0)!
  have hνfin : ∀ x_c : L.presentation.marked.curve.C, (L.presentation.marked.curve.ν ⁻¹' {x_c}).Finite := by
    intro x_c
    by_cases h : ∃ a0, L.presentation.marked.curve.ν a0 = x_c
    · obtain ⟨a0, h0⟩ := h
      by_cases h1 : ∃ a1, a1 ≠ a0 ∧ L.presentation.marked.curve.ν a1 = x_c
      · obtain ⟨a1, hne, h1⟩ := h1
        refine (Set.toFinite {a0, a1}).subset fun c hc => ?_
        rcases L.presentation.marked.curve.fibre_le_two a0 a1 c (h0.trans h1.symm) (h0.trans hc.symm) with h | h | h
        · exact absurd h.symm hne
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · refine (Set.finite_singleton a0).subset fun c hc => ?_
        by_contra hn; exact h1 ⟨c, hn, hc⟩
    · exact Set.finite_empty.subset fun c hc => (h ⟨c, hc⟩).elim
  let F' : Set a'.tree.Preimage :=
    L.presentation.normal '' (⋃ γ : I, L.presentation.marked.curve.ν ⁻¹'
      {x_c | ∃ y ∈ F γ, ∃ h : P.F.proj y = γ.1 • b1,
        (eγ γ.1).hom ((P.realise (γ.1 • b1)).symm ⟨y, h⟩) = x_c})
  have hF'_fin : F'.Finite := by
    refine Set.Finite.image L.presentation.normal (Set.finite_iUnion fun γ =>
      Set.Finite.preimage' ?_ fun x_c _ => hνfin x_c)
    refine ((hF γ).biUnion (t := fun y => {x_c | ∃ h : P.F.proj y = γ.1 • b1,
      (eγ γ.1).hom ((P.realise (γ.1 • b1)).symm ⟨y, h⟩) = x_c})
      fun y _ => Set.Subsingleton.finite (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl)).subset ?_
    rintro x_c ⟨y, hy, h⟩; exact Set.mem_biUnion hy h
  have hcover : Bk ⊆ (⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) ∪ F' := by
    intro p hp
    obtain ⟨γ, y, hyN, hy, hyw⟩ := hrep p hp
    let γ' : I := ⟨γ, (hI γ).2 ⟨y, hyN, hy⟩⟩
    rcases hcov γ' y hyN hy with h | ⟨i_b, z, hz, hzy⟩
    · right
      refine ⟨L.presentation.normal.symm p, Set.mem_iUnion.2 ⟨γ', ?_⟩, L.presentation.normal.apply_symm_apply p⟩
      refine Set.mem_preimage.2 ?_
      have hνp : L.presentation.marked.curve.ν (L.presentation.normal.symm p) =
          L.presentation.curve.symm (a'.tree.curveMk p) := by
        apply L.presentation.curve.injective
        rw [L.presentation.commute, L.presentation.normal.apply_symm_apply, L.presentation.curve.apply_symm_apply]
      rw [hνp]; exact ⟨y, h, hy, hyw⟩
    · left
      refine Set.mem_iUnion.2 ⟨(γ', i_b), z, hz, ?_⟩
      have hzr : z ∈ annulus (Q γ' i_b).c r := annulus_mono (Q γ' i_b).c_nonneg hρ0 hρr hz
      let u := (eγ γ'.1).lift.symm (L.presentation.normal.symm p)
      have h2 : (P.obj (γ'.1 • b1)).val.curve.ν u = (P.realise (γ'.1 • b1)).symm ⟨y, hy⟩ := by
        apply (eγ γ'.1).hom.injective
        rw [(eγ γ'.1).hom_ν, show (eγ γ'.1).lift u = L.presentation.normal.symm p from Diffeomorph.apply_symm_apply _ _]
        change L.presentation.marked.curve.ν (L.presentation.normal.symm p) = _
        have hνp : L.presentation.marked.curve.ν (L.presentation.normal.symm p) =
            L.presentation.curve.symm (a'.tree.curveMk p) := by
          apply L.presentation.curve.injective
          rw [L.presentation.commute, L.presentation.normal.apply_symm_apply, L.presentation.curve.apply_symm_apply]
        rw [hνp]; exact hyw.symm
      have h1 : ((P.geom.norm (γ'.1 • b1)).ν (P.norm (γ'.1 • b1) u)).val = (Q γ' i_b).Ψ z := by
        rw [hzy, ← P.descent, h2, Homeomorph.apply_symm_apply]
      have h3 : P.norm (γ'.1 • b1) u = σ_l (γ', i_b) z := by
        refine (P.geom.norm (γ'.1 • b1)).unique_lift _ (σ_l (γ', i_b) z) ?_ (Subtype.ext ?_)
        · show ((P.geom.norm (γ'.1 • b1)).ν (P.norm (γ'.1 • b1) u)).val ∈ NodalSmooth P
          rw [h1]; exact ((Q γ' i_b).mem z hzr).2.1
        · rw [h1]; exact (hσν (γ', i_b) z hzr).symm
      change L.presentation.normal ((eγ γ'.1).lift ((P.norm (γ'.1 • b1)).symm (σ_l (γ', i_b) z))) = p
      rw [← h3, (P.norm _).symm_apply_apply, show (eγ γ'.1).lift u = L.presentation.normal.symm p from
        Diffeomorph.apply_symm_apply _ _, L.presentation.normal.apply_symm_apply]
  -- Sum over `j : I × Bool` using `floerActivityMeasure` (finite subadditivity + zero on finite `F'`)!
  letI : MeasurableSpace a'.tree.Preimage := borel a'.tree.Preimage
  haveI : BorelSpace a'.tree.Preimage := ⟨rfl⟩
  have hBk_meas : MeasurableSet Bk := by
    have hcont : Continuous L.point := continuous_auxMarks_point hCF L
    exact (Metric.isOpen_ball.preimage hcont).measurableSet
  -- Actually `floerActivityMeasure a' S = floerActivityOn σ a'.toData S` for measurable `S`, and `≤`?
  -- Wait: for arbitrary `T`, `floerActivityOn σ a'.toData T ≤ floerActivityMeasure a' T`? Let's use `floerActivityMeasure` on `Bk` directly, and for `σ' j '' annulus`: it IS OPEN in `a'.tree.Preimage` (or measurable)!
  -- Even simpler: `floerActivityOn σ a'.toData` is finitely subadditive on ALL sets directly from its definition (sum of `lintegral`s + `bubbleBranchEnergyOn` via `surfaceEnergy_le_sum`? No, `σ' j` is injective holomorphic on open `annulus`, so `σ' j '' annulus` IS OPEN in `a'.tree.Preimage` — wait: `σ' j '' annulus` is the image of an open set under a continuous injective map `annulus → Preimage`? By invariance of domain / `IsOpenMap`, OR even simpler: `σ_N j` is `ContMDiffOn ℂ` and `InjOn` on open `annulus`, hence `deriv ≠ 0` in charts → `IsOpen` in `L.presentation.marked.curve.N`, hence via homeomorphism `L.presentation.normal`, `σ' j '' annulus` IS OPEN in `a'.tree.Preimage`!!)!
  have hσ'_open : ∀ j : I × Bool, IsOpen (σ' j '' annulus (Q j.1 j.2).c ρ) := by
    intro j
    rw [show σ' j '' annulus (Q j.1 j.2).c ρ = L.presentation.normal '' (σ_N j '' annulus (Q j.1 j.2).c ρ) from
      Set.image_comp _ _ _]
    refine L.presentation.normal.isOpenMap _ ?_
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨z₀, hz₀, rfl⟩
    have hz₀_r : z₀ ∈ annulus (Q j.1 j.2).c r := annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr hz₀
    set ch := chartAt ℂ (σ_N j z₀)
    have hV_open : IsOpen (annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source) :=
      ((hσN_h j).continuousOn.mono (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr)).isOpen_inter_preimage
        (isOpen_annulus _ _) ch.open_source
    have hz₀_V : z₀ ∈ annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source := ⟨hz₀, mem_chart_source ℂ _⟩
    let f_ch : ℂ → ℂ := ch ∘ σ_N j
    have hfch_diff : DifferentiableOn ℂ f_ch (annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source) := by
      intro z hz
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (σ_N j) z :=
        (hσN_h j).contMDiffAt ((isOpen_annulus _ _).mem_nhds (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr hz.1))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ch (σ_N j z) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := σ_N j z₀)).contMDiffAt (ch.open_source.mem_nhds hz.2)
      exact (mdifferentiableAt_iff_differentiableAt.1 ((h2.comp z h1).mdifferentiableAt (by simp))).differentiableWithinAt
    have hfch_inj : Set.InjOn f_ch (annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source) := fun z₁ hz₁ z₂ hz₂ heq =>
      hσ'_inj j (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr hz₁.1) (annulus_mono (Q j.1 j.2).c_nonneg hρ0 hρr hz₂.1)
        (congrArg L.presentation.normal (ch.injOn hz₁.2 hz₂.2 heq))
    have hdf_ne : deriv f_ch z₀ ≠ 0 := deriv_ne_zero_of_injOn hV_open hfch_diff hfch_inj hz₀_V
    have hsd : HasStrictDerivAt f_ch (deriv f_ch z₀) z₀ :=
      (((hfch_diff.contDiffOn hV_open).of_le le_top).contDiffAt (hV_open.mem_nhds hz₀_V)).hasStrictDerivAt le_rfl
    let f'_ch : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv f_ch z₀) hdf_ne)
    have hsd_f : HasStrictFDerivAt f_ch (f'_ch : ℂ →L[ℂ] ℂ) z₀ := by
      have hfeq : (f'_ch : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f_ch z₀) :=
        ContinuousLinearMap.ext fun v => by simp [f'_ch, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
      rw [hfeq]; exact hsd.hasStrictFDerivAt
    have hnhds_img : f_ch '' (annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source) ∈ 𝓝 (f_ch z₀) :=
      hsd_f.map_nhds_eq_of_equiv ▸ Filter.image_mem_map (hV_open.mem_nhds hz₀_V)
    have hpre_nhds : ch ⁻¹' (f_ch '' (annulus (Q j.1 j.2).c ρ ∩ σ_N j ⁻¹' ch.source)) ∩ ch.source ∈ 𝓝 (σ_N j z₀) :=
      Filter.inter_mem ((ch.continuousAt (mem_chart_source ℂ _)).preimage_mem_nhds hnhds_img)
        (ch.open_source.mem_nhds (mem_chart_source ℂ _))
    refine Filter.mem_of_superset hpre_nhds ?_
    rintro y ⟨⟨z, hzV, hfz⟩, hys⟩
    have hy_eq : y = σ_N j z := ch.injOn hys hzV.2 hfz.symm
    exact ⟨z, hzV.1, hy_eq.symm⟩
  have hF'_zero : floerActivityMeasure a' F' = 0 := by
    obtain ⟨s, hs⟩ := hF'_fin.exists_finset_coe
    rw [← hs]
    have hunion : (s : Set a'.tree.Preimage) = ⋃ p ∈ s, ({p} : Set a'.tree.Preimage) := by
      ext p; simp
    rw [hunion]
    refine le_antisymm ((measure_biUnion_finset_le s fun p => {p}).trans ?_) (zero_le _)
    rw [Finset.sum_eq_zero fun p _ => floerActivityMeasure_singleton a' p]
  have hcard : Fintype.card (I × Bool) ≤ 2 * Fintype.card P.G := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_univ I)
  calc floerActivityOn σ a'.toData Bk
      = floerActivityMeasure a' Bk := (floerActivityMeasure_apply a' hBk_meas).symm
    _ ≤ floerActivityMeasure a' ((⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) ∪ F') :=
        measure_mono hcover
    _ ≤ floerActivityMeasure a' (⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) + floerActivityMeasure a' F' :=
        measure_union_le _ _
    _ = floerActivityMeasure a' (⋃ j : I × Bool, σ' j '' annulus (Q j.1 j.2).c ρ) := by rw [hF'_zero, add_zero]
    _ ≤ ∑ j : I × Bool, floerActivityMeasure a' (σ' j '' annulus (Q j.1 j.2).c ρ) :=
        measure_iUnion_fintype_le _ _
    _ = ∑ j : I × Bool, floerActivityOn σ a'.toData (σ' j '' annulus (Q j.1 j.2).c ρ) :=
        Finset.sum_congr rfl fun j _ => floerActivityMeasure_apply a' (hσ'_open j).measurableSet
    _ ≤ ∑ _j : I × Bool, ENNReal.ofReal ε_p := Finset.sum_le_sum fun j _ => hbound j
    _ = (Fintype.card (I × Bool) : ℝ≥0∞) * ENNReal.ofReal ε_p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((2 * Fintype.card P.G : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε_p := mul_le_mul_right' (Nat.cast_le.2 hcard) _
    _ = ENNReal.ofReal (((2 * Fintype.card P.G : ℕ) : ℝ) * ε_p) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
        dsimp only [ε_p, M_cnt]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith only [hεr, Nat.cast_nonneg (α := ℝ) (2 * Fintype.card P.G)])
    _ = ε := ENNReal.ofReal_toReal hεt

end MainQuantization

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Quantization
end
