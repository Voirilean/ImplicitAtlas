import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts

/-!
# Continuous extension across a puncture and the decay of the derivative

McDuff–Salamon, *J-holomorphic curves and symplectic topology* (2nd ed.), proof of
Theorem 4.1.2: a finite energy `J`-holomorphic punctured disc extends continuously, and
`|du(z)|² ≤ K |z|^{α - 2}` near the puncture.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric MeasureTheory Set

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M}

theorem density_congr {u v : ℂ → X} {z : ℂ} (h : v =ᶠ[𝓝 z] u) :
    energyDensity J v z = energyDensity J u z := by
  have h0 : v z = u z := h.eq_of_nhds
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
  unfold energyDensity
  rw [h1, h0]

/-- The punctured disc of a small enough radius has small energy. -/
theorem small_puncture {u : ℂ → X} (hE : localEnergy J u (ball 0 1 \ {0}) < ⊤) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ localEnergy J u (ball 0 ρ \ {0}) ≤ ENNReal.ofReal ε := by
  set μ0 : Measure ℂ := volume.restrict (ball (0:ℂ) 1 \ {0}) with hμ0
  have hfin : ∫⁻ w, ENNReal.ofReal (energyDensity J u w) ∂μ0 ≠ ⊤ := hE.ne
  have hm : Tendsto (μ0 ∘ fun ρ : ℝ => ball (0:ℂ) ρ) (𝓝 0) (𝓝 0) := by
    have hv : Tendsto (fun ρ : ℝ => volume (ball (0:ℂ) ρ)) (𝓝 0) (𝓝 0) := by
      simp_rw [Complex.volume_ball]
      have h2 : Tendsto (fun ρ : ℝ => ENNReal.ofReal ρ ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝 0)
          (𝓝 (ENNReal.ofReal 0 ^ 2 * (NNReal.pi : ℝ≥0∞))) :=
        ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal tendsto_id))
          (Or.inr ENNReal.coe_ne_top)
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => zero_le _)
      (fun ρ => Measure.restrict_apply_le _ _)
  have hev : ∀ᶠ ρ in 𝓝 (0:ℝ),
      ∫⁻ w in ball (0:ℂ) ρ, ENNReal.ofReal (energyDensity J u w) ∂μ0 < ENNReal.ofReal ε :=
    (tendsto_setLIntegral_zero hfin hm).eventually_lt_const (ENNReal.ofReal_pos.2 hε)
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (d/2) (1/2) with hρd
  have hρ : 0 < ρ := lt_min (half_pos hd) (by norm_num)
  refine ⟨ρ, hρ, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have h1 := h (y := ρ) (by
    rw [Real.dist_0_eq_abs, abs_of_pos hρ]; exact (min_le_left _ _).trans_lt (half_lt_self hd))
  rw [hμ0, Measure.restrict_restrict measurableSet_ball] at h1
  refine le_trans ?_ h1.le
  unfold localEnergy
  refine lintegral_mono_set fun w hw => ?_
  exact ⟨hw.1, ball_subset_ball ((min_le_right _ _).trans (by norm_num)) hw.1, hw.2⟩

/-- A point of the ball of radius half the norm has comparable norm. -/
theorem half_ball {c w : ℂ} (hw : w ∈ ball c (‖c‖/2)) : ‖c‖/2 < ‖w‖ ∧ ‖w‖ < 3*‖c‖/2 := by
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := norm_sub_norm_le c w
  have h2 := norm_sub_norm_le w c
  rw [norm_sub_rev] at h1
  exact ⟨by linarith, by linarith⟩

/-- Pointwise decay of the energy density at the puncture. -/
theorem density_decay (hI : GromovInteriorFacts J) (hA : GromovAnnulusDecay J) (u : ℂ → X)
    (hu : HolomorphicOn J u (ball 0 1 \ {0}))
    (hE : localEnergy J u (ball 0 1 \ {0}) < ⊤) :
    ∃ K α ρ : ℝ, 0 < K ∧ 0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → energyDensity J u z ≤ K * ‖z‖ ^ (α - 2) := by
  obtain ⟨δ1, C1, hδ1, hC1, hmv⟩ := hI.meanValue
  obtain ⟨δ2, C2, μ, hδ2, hC2, hμ, hdec⟩ := hA
  obtain ⟨ρ, hρ, hρ1, hsmall⟩ := small_puncture hE (lt_min hδ1 hδ2)
  set α := min μ 1 with hαd
  have hα : 0 < α := lt_min hμ one_pos
  set m := min δ1 δ2 with hmd
  have hm : 0 < m := lt_min hδ1 hδ2
  set K := 4 * C1 * C2 * m * (2/ρ) ^ α with hKd
  have hK : 0 < K := by
    have : (0:ℝ) < (2/ρ) ^ α := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨K, α, ρ/4, hK, hα, min_le_right _ _, by positivity, by linarith, ?_⟩
  intro z hz hzr
  have hs0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set s := ‖z‖ with hs
  have hball : ∀ w ∈ ball z (s/2), s/2 < ‖w‖ ∧ ‖w‖ < 3*s/2 := fun w hw => half_ball hw
  have hsub : ball z (s/2) ⊆ ball 0 ρ \ {0} := by
    intro w hw
    obtain ⟨h1, h2⟩ := hball w hw
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun h => ?_⟩
    rw [mem_singleton_iff.1 h, norm_zero] at h1; linarith
  have hsub1 : ball (0:ℂ) ρ \ {0} ⊆ ball 0 1 \ {0} :=
    diff_subset_diff_left (ball_subset_ball hρ1.le)
  have hhol : HolomorphicOn J u (ball z (s/2)) :=
    ⟨hu.1.mono (hsub.trans hsub1), fun w hw => hu.2 w (hsub1 (hsub hw))⟩
  have hEball : localEnergy J u (ball z (s/2)) ≤ localEnergy J u (ball 0 ρ \ {0}) :=
    lintegral_mono_set hsub
  have hbound := hmv u z (s/2) (half_pos hs0) hhol
    (hEball.trans (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  set T := Real.log (ρ / (2*s)) with hTd
  have hρs : 1 ≤ ρ / (2*s) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hT : 0 ≤ T := Real.log_nonneg hρs
  have heT : Real.exp T = ρ / (2*s) := Real.exp_log (lt_of_lt_of_le one_pos hρs)
  have heT' : Real.exp (-T) = 2*s/ρ := by rw [Real.exp_neg, heT, inv_div]
  set a := s^2/ρ with had
  have ha : 0 < a := by positivity
  have hann : {w : ℂ | a < ‖w‖ ∧ ‖w‖ < ρ} ⊆ ball 0 ρ \ {0} := by
    intro w hw
    refine ⟨mem_ball_zero_iff.2 hw.2, fun h => ?_⟩
    have h1 := hw.1
    rw [mem_singleton_iff.1 h, norm_zero] at h1; linarith
  have hhola : HolomorphicOn J u {w : ℂ | a < ‖w‖ ∧ ‖w‖ < ρ} :=
    ⟨hu.1.mono (hann.trans hsub1), fun w hw => hu.2 w (hsub1 (hann hw))⟩
  have hEa : localEnergy J u {w : ℂ | a < ‖w‖ ∧ ‖w‖ < ρ} ≤ localEnergy J u (ball 0 ρ \ {0}) :=
    lintegral_mono_set hann
  have hd := hdec u a ρ T ha hT hhola
    (hEa.trans (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  have hin : Real.exp T * a = s/2 := by rw [heT, had]; field_simp; ring
  have hout : Real.exp (-T) * ρ = 2*s := by rw [heT']; field_simp
  rw [hin, hout] at hd
  have hsub2 : ball z (s/2) ⊆ {w : ℂ | s/2 < ‖w‖ ∧ ‖w‖ < 2*s} := by
    intro w hw
    obtain ⟨h1, h2⟩ := hball w hw
    exact ⟨h1, by linarith⟩
  have hexp : Real.exp (-(μ * T)) = (2*s/ρ) ^ μ := by
    rw [Real.rpow_def_of_pos (by positivity), ← heT', Real.log_exp]; congr 1; ring
  have hpow : (2*s/ρ) ^ μ ≤ (2*s/ρ) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one hρ]; linarith)
      (min_le_left _ _)
  have hR : (0:ℝ) ≤ (2*s/ρ)^α := Real.rpow_nonneg (by positivity) _
  have hEz : localEnergy J u (ball z (s/2)) ≤ ENNReal.ofReal (C2 * (2*s/ρ)^α * m) := by
    refine (lintegral_mono_set hsub2).trans (hd.trans ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hC2.le hR), hexp]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hC2.le))
      (hEa.trans hsmall)
  have htr : (localEnergy J u (ball z (s/2))).toReal ≤ C2 * (2*s/ρ)^α * m :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hC2.le hR) hm.le) hEz
  refine hbound.trans ?_
  have e1 : (2*s/ρ)^α = (2/ρ)^α * s^α := by
    rw [← Real.mul_rpow (by positivity) hs0.le]; congr 1; ring
  have e2 : s^(α-2) = s^α / s^2 := by rw [Real.rpow_sub hs0, Real.rpow_two]
  rw [e2, show C1 * (localEnergy J u (ball z (s/2))).toReal / (s/2)^2 =
      (4 * C1 * (localEnergy J u (ball z (s/2))).toReal) / s^2 by ring, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
  calc 4 * C1 * (localEnergy J u (ball z (s/2))).toReal
      ≤ 4 * C1 * (C2 * (2*s/ρ)^α * m) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = K * s^α := by rw [e1, hKd]; ring

/-- The continuous extension, holomorphic off the puncture, with the decay of the density. -/
theorem extend (hI : GromovInteriorFacts J) (hA : GromovAnnulusDecay J) (u : ℂ → X)
    (hu : HolomorphicOn J u (ball 0 1 \ {0}))
    (hE : localEnergy J u (ball 0 1 \ {0}) < ⊤) :
    ∃ v : ℂ → X, ContinuousOn v (ball 0 1) ∧ EqOn v u (ball 0 1 \ {0}) ∧
      HolomorphicOn J v (ball 0 1 \ {0}) ∧
      ∃ K α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → energyDensity J v z ≤ K * ‖z‖ ^ (α - 2) := by
  obtain ⟨K, α, ρ, hK, hα, hα1, hρ, hρ1, hdens⟩ := density_decay hI hA u hu hE
  obtain ⟨N, e, L, hec, hei, hL, hosc⟩ := hI.embedding
  haveI := M.compact
  haveI := M.hausdorff
  set q : ℝ := (3/4 : ℝ) ^ (α/2) with hqd
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set Mx := L * Real.sqrt K with hMx
  have hMx0 : 0 ≤ Mx := mul_nonneg hL.le (Real.sqrt_nonneg _)
  have hstep : ∀ c w : ℂ, c ≠ 0 → ‖c‖ < ρ/2 → ‖w - c‖ < ‖c‖/2 →
      ‖e (u w) - e (u c)‖ ≤ Mx * (‖c‖/2)^(α/2) := by
    intro c w hc hcr hwc
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hsub : ball c (‖c‖/2) ⊆ ball 0 1 \ {0} := by
      intro y hy
      obtain ⟨h1, h2⟩ := half_ball hy
      refine ⟨mem_ball_zero_iff.2 (by linarith), fun h => ?_⟩
      rw [mem_singleton_iff.1 h, norm_zero] at h1; linarith
    have hhol : HolomorphicOn J u (ball c (‖c‖/2)) :=
      ⟨hu.1.mono hsub, fun y hy => hu.2 y (hsub hy)⟩
    have hB : ∀ y ∈ ball c (‖c‖/2), energyDensity J u y ≤ K * (‖c‖/2)^(α-2) := by
      intro y hy
      obtain ⟨h1, h2⟩ := half_ball hy
      have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
      refine (hdens y hy0 (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      exact Real.rpow_le_rpow_of_nonpos (half_pos hc0) h1.le (by linarith)
    have hw : w ∈ ball c (‖c‖/2) := by rwa [mem_ball, dist_eq_norm]
    refine (hosc u c (‖c‖/2) _ hhol hB w hw).trans ?_
    have hb0 : (0:ℝ) < ‖c‖/2 := half_pos hc0
    have hsq : Real.sqrt (K * (‖c‖/2)^(α-2)) = Real.sqrt K * (‖c‖/2)^(α/2 - 1) := by
      rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow ((‖c‖/2)^(α-2)), ← Real.rpow_mul hb0.le]
      congr 2; ring
    rw [hsq]
    have h3 : (‖c‖/2)^(α/2 - 1) * ‖w - c‖ ≤ (‖c‖/2)^(α/2) := by
      calc (‖c‖/2)^(α/2 - 1) * ‖w - c‖ ≤ (‖c‖/2)^(α/2 - 1) * (‖c‖/2) :=
            mul_le_mul_of_nonneg_left hwc.le (Real.rpow_nonneg hb0.le _)
        _ = (‖c‖/2)^(α/2) := by
            rw [← Real.rpow_add_one hb0.ne']; congr 1; ring
    calc L * (Real.sqrt K * (‖c‖/2)^(α/2-1)) * ‖w - c‖
        = Mx * ((‖c‖/2)^(α/2-1) * ‖w - c‖) := by rw [hMx]; ring
      _ ≤ Mx * (‖c‖/2)^(α/2) := mul_le_mul_of_nonneg_left h3 hMx0
  set r : ℕ → ℝ := fun n => ρ/4 * (3/4)^n with hrd
  have hr0 : ∀ n, 0 < r n := fun n => mul_pos (by positivity) (pow_pos (by norm_num) n)
  have hrle : ∀ n, r n ≤ ρ/4 := fun n =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hrs : ∀ n, r (n+1) = 3/4 * r n := fun n => by simp only [hrd, pow_succ]; ring
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t:ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht]
  have hne : ∀ t : ℝ, 0 < t → (t:ℂ) ≠ 0 := fun t ht => by exact_mod_cast ht.ne'
  have hrpow : ∀ n : ℕ, (r n/2)^(α/2) = (ρ/8)^(α/2) * q^n := by
    intro n
    have h1 : r n/2 = ρ/8 * (3/4)^n := by simp only [hrd]; ring
    rw [h1, Real.mul_rpow (by positivity) (pow_nonneg (by norm_num) n), hqd,
      ← Real.rpow_natCast (3/4 : ℝ) n, ← Real.rpow_natCast ((3/4 : ℝ) ^ (α/2)) n,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (n:ℝ)]
  set C0 := Mx * (ρ/8)^(α/2) with hC0
  have hC00 : 0 ≤ C0 := mul_nonneg hMx0 (Real.rpow_nonneg (by positivity) _)
  have hreal : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → |t - r n| < r n/2 →
      ‖e (u (t:ℂ)) - e (u (r n : ℂ))‖ ≤ C0 * q^n := by
    intro n t ht htr
    have h1 := hstep (r n : ℂ) (t:ℂ) (hne _ (hr0 n))
      (by rw [hnorm _ (hr0 n).le]; linarith [hrle n])
      (by rw [hnorm _ (hr0 n).le, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact htr)
    rw [hnorm _ (hr0 n).le, hrpow] at h1
    rw [hC0, mul_assoc]; exact h1
  set xs : ℕ → EuclideanSpace ℝ (Fin N) := fun n => e (u (r n : ℂ)) with hxs
  have hgeo : ∀ n, dist (xs n) (xs (n+1)) ≤ C0 * q^n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    refine hreal n (r (n+1)) (hr0 _).le ?_
    rw [hrs, abs_lt]
    constructor <;> linarith [hr0 n]
  have hcau : CauchySeq xs := cauchySeq_of_le_geometric q C0 hq1 hgeo
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have hyr : y ∈ range e :=
    (isCompact_range hec).isClosed.mem_of_tendsto hy
      (Eventually.of_forall fun n => mem_range_self _)
  obtain ⟨p, hp⟩ := hyr
  have htail : ∀ n, dist (xs n) y ≤ C0 * q^n / (1 - q) := fun n =>
    dist_le_of_le_geometric_of_tendsto q C0 hq1 hgeo hy n
  have hcircle : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ/2 →
      ‖e (u z) - e (u (‖z‖ : ℂ))‖ ≤ 16 * (Mx * (‖z‖/2)^(α/2)) := by
    intro z hz hzr
    have hs0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    set θ := Complex.arg z with hθ
    set a : ℕ → ℂ := fun k => (‖z‖ : ℂ) * Complex.exp (((k:ℝ) * (θ/16) : ℝ) * Complex.I)
      with had
    have hexp1 : ∀ t : ℝ, ‖Complex.exp ((t:ℂ) * Complex.I)‖ = 1 := fun t => by
      rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
    have han : ∀ k, ‖a k‖ = ‖z‖ := fun k => by
      simp only [had]
      rw [norm_mul, hexp1, mul_one, hnorm _ hs0.le]
    have ha0 : a 0 = (‖z‖ : ℂ) := by simp [had]
    have ha16 : a 16 = z := by
      have h1 : (((16:ℕ):ℝ) * (θ/16)) = θ := by push_cast; ring
      simp only [had]
      rw [h1, hθ, Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I z
    have hstepa : ∀ k, ‖a (k+1) - a k‖ < ‖a k‖/2 := by
      intro k
      have h1 : a (k+1) - a k = a k * (Complex.exp (((θ/16 : ℝ):ℂ) * Complex.I) - 1) := by
        simp only [had]
        rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
        congr 3
        push_cast; ring
      have h2 : ‖Complex.exp (((θ/16 : ℝ):ℂ) * Complex.I) - 1‖ < 1/2 := by
        have h3 : ‖((θ/16 : ℝ):ℂ) * Complex.I‖ = |θ|/16 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
          norm_num
        have h4 : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
        have h5 : Real.pi < 4 := Real.pi_lt_four
        have h6 := Complex.abs_exp_sub_one_le (x := ((θ/16 : ℝ):ℂ) * Complex.I)
          (by rw [← Complex.norm_eq_abs, h3]; linarith)
        rw [← Complex.norm_eq_abs, ← Complex.norm_eq_abs, h3] at h6
        linarith
      rw [h1, norm_mul, han]
      calc ‖z‖ * ‖Complex.exp (((θ/16 : ℝ):ℂ) * Complex.I) - 1‖ < ‖z‖ * (1/2) :=
            mul_lt_mul_of_pos_left h2 hs0
        _ = ‖z‖/2 := by ring
    have hk : ∀ k, dist (e (u (a k))) (e (u (a (k+1)))) ≤ Mx * (‖z‖/2)^(α/2) := by
      intro k
      rw [dist_comm, dist_eq_norm]
      have h1 := hstep (a k) (a (k+1)) (norm_pos_iff.1 (by rw [han]; exact hs0))
        (by rw [han]; exact hzr) (hstepa k)
      rwa [han] at h1
    have h1 := dist_le_range_sum_dist (fun k => e (u (a k))) 16
    have h2 := h1.trans (Finset.sum_le_sum fun k _ => hk k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ha0, ha16, dist_comm,
      dist_eq_norm] at h2
    exact_mod_cast h2
  have hlim : Tendsto (fun z => e (u z)) (𝓝[≠] (0:ℂ)) (𝓝 y) := by
    set D := 17 * C0 + C0 / (1 - q) with hD
    have hq' : 0 < 1 - q := by linarith
    have hD0 : 0 ≤ D := by
      exact add_nonneg (mul_nonneg (by norm_num) hC00) (div_nonneg hC00 hq'.le)
    have hmain : ∀ (z : ℂ) (n : ℕ), z ≠ 0 → r (n+1) < ‖z‖ → ‖z‖ ≤ r n →
        dist (e (u z)) y ≤ D * q^n := by
      intro z n hz h1 h2
      have hs0 : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hzr : ‖z‖ < ρ/2 := by linarith [hrle n]
      have A1 : dist (e (u z)) (e (u (‖z‖ : ℂ))) ≤ 16 * (C0 * q^n) := by
        rw [dist_eq_norm]
        refine (hcircle z hz hzr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have h3 : (‖z‖/2)^(α/2) ≤ (r n/2)^(α/2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        rw [hrpow] at h3
        refine le_trans (mul_le_mul_of_nonneg_left h3 hMx0) (le_of_eq ?_)
        rw [hC0]; ring
      have A2 : dist (e (u (‖z‖ : ℂ))) (xs n) ≤ C0 * q^n := by
        rw [dist_eq_norm]
        refine hreal n ‖z‖ hs0.le ?_
        rw [hrs] at h1
        rw [abs_lt]
        constructor <;> linarith [hr0 n]
      have A3 := htail n
      have A5 : D * q^n = 16 * (C0 * q^n) + C0 * q^n + C0 * q^n / (1 - q) := by
        rw [hD]; ring
      rw [A5]
      exact (dist_triangle4 (e (u z)) (e (u (‖z‖ : ℂ))) (xs n) y).trans
        (add_le_add (add_le_add A1 A2) A3)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < D + 1)) hq1
    refine ⟨r n0, hr0 _, fun z hz hzd => ?_⟩
    have hz0 : z ≠ 0 := hz
    have hs0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [dist_zero_right] at hzd
    have hzr : ‖z‖ ≤ ρ/4 := (hzd.le).trans (hrle n0)
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (x := ‖z‖/(ρ/4)) (y := (3/4:ℝ))
      (div_pos hs0 (by positivity)) (by rw [div_le_one (by positivity)]; exact hzr)
      (by norm_num) (by norm_num)
    have h1' : r (n+1) < ‖z‖ := by
      rw [lt_div_iff₀ (by positivity)] at h1
      simp only [hrd]; linarith
    have h2' : ‖z‖ ≤ r n := by
      rw [div_le_iff₀ (by positivity)] at h2
      simp only [hrd]; linarith
    have hn : n0 ≤ n := by
      by_contra hlt
      have h3 : r n0 ≤ r (n+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)) (by positivity)
      linarith
    have h4 : q^n ≤ q^n0 := pow_le_pow_of_le_one hq0.le hq1.le hn
    calc dist (e (u z)) y ≤ D * q^n := hmain z n hz0 h1' h2'
      _ ≤ D * (ε / (D+1)) := mul_le_mul_of_nonneg_left (h4.trans hn0.le) hD0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  set v : ℂ → X := Function.update u 0 p with hv
  have hvu : ∀ w : ℂ, w ≠ 0 → v w = u w := fun w hw => by
    rw [hv]; exact dif_neg hw
  have hev : ∀ w : ℂ, w ≠ 0 → v =ᶠ[𝓝 w] u := fun w hw => by
    filter_upwards [isOpen_ne.mem_nhds hw] with y' hy' using hvu y' hy'
  have hopen : IsOpen (ball (0:ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have htend : Tendsto u (𝓝[≠] (0:ℂ)) (𝓝 p) := by
    have h1 : Tendsto (e ∘ u) (𝓝[≠] (0:ℂ)) (𝓝 (e p)) := by rw [hp]; exact hlim
    exact ((hec.isClosedEmbedding hei).isEmbedding.tendsto_nhds_iff).2 h1
  refine ⟨v, ?_, fun w hw => hvu w (by simpa using hw.2), ?_, ?_⟩
  · intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact (continuousAt_update_same.2 htend).continuousWithinAt
    · have h1 : ContinuousAt u w :=
        hu.1.continuousOn.continuousAt (hopen.mem_nhds ⟨hw, hw0⟩)
      exact (h1.congr (hev w hw0).symm).continuousWithinAt
  · refine ⟨hu.1.congr fun w hw => hvu w (by simpa using hw.2), fun w hw => ?_⟩
    have hw0 : w ≠ 0 := by simpa using hw.2
    have h0 : v w = u w := hvu w hw0
    have h1 := (hev w hw0).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
    rw [h1, h0]
    exact hu.2 w hw
  · refine ⟨K, α, ρ, hα, hρ, hρ1, fun w hw hwr => ?_⟩
    rw [density_congr (hev w hw)]
    exact hdens w hw hwr

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable
end
