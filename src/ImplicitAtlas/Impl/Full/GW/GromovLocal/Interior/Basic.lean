import Mathlib.Analysis.Hofer
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Estimate
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Smooth

/-!
# The interior facts of the local analysis

The mean value inequality follows from its version for small gradient by picking
a point where the gradient is almost maximal and rescaling.  Locally uniform
limits are read in the charts, where the interior estimates bound all derivatives.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel PlaneCoord localSquare localCentre)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (isCompact_localSquare)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {n : ℕ}

/-- Rescaling about a point keeps a map holomorphic and scales the density. -/
theorem affine_comp {u : ℂ → X} {U V : Set ℂ} (hU : IsOpen U) (hu : HolomorphicOn J u U)
    (a : ℂ) (t : ℝ) (hm : ∀ ζ ∈ V, a + t • ζ ∈ U) (hV : IsOpen V) :
    HolomorphicOn J (fun ζ => u (a + t • ζ)) V ∧
      ∀ ζ ∈ V, energyDensity J (fun ζ => u (a + t • ζ)) ζ =
        t ^ 2 * energyDensity J u (a + t • ζ) := by
  have hg : ContDiff ℝ ∞ (fun ζ : ℂ => a + t • ζ) :=
    contDiff_const.add (contDiff_id.const_smul t)
  have hgd : ∀ ζ : ℂ, HasFDerivAt (fun ζ : ℂ => a + t • ζ)
      (t • ContinuousLinearMap.id ℝ ℂ) ζ := fun ζ =>
    ((hasFDerivAt_id ζ).const_smul t).const_add a
  have hd : ∀ ζ ∈ V, ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => u (a + t • ζ)) ζ v =
        t • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (a + t • ζ) v := by
    intro ζ hζ v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (a + t • ζ) :=
      (hu.1.contMDiffAt (hU.mem_nhds (hm ζ hζ))).mdifferentiableAt (by norm_num)
    have h2 := h1.hasMFDerivAt.comp ζ (hgd ζ).hasMFDerivAt
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => u (a + t • ζ)) ζ = _ := h2.mfderiv
    rw [h3]
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (a + t • ζ) (t • v) = _
    exact (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (a + t • ζ)).map_smul t v
  refine ⟨⟨hu.1.comp hg.contMDiff.contMDiffOn (fun ζ hζ => hm ζ hζ), fun ζ hζ => ?_⟩,
    fun ζ hζ => ?_⟩
  · rw [hd ζ hζ, hd ζ hζ, hu.2 _ (hm ζ hζ)]
    exact ((J.ac.endo (u (a + t • ζ))).map_smul t _).symm
  · have key : ∀ (p : X) (b : E), M.symp.omega p (t • b) (J.ac.endo p (t • b)) =
        t ^ 2 * M.symp.omega p b (J.ac.endo p b) := fun p b => by
      have h : J.ac.endo p (t • b) = t • J.ac.endo p b := (J.ac.endo p).map_smul t b
      rw [h]
      erw [_root_.map_smul, _root_.map_smul]
      rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    unfold energyDensity
    rw [hd ζ hζ]
    exact key _ _

theorem lintegral_affine (F : ℂ → ℝ≥0∞) (a : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ w : ℂ, F (a + t • w) = ENNReal.ofReal (t⁻¹ ^ 2) * ∫⁻ w : ℂ, F w := by
  have h := (Homeomorph.smul (α := ℂ) (Units.mk0 t ht.ne')).measurableEmbedding.lintegral_map
    (μ := volume) (fun w => F (a + w))
  have e : (Homeomorph.smul (α := ℂ) (Units.mk0 t ht.ne') : ℂ → ℂ) = fun w => t • w := rfl
  rw [e, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure,
    Complex.finrank_real_complex] at h
  rw [← h, abs_of_nonneg (by positivity), inv_pow, lintegral_add_left_eq_self F a]

/-- The mean value inequality for small gradient, in the form used below. -/
def SmallGradient (J : TameJ M) (η C : ℝ) : Prop :=
  ∀ (u : ℂ → X) (z : ℂ) (r : ℝ), 0 < r → HolomorphicOn J u (ball z r) →
    (∀ w ∈ ball z r, energyDensity J u w ≤ η ^ 2 / r ^ 2) →
    energyDensity J u z ≤ C * (localEnergy J u (ball z r)).toReal / r ^ 2

/-- Rescaling to the unit size does not increase the energy. -/
theorem energy_rescale {u v : ℂ → X} {a z : ℂ} {t ρ r : ℝ} (ht : 0 < t)
    (hm : ∀ ζ ∈ ball (0 : ℂ) ρ, a + t • ζ ∈ ball z r)
    (hd : ∀ ζ ∈ ball (0 : ℂ) ρ, energyDensity J v ζ = t ^ 2 * energyDensity J u (a + t • ζ)) :
    localEnergy J v (ball 0 ρ) ≤ localEnergy J u (ball z r) := by
  unfold localEnergy
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ≥0∞,
      G = (ball z r).indicator (fun w => ENNReal.ofReal (energyDensity J u w)) := ⟨_, rfl⟩
  have h1 : ∫⁻ ζ in ball (0 : ℂ) ρ, ENNReal.ofReal (energyDensity J v ζ) =
      ∫⁻ ζ in ball (0 : ℂ) ρ, ENNReal.ofReal (t ^ 2) * G (a + t • ζ) := by
    refine setLIntegral_congr_fun measurableSet_ball (ae_of_all _ fun ζ hζ => ?_)
    rw [hd ζ hζ, hG, indicator_of_mem (hm ζ hζ), ENNReal.ofReal_mul (sq_nonneg t)]
  have h2 : ∫⁻ ζ : ℂ, ENNReal.ofReal (t ^ 2) * G (a + t • ζ) =
      ∫⁻ w in ball z r, ENNReal.ofReal (energyDensity J u w) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_affine G a ht,
      ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg t)]
    have h3 : t ^ 2 * t⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
    rw [h3, ENNReal.ofReal_one, one_mul, hG, lintegral_indicator measurableSet_ball]
  rw [h1, ← h2]
  exact setLIntegral_le_lintegral _ _

/-- Point picking: a large gradient would concentrate a definite amount of energy. -/
theorem density_le_of_energy (A : Atlas J n) {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hsmall : SmallGradient J η C) (u : ℂ → X) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : HolomorphicOn J u (ball z r))
    (hE : localEnergy J u (ball z r) ≤ ENNReal.ofReal (η ^ 2 / (8 * C))) :
    energyDensity J u z ≤ 4 * η ^ 2 / r ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hsub : closedBall z (3 * r / 4) ⊆ ball z r := closedBall_subset_ball (by linarith)
  haveI : CompleteSpace (closedBall z (3 * r / 4)) :=
    (isCompact_closedBall z (3 * r / 4)).isComplete.completeSpace_coe
  have hFc : Continuous fun w : closedBall z (3 * r / 4) =>
      Real.sqrt (energyDensity J u w.1) :=
    Real.continuous_sqrt.comp ((A.continuousOn_energy isOpen_ball hu).mono hsub).restrict
  obtain ⟨ε', hε'0, x', hε'r, hdist, hprod, hloc⟩ :=
    hofer (⟨z, mem_closedBall_self (by linarith)⟩ : closedBall z (3 * r / 4)) (r / 4)
      (by linarith) hFc (fun w => Real.sqrt_nonneg _)
  have hprod' : r / 4 * Real.sqrt (energyDensity J u z) ≤
      ε' * Real.sqrt (energyDensity J u x'.1) := hprod
  have hloc' : ∀ y : closedBall z (3 * r / 4), dist x' y ≤ ε' →
      Real.sqrt (energyDensity J u y.1) ≤ 2 * Real.sqrt (energyDensity J u x'.1) := hloc
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = x'.1 := ⟨_, rfl⟩
  have hdist' : dist a z ≤ 2 * (r / 4) := by rw [ha]; exact hdist
  have hdx : 0 ≤ energyDensity J u a := energyDensity_nonneg J u a
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = Real.sqrt (energyDensity J u a) := ⟨_, rfl⟩
  have hdx' : energyDensity J u a = μ ^ 2 := by rw [hμ, Real.sq_sqrt hdx]
  rw [← ha, ← hμ] at hprod'
  have hloc'' : ∀ p : ℂ, p ∈ closedBall z (3 * r / 4) → dist a p ≤ ε' →
      energyDensity J u p ≤ 4 * μ ^ 2 := by
    intro p hp hd
    have h7 := hloc' ⟨p, hp⟩ (by rw [ha] at hd; exact hd)
    rw [← ha, ← hμ] at h7
    have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2
    rw [Real.sq_sqrt (energyDensity_nonneg J u p), mul_pow] at h8
    linarith
  have hFz : 2 * η / r < Real.sqrt (energyDensity J u z) := by
    have e : (2 * η / r) ^ 2 = 4 * η ^ 2 / r ^ 2 := by ring
    rw [Real.lt_sqrt (by positivity), e]
    exact hlt
  have hprod2 : η / 2 < ε' * μ := by
    have h1 : r / 4 * (2 * η / r) < r / 4 * Real.sqrt (energyDensity J u z) :=
      mul_lt_mul_of_pos_left hFz (by linarith)
    have h2 : r / 4 * (2 * η / r) = η / 2 := by
      have := hr.ne'
      field_simp <;> ring
    linarith
  have hμ0 : 0 < μ := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hε'0.le h]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = μ⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.mpr hμ0
  have htμ : t * μ = 1 := by rw [ht, inv_mul_cancel₀ hμ0.ne']
  have hsm : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) (η / 2) → ‖t • ζ‖ < ε' := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖ζ‖ < t * (ε' * μ) := mul_lt_mul_of_pos_left (hζ.trans hprod2) ht0
      _ = ε' := by rw [mul_left_comm, htμ, mul_one]
  have hp : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) (η / 2) → a + t • ζ ∈ closedBall z (3 * r / 4) ∧
      energyDensity J u (a + t • ζ) ≤ 4 * μ ^ 2 := by
    intro ζ hζ
    have h1 := hsm ζ hζ
    have h4 : dist (a + t • ζ) a = ‖t • ζ‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have h3 : a + t • ζ ∈ closedBall z (3 * r / 4) := by
      rw [mem_closedBall]
      have h5 := dist_triangle (a + t • ζ) a z
      linarith
    refine ⟨h3, hloc'' _ h3 ?_⟩
    rw [dist_comm, h4]
    exact h1.le
  have hmem : ∀ ζ ∈ ball (0 : ℂ) (η / 2), a + t • ζ ∈ ball z r :=
    fun ζ hζ => hsub (hp ζ hζ).1
  obtain ⟨hv, hdv⟩ := affine_comp isOpen_ball hu a t hmem isOpen_ball
  obtain ⟨v, hvdef⟩ : ∃ v : ℂ → X, v = fun ζ => u (a + t • ζ) := ⟨_, rfl⟩
  rw [← hvdef] at hv hdv
  have hbound : ∀ ζ ∈ ball (0 : ℂ) (η / 2), energyDensity J v ζ ≤ η ^ 2 / (η / 2) ^ 2 := by
    intro ζ hζ
    rw [hdv ζ hζ]
    have h2 : t ^ 2 * (4 * μ ^ 2) = 4 := by
      have e : t ^ 2 * (4 * μ ^ 2) = 4 * (t * μ) ^ 2 := by ring
      rw [e, htμ]
      norm_num
    have h3 : η ^ 2 / (η / 2) ^ 2 = 4 := by
      have := hη.ne'
      field_simp <;> ring
    rw [h3]
    exact (mul_le_mul_of_nonneg_left (hp ζ hζ).2 (sq_nonneg t)).trans_eq h2
  have hsm' := hsmall v 0 (η / 2) (by positivity) hv hbound
  have hEv : localEnergy J v (ball 0 (η / 2)) ≤ localEnergy J u (ball z r) :=
    energy_rescale ht0 hmem hdv
  have h0 : energyDensity J v 0 = 1 := by
    rw [hdv 0 (mem_ball_self (by positivity)), smul_zero, add_zero, hdx', ← mul_pow, htμ,
      one_pow]
  have hEr : (localEnergy J v (ball 0 (η / 2))).toReal ≤ η ^ 2 / (8 * C) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hEv.trans hE)
  have h9 : C * (localEnergy J v (ball 0 (η / 2))).toReal / (η / 2) ^ 2 ≤
      C * (η ^ 2 / (8 * C)) / (η / 2) ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEr hC.le) (sq_nonneg _)
  have h10 : C * (η ^ 2 / (8 * C)) / (η / 2) ^ 2 = 1 / 2 := by
    have := hη.ne'
    have := hC.ne'
    field_simp <;> ring
  rw [h0] at hsm'
  linarith

/-- Mean value inequality for small energy. -/
theorem meanValue (A : Atlas J n) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (u : ℂ → X) (z : ℂ) (r : ℝ), 0 < r → HolomorphicOn J u (ball z r) →
    localEnergy J u (ball z r) ≤ ENNReal.ofReal δ →
    energyDensity J u z ≤ C * (localEnergy J u (ball z r)).toReal / r ^ 2 := by
  obtain ⟨η, hη, C, hC, hsmall⟩ := A.gradient_small
  have step := density_le_of_energy A hη hC hsmall
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η ^ 2 / (8 * C) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at step
  refine ⟨δ, 16 * C, hδ0, by positivity, fun u z r hr hu hE => ?_⟩
  have hfin : localEnergy J u (ball z r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hr4 : 0 < r / 4 := by linarith
  have hsub : ball z (r / 4) ⊆ ball z r := ball_subset_ball (by linarith)
  have hb : ∀ w ∈ ball z (r / 4), energyDensity J u w ≤ η ^ 2 / (r / 4) ^ 2 := by
    intro w hw
    have hwsub : ball w (r / 2) ⊆ ball z r := by
      intro y hy
      rw [mem_ball] at hw hy ⊢
      have := dist_triangle y w z
      linarith
    have h := step u w (r / 2) (by linarith) (holomorphicOn_mono hu hwsub)
      ((lintegral_mono_set hwsub).trans hE)
    refine h.trans_eq ?_
    have := hr.ne'
    field_simp <;> ring
  have h := hsmall u z (r / 4) hr4 (holomorphicOn_mono hu hsub) hb
  refine h.trans ?_
  have hmono : (localEnergy J u (ball z (r / 4))).toReal ≤
      (localEnergy J u (ball z r)).toReal :=
    ENNReal.toReal_mono hfin (lintegral_mono_set hsub)
  have e : 16 * C * (localEnergy J u (ball z r)).toReal / r ^ 2 =
      C * (localEnergy J u (ball z r)).toReal / (r / 4) ^ 2 := by
    have := hr.ne'
    field_simp <;> ring
  rw [e]
  gcongr

/-- A locally uniform limit of holomorphic maps is holomorphic, with convergence of
the energies on compact sets. -/
theorem limit (A : Atlas J n) : ∀ U : Set ℂ, IsOpen U → ∀ (u : ℕ → ℂ → X) (v : ℂ → X),
    (∀ k, HolomorphicOn J (u k) U) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
      ∀ᶠ k in Filter.atTop, ∀ z ∈ K, (u k z, v z) ∈ N) →
    HolomorphicOn J v U ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      Filter.Tendsto (fun k => localEnergy J (u k) K) Filter.atTop (𝓝 (localEnergy J v K)) := by
  intro U hU u v hu hconv
  haveI := M.compact
  haveI := M.hausdorff
  have huni : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ a : ℝ, 0 < a →
      ∀ᶠ k in atTop, ∀ z ∈ K, ‖A.e (u k z) - A.e (v z)‖ < a := by
    intro K hK hKU a ha
    have hN : IsOpen {p : X × X | ‖A.e p.1 - A.e p.2‖ < a} :=
      isOpen_lt (((A.e_cont.comp continuous_fst).sub (A.e_cont.comp continuous_snd)).norm)
        continuous_const
    refine hconv K hK hKU _ hN fun p hp => ?_
    show ‖A.e p.1 - A.e p.2‖ < a
    rw [show p.1 = p.2 from hp, sub_self, norm_zero]
    exact ha
  have hec : ∀ z ∈ U, ∀ k, ContinuousAt (fun w => A.e (u k w)) z := fun z hz k =>
    A.e_cont.continuousAt.comp ((hu k).1.continuousOn.continuousAt (hU.mem_nhds hz))
  have hvc : ContinuousOn v U := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
    have htu : TendstoUniformlyOn (fun k w => A.e (u k w)) (fun w => A.e (v w)) atTop
        (closedBall z R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro a ha
      filter_upwards [huni _ (isCompact_closedBall z R) hRU a ha] with k hk w hw
      rw [dist_comm, dist_eq_norm]
      exact hk w hw
    have hec' : ContinuousOn (fun w => A.e (v w)) (closedBall z R) :=
      htu.continuousOn (Eventually.of_forall fun k w hw =>
        (hec w (hRU hw) k).continuousWithinAt)
    have hat : ContinuousAt (fun w => A.e (v w)) z :=
      hec'.continuousAt (closedBall_mem_nhds z hR)
    have hemb := A.e_cont.isClosedEmbedding A.e_inj
    exact hemb.toIsEmbedding.tendsto_nhds_iff.mpr hat
  obtain ⟨ε, hε, hest⟩ := A.square_estimate
  set ε' : ℝ := min (1 / 8) (ε / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'2 : ε' < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨α, hα, hst⟩ := A.stable hε'0
  have hloc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧ HolomorphicOn J v (ball z r) ∧
      (∀ w ∈ ball z r, Tendsto (fun k => energyDensity J (u k) w) atTop
        (𝓝 (energyDensity J v w))) ∧
      ∃ Mb : ℝ, ∀ᶠ k in atTop, ∀ w ∈ ball z r, energyDensity J (u k) w ≤ Mb := by
    intro z hz
    obtain ⟨i, y0, hy0, hψ⟩ := A.cover (v z)
    set c := A.chart i with hc
    have hy0' : y0 ∈ closedBall (0 : BallModel n) (1 / 2) :=
      mem_closedBall_zero_iff.mpr (hy0.trans (by norm_num))
    have hcont : ContinuousAt (fun w => A.e (v w)) z :=
      A.e_cont.continuousAt.comp (hvc.continuousAt (hU.mem_nhds hz))
    have hev : ∀ᶠ w in 𝓝 z, w ∈ U ∧ ‖A.e (v w) - A.e (v z)‖ < α / 2 := by
      refine (hU.eventually_mem hz).and ?_
      have h := Metric.tendsto_nhds.mp hcont (α / 2) (by positivity)
      simpa only [dist_eq_norm] using h
    obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hev
    have hRU : closedBall z R ⊆ U := fun w hw => (hRs hw).1
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp
      (huni _ (isCompact_closedBall z R) hRU (α / 2) (by positivity))
    have hv : ∀ w ∈ ball z R, v w ∈ c.W ∧ ‖c.χ (v w) - y0‖ < ε' := by
      intro w hw
      refine hst i y0 hy0' (v w) ?_
      show ‖A.e (v w) - A.e (c.ψ y0)‖ < α
      rw [hψ]
      exact (hRs (ball_subset_closedBall hw)).2.trans (by linarith)
    have hu' : ∀ k, k0 ≤ k → ∀ w ∈ ball z R, u k w ∈ c.W ∧ ‖c.χ (u k w) - y0‖ < ε' := by
      intro k hk w hw
      refine hst i y0 hy0' (u k w) ?_
      show ‖A.e (u k w) - A.e (c.ψ y0)‖ < α
      rw [hψ]
      have h1 := hk0 k hk w (ball_subset_closedBall hw)
      have h2 := (hRs (ball_subset_closedBall hw)).2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (A.e (u k w)) (A.e (v w)) (A.e (v z))
      linarith
    have hholo : ∀ k, HolomorphicOn J (u k) (ball z R) := fun k =>
      holomorphicOn_mono (hu k) (ball_subset_closedBall.trans hRU)
    set f : ℕ → ℂ → BallModel n := fun k => c.χ ∘ u (k + k0) with hf
    set g : ℂ → BallModel n := c.χ ∘ v with hg
    have hfu : ∀ k, ∀ w ∈ ball z R, u (k + k0) w ∈ c.W ∧ ‖f k w - y0‖ < ε' :=
      fun k w hw => hu' _ (Nat.le_add_left _ _) w hw
    have hcm : ∀ k, ContDiffOn ℝ ∞ (f k) (ball z R) ∧
        (∀ w ∈ ball z R, fderiv ℝ (f k) w Complex.I = c.j (f k w) (fderiv ℝ (f k) w 1)) ∧
        ∀ w ∈ ball z R, energyDensity J (u (k + k0)) w =
          chartForm J c.ψ (f k w) (fderiv ℝ (f k) w 1) := fun k =>
      chart_map c isOpen_ball (hholo (k + k0)) fun w hw => (hfu k w hw).1
    have hf1 : ∀ k, ∀ w ∈ ball z R, ‖f k w‖ < 1 := fun k w hw => by
      have h1 := (hfu k w hw).2
      have h2 := norm_le_norm_add_norm_sub' (f k w) y0
      linarith
    have hgn : ∀ w ∈ ball z R, ‖g w‖ ≤ 1 / 2 := by
      intro w hw
      have h1 : ‖g w - y0‖ < ε' := (hv w hw).2
      have h2 := norm_le_norm_add_norm_sub' (g w) y0
      linarith
    have hfg : TendstoUniformlyOn f g atTop (ball z R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro a ha
      obtain ⟨β, hβ, hstβ⟩ := A.stable ha
      have h := huni _ (isCompact_closedBall z R) hRU β hβ
      filter_upwards [(tendsto_add_atTop_nat k0).eventually h] with k hk w hw
      rw [dist_comm, dist_eq_norm]
      have hgw : g w ∈ closedBall (0 : BallModel n) (1 / 2) :=
        mem_closedBall_zero_iff.mpr (hgn w hw)
      refine (hstβ i (g w) hgw (u (k + k0) w) ?_).2
      have e : c.ψ (g w) = v w := c.ψχ _ (hv w hw).1
      show ‖A.e (u (k + k0) w) - A.e (c.ψ (g w))‖ < β
      rw [e]
      exact hk w (ball_subset_closedBall hw)
    set s : ℝ := R / 2 with hs
    have hs0 : 0 < s := by positivity
    have hbd : ∀ m : ℕ, ∃ B : ℝ, ∀ k, ∀ w ∈ ball z (R / 2),
        ‖iteratedFDeriv ℝ m (f k) w‖ ≤ B := by
      intro m
      have hsubw : ∀ w ∈ ball z (R / 2), ball w s ⊆ ball z R := by
        intro w hw y hy
        rw [mem_ball] at hw hy ⊢
        have h := dist_triangle y w z
        linarith
      cases m with
      | zero =>
        refine ⟨1, fun k w hw => ?_⟩
        rw [norm_iteratedFDeriv_zero]
        exact (hf1 k w (ball_subset_ball (by linarith) hw)).le
      | succ m =>
        obtain ⟨C, hC, hC'⟩ := hest m
        refine ⟨s⁻¹ ^ (m + 1) * (C * ε'), fun k w hw => ?_⟩
        have hsw := hsubw w hw
        have h := hC' i (f k) w s hs0
          (fun y hy => (hcm k).1.contDiffAt (isOpen_ball.mem_nhds (hsw hy)))
          (fun y hy => hf1 k y (hsw hy))
          (fun y hy => (hcm k).2.1 y (hsw hy)) y0 (by linarith : ‖y0‖ < 1)
          (fun y hy => (hfu k y (hsw hy)).2.trans hε'2)
        have hint : Real.sqrt (∫ p in localSquare, ‖f k (squareMap w s p) - y0‖ ^ 2) ≤ ε' := by
          rw [Real.sqrt_le_left hε'0.le]
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := ε' ^ 2) ?_).trans_eq ?_
          · exact (ae_restrict_mem isCompact_localSquare.measurableSet).mono fun p hp => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (hfu k _ (hsw (squareMap_mem w hs0 hp))).2.le 2
          · rw [measure_univ, ENNReal.one_toReal, mul_one]
        refine (norm_iteratedFDeriv_le_square (f k) w hs0 (m + 1)).trans ?_
        exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hint hC.le))
          (by positivity)
    obtain ⟨hgs, hgd⟩ := smooth_limit f g z (R / 2) (by positivity)
      (fun k => (hcm k).1.mono (ball_subset_ball (by linarith))) hbd
      (hfg.mono (ball_subset_ball (by linarith)))
    have hrR : ball z (R / 2 / 2) ⊆ ball z R := ball_subset_ball (by linarith)
    have hg2 : ∀ w ∈ ball z (R / 2 / 2), g w ∈ ball (0 : BallModel n) 2 := fun w hw =>
      mem_ball_zero_iff.mpr ((hgn w (hrR hw)).trans_lt (by norm_num))
    have hψg : ∀ w ∈ ball z (R / 2 / 2), c.ψ (g w) = v w := fun w hw =>
      c.ψχ _ (hv w (hrR hw)).1
    have hvs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v (ball z (R / 2 / 2)) :=
      (c.ψ_smooth.comp hgs.contMDiffOn (fun w hw => hg2 w hw)).congr
        fun w hw => (hψg w hw).symm
    have h3 : ∀ a : ℂ, ∀ w ∈ ball z (R / 2 / 2),
        Tendsto (fun k => fderiv ℝ (f k) w a) atTop (𝓝 (fderiv ℝ g w a)) := fun a w hw =>
      ((ContinuousLinearMap.apply ℝ (BallModel n) a).continuous.tendsto _).comp (hgd w hw)
    have heqg : ∀ w ∈ ball z (R / 2 / 2),
        fderiv ℝ g w Complex.I = c.j (g w) (fderiv ℝ g w 1) := by
      intro w hw
      have h4 : Tendsto (fun k => f k w) atTop (𝓝 (g w)) := hfg.tendsto_at (hrR hw)
      have h5 : Tendsto (fun k => c.j (f k w)) atTop (𝓝 (c.j (g w))) :=
        (c.j_smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (hg2 w hw))).tendsto.comp h4
      have h6 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := BallModel n)
        (F := BallModel n)).continuous.tendsto _).comp (h5.prod_mk_nhds (h3 1 w hw))
      refine tendsto_nhds_unique (h3 Complex.I w hw) (h6.congr fun k => ?_)
      exact ((hcm k).2.1 w (hrR hw)).symm
    have hdv : ∀ w ∈ ball z (R / 2 / 2), ∀ a : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v w a =
          mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) c.ψ (g w) (fderiv ℝ g w a) := by
      intro w hw a
      have he : c.ψ ∘ g =ᶠ[𝓝 w] v := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hψg y hy
      have hgd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, BallModel n) g w :=
        (hgs.contDiffAt (isOpen_ball.mem_nhds hw)).contMDiffAt.mdifferentiableAt (by norm_num)
      have hψ' : MDifferentiableAt 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) c.ψ (g w) :=
        (c.ψ_smooth.contMDiffAt
          (isOpen_ball.mem_nhds (hg2 w hw))).mdifferentiableAt (by norm_num)
      have h := mfderiv_comp w hψ' hgd'
      rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
      exact DFunLike.congr_fun h a
    have hvh : HolomorphicOn J v (ball z (R / 2 / 2)) := by
      refine ⟨hvs, fun w hw => ?_⟩
      have key : ∀ (p q : X) (a : E), p = q → J.ac.endo p a = J.ac.endo q a := by
        intro p q a h
        subst h
        rfl
      rw [hdv w hw, hdv w hw, heqg w hw, c.j_ψ _ (hg2 w hw)]
      exact key _ _ _ (hψg w hw)
    have hcv := chart_map c isOpen_ball hvh fun w hw => (hv w (hrR hw)).1
    have hpt : ∀ w ∈ ball z (R / 2 / 2), Tendsto (fun k => energyDensity J (u k) w) atTop
        (𝓝 (energyDensity J v w)) := by
      intro w hw
      refine (tendsto_add_atTop_iff_nat k0).mp ?_
      have h4 : Tendsto (fun k => f k w) atTop (𝓝 (g w)) := hfg.tendsto_at (hrR hw)
      have hmem : (g w, fderiv ℝ g w 1) ∈
          ball (0 : BallModel n) 2 ×ˢ (univ : Set (BallModel n)) := ⟨hg2 w hw, mem_univ _⟩
      have h5 : ContinuousAt (fun q : BallModel n × BallModel n => chartForm J c.ψ q.1 q.2)
          (g w, fderiv ℝ g w 1) :=
        c.form_cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)
      have h6 := h5.tendsto.comp (h4.prod_mk_nhds (h3 1 w hw))
      rw [hcv.2.2 w hw]
      refine h6.congr fun k => ?_
      exact ((hcm k).2.2 w (hrR hw)).symm
    obtain ⟨B1, hB1⟩ := hbd 1
    have hbound : ∀ᶠ k in atTop, ∀ w ∈ ball z (R / 2 / 2),
        energyDensity J (u k) w ≤ A.up * B1 ^ 2 := by
      refine eventually_atTop.mpr ⟨k0, fun k hk w hw => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + k0 := ⟨k - k0, by omega⟩
      have hwR := hrR hw
      rw [(hcm m).2.2 w hwR]
      refine (A.le_up i (f m w) (mem_closedBall_zero_iff.mpr (hf1 m w hwR).le) _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ A.up_pos.le
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine ((fderiv ℝ (f m) w).le_opNorm 1).trans ?_
      rw [norm_one, mul_one]
      have e : ‖fderiv ℝ (f m) w‖ = ‖iteratedFDeriv ℝ 1 (f m) w‖ := by
        rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (f m)),
          norm_iteratedFDeriv_fderiv]
      rw [e]
      exact hB1 m w (ball_subset_ball (by linarith) hw)
    exact ⟨R / 2 / 2, by positivity, hrR.trans (ball_subset_closedBall.trans hRU), hvh, hpt,
      _, hbound⟩
  choose! r hr0 hrU hrv hrpt Mb hMb using hloc
  have hv : HolomorphicOn J v U := by
    refine ⟨fun w hw => ?_, fun w hw => (hrv w hw).2 w (mem_ball_self (hr0 w hw))⟩
    exact ((hrv w hw).1.contMDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (hr0 w hw)))).contMDiffWithinAt
  refine ⟨hv, fun K hK hKU => ?_⟩
  obtain ⟨t, htK, htc⟩ := hK.elim_nhds_subcover (fun z => ball z (r z))
    fun z hz => ball_mem_nhds z (hr0 z (hKU hz))
  set Bt : ℝ := ∑ z ∈ t, |Mb z| with hBt
  have hev : ∀ᶠ k in atTop, ∀ w ∈ K, energyDensity J (u k) w ≤ Bt := by
    have h : ∀ᶠ k in atTop, ∀ z ∈ t, ∀ w ∈ ball z (r z), energyDensity J (u k) w ≤ Mb z :=
      (eventually_all_finset t).mpr fun z hz => hMb z (hKU (htK z hz))
    filter_upwards [h] with k hk w hw
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (htc hw)
    exact (hk z hz w hwz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |Mb z|) (fun _ _ => abs_nonneg _) hz))
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp hev
  refine (tendsto_add_atTop_iff_nat k1).mp ?_
  unfold localEnergy
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal Bt)
    (fun k => ?_) (fun k => ?_) ?_ ?_
  · exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((A.continuousOn_energy hU (hu (k + k1))).mono hKU).aemeasurable hK.measurableSet)
  · exact (ae_restrict_mem hK.measurableSet).mono fun w hw =>
      ENNReal.ofReal_le_ofReal (hk1 (k + k1) (Nat.le_add_left _ _) w hw)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · refine (ae_restrict_mem hK.measurableSet).mono fun w hw => ?_
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (htc hw)
    exact ENNReal.tendsto_ofReal
      ((tendsto_add_atTop_iff_nat k1).mpr (hrpt z (hKU (htK z hz)) w hwz))

theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M), GromovInteriorFacts J := by
  intro E X _ _ _ _ M J
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact
      { meanValue := ⟨1, 1, one_pos, one_pos, fun u => (hX.false (u 0)).elim⟩
        embedding := ⟨0, fun x => (hX.false x).elim, 1,
          continuous_of_const (fun x => (hX.false x).elim), fun x => (hX.false x).elim,
          one_pos, fun u => (hX.false (u 0)).elim⟩
        limit := fun _ _ u _ _ _ => (hX.false (u 0 0)).elim }
  · haveI := J.ac.finite
    have heven : Even (Module.finrank ℝ E) := by
      set T : E →ₗ[ℝ] E := (J.ac.endo x0 : E →L[ℝ] E).toLinearMap with hT
      have hsq : T.comp T = (-1 : ℝ) • LinearMap.id := by
        refine LinearMap.ext fun v => ?_
        show J.ac.endo x0 (J.ac.endo x0 v) = (-1 : ℝ) • v
        rw [J.ac.sq, neg_one_smul]
      have h := congrArg LinearMap.det hsq
      rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
      rcases Nat.even_or_odd (Module.finrank ℝ E) with he | ho
      · exact he
      · rw [ho.neg_one_pow] at h
        nlinarith [mul_self_nonneg (LinearMap.det T)]
    obtain ⟨n, hn⟩ := heven
    obtain ⟨A⟩ := exists_atlas J n (by omega)
    obtain ⟨L, hL, hlip⟩ := A.lipschitz
    exact
      { meanValue := meanValue A
        embedding := ⟨A.N, A.e, L, A.e_cont, A.e_inj, hL, hlip⟩
        limit := limit A }

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic
