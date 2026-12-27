import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Square

/-!
# The mean value inequality

The interior estimate applied in the charts bounds the gradient at the centre of
a disc by the square root of the energy when the gradient is already small; a
point-picking argument and rescaling remove the smallness assumption.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir localSquare localCentre
  IsUnitBallStructure IsLocalDisc LocalDiscBounds DiscInteriorEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (interiorEstimateClaim localCentre_coord isCompact_localSquare localCentre_mem_localSquare)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {n : ℕ}

theorem iteratedFDeriv_sub_const' {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : F → V) (c : V) (k : ℕ) (x : F) :
    iteratedFDeriv ℝ (k + 1) (fun y => g y - c) x = iteratedFDeriv ℝ (k + 1) g x := by
  have h : fderiv ℝ (fun y => g y - c) = fderiv ℝ g := by
    funext y; exact fderiv_sub_const c
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, h]

theorem norm_iteratedFDeriv_le_square {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℂ → V) (z : ℂ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f z‖ ≤
      s⁻¹ ^ k * ‖iteratedFDeriv ℝ k (fun p => f (squareMap z s p)) localCentre‖ := by
  let B : PlaneCoord ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse
    (s • (planeC.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ))
    (s⁻¹ • (planeC.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord))
    (fun p => by
      show s⁻¹ • planeC.symm (s • planeC p) = p
      rw [_root_.map_smul, planeC.symm_apply_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul])
    (fun w => by
      show s • planeC (s⁻¹ • planeC.symm w) = w
      rw [_root_.map_smul, planeC.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul])
  set a : ℂ := z - s • planeC localCentre with ha
  have hfun : (fun p => f (squareMap z s p)) = (fun y => f (a + y)) ∘ B := by
    funext p
    show f (z + s • planeC (p - localCentre)) = f (a + s • planeC p)
    congr 1
    rw [map_sub, smul_sub, ha]; abel
  have h1 : iteratedFDeriv ℝ k ((fun y => f (a + y)) ∘ B) localCentre =
      (iteratedFDeriv ℝ k (fun y => f (a + y)) (B localCentre)).compContinuousLinearMap
        (fun _ => (B : PlaneCoord →L[ℝ] ℂ)) := by
    have h := B.iteratedFDerivWithin_comp_right (fun y => f (a + y)) uniqueDiffOn_univ
      (x := localCentre) (mem_univ _) k
    rwa [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have hBc : a + B localCentre = z := by
    show a + s • planeC localCentre = z
    rw [ha]; abel
  rw [iteratedFDeriv_comp_add_left, hBc] at h1
  have h2 : iteratedFDeriv ℝ k f z =
      (iteratedFDeriv ℝ k ((fun y => f (a + y)) ∘ B) localCentre).compContinuousLinearMap
        (fun _ => (B.symm : ℂ →L[ℝ] PlaneCoord)) := by
    rw [h1]
    ext m
    simp
  rw [h2, hfun]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [mul_comm, Finset.prod_const, Finset.card_fin]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ k) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun w => ?_
  show ‖s⁻¹ • planeC.symm w‖ ≤ s⁻¹ * ‖w‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), planeC.symm.norm_map]

theorem lintegral_square_le (F : ℂ → ℝ≥0∞) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ p in localSquare, F (squareMap z s p) ≤
      ENNReal.ofReal (s⁻¹ ^ 2) * ∫⁻ w in ball z s, F w := by
  set G := (ball z s).indicator F with hG
  have h1 : ∫⁻ p in localSquare, F (squareMap z s p) =
      ∫⁻ p in localSquare, G (squareMap z s p) :=
    setLIntegral_congr_fun isCompact_localSquare.measurableSet
      (ae_of_all _ fun p hp => (indicator_of_mem (squareMap_mem z hs hp) F).symm)
  have h2 : ∫⁻ p : PlaneCoord, G (squareMap z s p) = ∫⁻ p : PlaneCoord, G (z + s • planeC p) := by
    rw [← lintegral_sub_right_eq_self (fun p => G (z + s • planeC p)) localCentre]
    rfl
  have h3 : ∫⁻ p : PlaneCoord, G (z + s • planeC p) = ∫⁻ w : ℂ, G (z + s • w) :=
    planeC.measurePreserving.lintegral_comp_emb
      planeC.toHomeomorph.measurableEmbedding (fun w => G (z + s • w))
  have h4 : ∫⁻ w : ℂ, G (z + s • w) = ENNReal.ofReal (s⁻¹ ^ 2) * ∫⁻ w : ℂ, G (z + w) := by
    have h := (Homeomorph.smul (α := ℂ) (Units.mk0 s hs.ne')).measurableEmbedding.lintegral_map
      (μ := volume) (fun w => G (z + w))
    have e : (Homeomorph.smul (α := ℂ) (Units.mk0 s hs.ne') : ℂ → ℂ) = fun w => s • w := rfl
    rw [e, Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure,
      Complex.finrank_real_complex] at h
    rw [← h, abs_of_nonneg (by positivity), inv_pow]
  have h5 : ∫⁻ w : ℂ, G (z + w) = ∫⁻ w in ball z s, F w := by
    rw [lintegral_add_left_eq_self G z, hG, lintegral_indicator measurableSet_ball]
  rw [h1]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [h2, h3, h4, h5]

namespace Atlas

variable (A : Atlas J n)

/-- The interior estimate of C.11.2 in the charts, with a constant reference disc. -/
theorem square_estimate : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ i (f : ℂ → BallModel n) (z : ℂ) (s : ℝ), 0 < s →
      (∀ w ∈ ball z s, ContDiffAt ℝ ∞ f w) → (∀ w ∈ ball z s, ‖f w‖ < 1) →
      (∀ w ∈ ball z s, fderiv ℝ f w Complex.I = (A.chart i).j (f w) (fderiv ℝ f w 1)) →
      ∀ c : BallModel n, ‖c‖ < 1 → (∀ w ∈ ball z s, ‖f w - c‖ < ε) →
      ‖iteratedFDeriv ℝ (k + 1) (fun p => f (squareMap z s p)) localCentre‖ ≤
        C * Real.sqrt (∫ p in localSquare, ‖f (squareMap z s p) - c‖ ^ 2) := by
  obtain ⟨l0, l, hl, h⟩ := interiorEstimateClaim
  set S : ℕ → ℝ := fun m => ∑ q ∈ Finset.range (m + 1), A.Bj q with hSdef
  have hBj0 : ∀ q, 0 ≤ A.Bj q := fun q => zero_le_one.trans (A.one_le_Bj q)
  have hS : ∀ m q, q ≤ m → A.Bj q ≤ S m := fun m q hq =>
    Finset.single_le_sum (f := A.Bj) (fun k _ => hBj0 k) (Finset.mem_range.mpr (by omega))
  have hS1 : ∀ m, 1 ≤ S m := fun m => (A.one_le_Bj 0).trans (hS m 0 (Nat.zero_le _))
  have hSm : ∀ k, S l0 ≤ S (l k) := fun k =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (hl k) 1)) fun q _ _ => hBj0 q
  obtain ⟨ε, hε, h'⟩ := h n (S l0) (lt_of_lt_of_le one_pos (hS1 l0))
  refine ⟨ε, hε, fun k => ?_⟩
  obtain ⟨C, hC, h''⟩ := h' (k + 1) (S (l (k + 1))) (hSm (k + 1))
  refine ⟨C, hC, fun i f z s hs hf hf1 heq c hc hfc => ?_⟩
  set u : PlaneCoord → BallModel n := fun _ => c with hu
  have h12 : ball (0 : BallModel n) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have hunit : IsUnitBallStructure (A.chart i).j :=
    ⟨(A.chart i).j_smooth.mono h12, fun y hy v => (A.chart i).j_sq y (h12 hy) v⟩
  have hud : IsLocalDisc (A.chart i).j u :=
    ⟨fun _ _ => contDiffAt_const, fun _ _ => mem_ball_zero_iff.mpr hc,
      fun x _ => by simp [hu]⟩
  have hbounds : ∀ m, LocalDiscBounds (A.chart i).j u m (S m) := by
    intro m q hq
    refine ⟨fun y hy => (A.j_bound i q y (ball_subset_closedBall hy)).trans (hS m q hq),
      fun x _ => ?_⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [norm_iteratedFDeriv_zero]; exact hc.le.trans (hS1 m)
    · rw [hu, iteratedFDeriv_const_of_ne hq0.ne']
      simp only [Pi.zero_apply, norm_zero]
      exact zero_le_one.trans (hS1 m)
  have hsum : u + (fun p => f (squareMap z s p) - c) = fun p => f (squareMap z s p) := by
    funext p
    show c + (f (squareMap z s p) - c) = f (squareMap z s p)
    abel
  have hg : IsLocalDisc (A.chart i).j (fun p => f (squareMap z s p)) := by
    refine ⟨fun x hx => (hf _ (squareMap_mem z hs hx)).comp x (contDiff_squareMap z s).contDiffAt,
      fun x hx => mem_ball_zero_iff.mpr (hf1 _ (squareMap_mem z hs hx)), fun x hx => ?_⟩
    have hw := squareMap_mem z hs (interior_subset hx)
    have hd : DifferentiableAt ℝ f (squareMap z s x) :=
      (hf _ hw).differentiableAt (by exact_mod_cast le_top)
    rw [fderiv_comp_squareMap f z s x _ hd, fderiv_comp_squareMap f z s x _ hd,
      planeC_dir, planeC_dir]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, _root_.map_smul]
    rw [heq _ hw, (A.chart i).j_sq _ (mem_ball_zero_iff.mpr ((hf1 _ hw).trans (by norm_num)))]
    rw [smul_neg, add_neg_cancel]
  have hmain := h'' (A.chart i).j u hunit hud (hbounds l0) (hbounds (l (k + 1)))
    (fun p => f (squareMap z s p) - c) (fun x hx => hfc _ (squareMap_mem z hs hx))
    (by rw [hsum]; exact hg)
  rwa [iteratedFDeriv_sub_const'] at hmain

include A in
/-- The mean value bound when the energy density is already small. -/
theorem gradient_small : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ → X) (z : ℂ) (r : ℝ),
    0 < r → HolomorphicOn J u (ball z r) →
    (∀ w ∈ ball z r, energyDensity J u w ≤ η ^ 2 / r ^ 2) →
    energyDensity J u z ≤ C * (localEnergy J u (ball z r)).toReal / r ^ 2 := by
  obtain ⟨ε, hε, hest⟩ := A.square_estimate
  obtain ⟨C1, hC1, hC1'⟩ := hest 0
  obtain ⟨L, hL, hlip⟩ := A.lipschitz
  set ε' : ℝ := min (1 / 8) (ε / 3) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'2 : ε' ≤ ε / 3 := min_le_right _ _
  obtain ⟨α, hα, hst⟩ := A.stable hε'0
  have hBj : (0 : ℝ) ≤ 1 + A.Bj 0 := by linarith [A.one_le_Bj 0]
  have hBj' : (0 : ℝ) < 1 + A.Bj 0 := by linarith [A.one_le_Bj 0]
  set κ : ℝ := (1 + A.Bj 0) ^ 2 / A.low with hκ
  have hκ0 : 0 < κ := div_pos (pow_pos hBj' 2) A.low_pos
  have hup := A.up_pos
  refine ⟨α / (2 * L), by positivity, A.up * C1 ^ 2 * (4 * κ), by positivity,
    fun u z r hr hu hd => ?_⟩
  obtain ⟨i, y0, hy0, hψ⟩ := A.cover (u z)
  set c0 := A.chart i with hc0
  have hW : ∀ w ∈ ball z r, u w ∈ c0.W ∧ ‖c0.χ (u w) - y0‖ < ε' := by
    intro w hw
    refine hst i y0 (mem_closedBall_zero_iff.mpr (hy0.trans (by norm_num))) (u w) ?_
    rw [hψ]
    refine (hlip u z r _ hu hd w hw).trans_lt ?_
    have h1 : Real.sqrt ((α / (2 * L)) ^ 2 / r ^ 2) = α / (2 * L) / r := by
      rw [← div_pow, Real.sqrt_sq (by positivity)]
    have h2 : ‖w - z‖ < r := by rwa [← dist_eq_norm, ← mem_ball]
    rw [h1]
    calc L * (α / (2 * L) / r) * ‖w - z‖ = α / 2 * (‖w - z‖ / r) := by
          field_simp; ring
      _ ≤ α / 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hr).mpr h2.le) (by positivity)
      _ < α := by linarith
  obtain ⟨hs, heq, hdens⟩ := chart_map c0 isOpen_ball hu fun w hw => (hW w hw).1
  set f := c0.χ ∘ u with hf
  have hfW : ∀ w ∈ ball z r, ‖f w - y0‖ < ε' := fun w hw => (hW w hw).2
  have hfc : ∀ w ∈ ball z r, ContDiffAt ℝ ∞ f w := fun w hw =>
    hs.contDiffAt (isOpen_ball.mem_nhds hw)
  have hf1 : ∀ w ∈ ball z r, ‖f w‖ < 1 := fun w hw => by
    have h1 := norm_le_norm_add_norm_sub' (f w) y0
    have h2 := hfW w hw
    linarith
  set g : PlaneCoord → BallModel n := fun p => f (squareMap z r p) with hg
  have hgs : ∀ p ∈ localSquare, ContDiffAt ℝ ∞ g p := fun p hp =>
    (hfc _ (squareMap_mem z hr hp)).comp p (contDiff_squareMap z r).contDiffAt
  have hgc : ContinuousOn g localSquare := fun p hp =>
    (hgs p hp).continuousAt.continuousWithinAt
  set c : BallModel n := ∫ p in localSquare, g p with hc
  have hcy : ‖c - y0‖ ≤ ε' := by
    have hint : IntegrableOn g localSquare := hgc.integrableOn_compact isCompact_localSquare
    have e : c - y0 = ∫ p in localSquare, (g p - y0) := by
      rw [integral_sub hint (integrable_const _), integral_const, measure_univ,
        ENNReal.one_toReal, one_smul]
    rw [e]
    refine (norm_integral_le_of_norm_le_const (C := ε') ?_).trans_eq ?_
    · exact (ae_restrict_mem isCompact_localSquare.measurableSet).mono fun p hp =>
        (hfW _ (squareMap_mem z hr hp)).le
    · rw [measure_univ, ENNReal.one_toReal, mul_one]
  have hc1 : ‖c‖ < 1 := by
    have h1 := norm_le_norm_add_norm_sub' c y0
    linarith
  have hfcε : ∀ w ∈ ball z r, ‖f w - c‖ < ε := fun w hw => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (f w) y0 c
    have h2 := hfW w hw
    have h3 : ‖y0 - c‖ ≤ ε' := by rwa [norm_sub_rev]
    linarith
  have hmain := hC1' i f z r hr hfc hf1 heq c hc1 hfcε
  set I : ℝ := ∫ p in localSquare, energyDensity J u (squareMap z r p) with hI
  set En : ℝ := (localEnergy J u (ball z r)).toReal with hEn
  have hdc : ContinuousOn (fun p => energyDensity J u (squareMap z r p)) localSquare :=
    (A.continuousOn_energy isOpen_ball hu).comp (contDiff_squareMap z r).continuous.continuousOn
      fun p hp => squareMap_mem z hr hp
  have hdi : IntegrableOn (fun p => energyDensity J u (squareMap z r p)) localSquare :=
    hdc.integrableOn_compact isCompact_localSquare
  have hfin : localEnergy J u (ball z r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in ball z r,
      ENNReal.ofReal ((α / (2 * L)) ^ 2 / r ^ 2)) ?_ ?_
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    · exact setLIntegral_mono measurable_const fun w hw => ENNReal.ofReal_le_ofReal (hd w hw)
  have hIE : I ≤ r⁻¹ ^ 2 * En := by
    have h1 : ENNReal.ofReal I ≤ ENNReal.ofReal (r⁻¹ ^ 2) * localEnergy J u (ball z r) := by
      rw [hI, ofReal_integral_eq_lintegral_ofReal hdi
        (ae_of_all _ fun p => energyDensity_nonneg J u _)]
      exact lintegral_square_le (fun w => ENNReal.ofReal (energyDensity J u w)) z hr
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    have hI0 : 0 ≤ I := integral_nonneg fun p => energyDensity_nonneg J u _
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ r⁻¹ ^ 2 by positivity),
      ENNReal.toReal_ofReal hI0] at h2
  have hder : ∀ w ∈ ball z r, ‖fderiv ℝ f w‖ ^ 2 ≤ κ * energyDensity J u w := by
    intro w hw
    have h1 : ‖fderiv ℝ f w‖ ≤ (1 + A.Bj 0) * ‖fderiv ℝ f w 1‖ :=
      (norm_le_of_equation (c0.j (f w)) _ (heq w hw)).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (A.norm_j_le i (hf1 w hw).le) 1)
          (norm_nonneg _))
    have h2 : A.low * ‖fderiv ℝ f w 1‖ ^ 2 ≤ energyDensity J u w :=
      (A.low_le i (f w) (mem_closedBall_zero_iff.mpr (hf1 w hw).le) _).trans_eq (hdens w hw).symm
    have h3 : ‖fderiv ℝ f w 1‖ ^ 2 ≤ energyDensity J u w / A.low := by
      rw [le_div_iff₀ A.low_pos, mul_comm]; exact h2
    calc ‖fderiv ℝ f w‖ ^ 2 ≤ ((1 + A.Bj 0) * ‖fderiv ℝ f w 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + A.Bj 0) ^ 2 * ‖fderiv ℝ f w 1‖ ^ 2 := mul_pow _ _ _
      _ ≤ (1 + A.Bj 0) ^ 2 * (energyDensity J u w / A.low) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = κ * energyDensity J u w := by rw [hκ]; ring
  have hgder : ∀ (k : Fin 2), ∫ p in localSquare, ‖fderiv ℝ g p (planeDir k)‖ ^ 2 ≤ κ * En := by
    intro k
    have hcont : ContinuousOn (fun p => ‖fderiv ℝ g p (planeDir k)‖ ^ 2) localSquare := by
      intro p hp
      exact ((((hgs p hp).fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply
        contDiffAt_const).continuousAt.norm.pow 2).continuousWithinAt
    have hle : ∀ p ∈ localSquare, ‖fderiv ℝ g p (planeDir k)‖ ^ 2 ≤
        r ^ 2 * κ * energyDensity J u (squareMap z r p) := by
      intro p hp
      have hw := squareMap_mem z hr hp
      have hfd : DifferentiableAt ℝ f (squareMap z r p) :=
        (hfc _ hw).differentiableAt (by exact_mod_cast le_top)
      have h1 : ‖fderiv ℝ g p (planeDir k)‖ ≤ r * ‖fderiv ℝ f (squareMap z r p)‖ := by
        rw [hg, fderiv_comp_squareMap f z r p _ hfd]
        refine ((fderiv ℝ f (squareMap z r p)).le_opNorm _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hr.le, planeC.norm_map, norm_planeDir', mul_one,
          mul_comm]
      calc ‖fderiv ℝ g p (planeDir k)‖ ^ 2 ≤ (r * ‖fderiv ℝ f (squareMap z r p)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = r ^ 2 * ‖fderiv ℝ f (squareMap z r p)‖ ^ 2 := mul_pow _ _ _
        _ ≤ r ^ 2 * (κ * energyDensity J u (squareMap z r p)) :=
            mul_le_mul_of_nonneg_left (hder _ hw) (sq_nonneg _)
        _ = r ^ 2 * κ * energyDensity J u (squareMap z r p) := by ring
    calc ∫ p in localSquare, ‖fderiv ℝ g p (planeDir k)‖ ^ 2
        ≤ ∫ p in localSquare, r ^ 2 * κ * energyDensity J u (squareMap z r p) :=
          setIntegral_mono_on (hcont.integrableOn_compact isCompact_localSquare)
            (hdi.const_mul _) isCompact_localSquare.measurableSet hle
      _ = r ^ 2 * κ * I := by rw [integral_mul_left, ← hI]
      _ ≤ r ^ 2 * κ * (r⁻¹ ^ 2 * En) :=
          mul_le_mul_of_nonneg_left hIE (by positivity)
      _ = κ * En := by field_simp; ring
  have hEn0 : 0 ≤ En := ENNReal.toReal_nonneg
  have hL2 : ∫ p in localSquare, ‖g p - c‖ ^ 2 ≤ 4 * κ * En := by
    refine (poincare g hgs).trans ?_
    have h0 := hgder 0
    have h1 := hgder 1
    linarith
  have hbound : ‖iteratedFDeriv ℝ 1 g localCentre‖ ≤ C1 * Real.sqrt (4 * κ * En) :=
    hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2) hC1.le)
  have hz : z ∈ ball z r := mem_ball_self hr
  have hfz : r * ‖fderiv ℝ f z 1‖ ≤ C1 * Real.sqrt (4 * κ * En) := by
    refine le_trans ?_ hbound
    have h1 : ‖iteratedFDeriv ℝ 1 g localCentre‖ = ‖fderiv ℝ g localCentre‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
    have h2 : fderiv ℝ g localCentre (planeDir 0) = r • fderiv ℝ f z 1 := by
      have hfd : DifferentiableAt ℝ f (squareMap z r localCentre) := by
        rw [squareMap_centre]
        exact (hfc z hz).differentiableAt (by exact_mod_cast le_top)
      rw [hg, fderiv_comp_squareMap f z r localCentre _ hfd, squareMap_centre, planeC_dir]
      simp only [Matrix.cons_val_zero, _root_.map_smul]
    have h3 := (fderiv ℝ g localCentre).le_opNorm (planeDir 0)
    rw [h2, norm_smul, Real.norm_of_nonneg hr.le, norm_planeDir', mul_one] at h3
    rw [h1]
    exact h3
  have hsq : (r * ‖fderiv ℝ f z 1‖) ^ 2 ≤ C1 ^ 2 * (4 * κ * En) := by
    have h := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) hfz 2
    rwa [mul_pow C1, Real.sq_sqrt (by positivity)] at h
  have hdz : energyDensity J u z ≤ A.up * ‖fderiv ℝ f z 1‖ ^ 2 :=
    (hdens z hz).le.trans (A.le_up i (f z) (mem_closedBall_zero_iff.mpr (hf1 z hz).le) _)
  rw [le_div_iff₀ (pow_pos hr 2)]
  calc energyDensity J u z * r ^ 2 ≤ A.up * ‖fderiv ℝ f z 1‖ ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right hdz (sq_nonneg _)
    _ = A.up * (r * ‖fderiv ℝ f z 1‖) ^ 2 := by ring
    _ ≤ A.up * (C1 ^ 2 * (4 * κ * En)) := mul_le_mul_of_nonneg_left hsq A.up_pos.le
    _ = A.up * C1 ^ 2 * (4 * κ) * En := by ring

end Atlas

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
