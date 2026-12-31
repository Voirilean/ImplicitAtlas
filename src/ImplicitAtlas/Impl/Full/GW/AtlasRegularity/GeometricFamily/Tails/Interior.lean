import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Estimate

/-!
# Uniform interior estimates for perturbed pseudoholomorphic discs

The graph of a solution of `∂_y f = J(f) ∂_x f + N(p, z, f)` is holomorphic for
an almost complex structure on `ℂ × V`. After an affine rescaling this reduces
to the interior estimate in the unit ball.
-/

noncomputable section
open scoped ContDiff Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir localSquare localCentre
  IsUnitBallStructure IsLocalDisc LocalDiscBounds)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
  (planeC_dir squareMap squareMap_centre contDiff_squareMap squareMap_mem fderiv_comp_squareMap
   norm_iteratedFDeriv_le_square iteratedFDeriv_sub_const')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (interiorEstimateClaim isCompact_localSquare)

/-- The interior estimate with the zero reference disc, uniform over all
structures whose jets obey a given sequence of bounds. -/
theorem disc_estimate (n : ℕ) (B : ℕ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ j : BallModel n → BallModel n →L[ℝ] BallModel n, IsUnitBallStructure j →
      (∀ m, ∀ q ∈ ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j q‖ ≤ B m) →
      ∀ g : ℂ → BallModel n, ∀ s : ℝ, 0 < s →
      (∀ z ∈ ball (0:ℂ) s, ContDiffAt ℝ ∞ g z) → (∀ z ∈ ball (0:ℂ) s, ‖g z‖ < min ε 1) →
      (∀ z ∈ ball (0:ℂ) s, fderiv ℝ g z Complex.I = j (g z) (fderiv ℝ g z 1)) →
      ‖iteratedFDeriv ℝ (k + 1) (fun p => g (squareMap 0 s p)) localCentre‖ ≤ C := by
  obtain ⟨l0, l, hl, h⟩ := interiorEstimateClaim
  set S : ℕ → ℝ := fun m => 1 + ∑ q ∈ Finset.range (m + 1), |B q| with hSdef
  have hS1 : ∀ m, 1 ≤ S m := fun m => le_add_of_nonneg_right
    (Finset.sum_nonneg fun q _ => abs_nonneg _)
  have hS : ∀ m q, q ≤ m → B q ≤ S m := fun m q hq => by
    have h1 : |B q| ≤ ∑ q ∈ Finset.range (m + 1), |B q| :=
      Finset.single_le_sum (f := fun q => |B q|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    exact (le_abs_self _).trans (h1.trans (le_add_of_nonneg_left zero_le_one))
  have hSm : ∀ k, S l0 ≤ S (l k) := fun k => by
    simp only [hSdef]
    exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (hl k) 1)) fun q _ _ => abs_nonneg _) 1
  obtain ⟨ε, hε, h'⟩ := h n (S l0) (lt_of_lt_of_le one_pos (hS1 l0))
  refine ⟨ε, hε, fun k => ?_⟩
  obtain ⟨C, hC, h''⟩ := h' (k + 1) (S (l (k + 1))) (hSm (k + 1))
  refine ⟨C, hC, fun j hj hjB g s hs hg hg1 heq => ?_⟩
  set u : PlaneCoord → BallModel n := fun _ => 0 with hu
  set ξ : PlaneCoord → BallModel n := fun p => g (squareMap 0 s p) with hξ
  have hud : IsLocalDisc j u :=
    ⟨fun _ _ => contDiffAt_const, fun _ _ => mem_ball_self one_pos,
      fun x _ => by simp [hu]⟩
  have hbounds : ∀ m, LocalDiscBounds j u m (S m) := by
    intro m q hq
    refine ⟨fun y hy => (hjB q y hy).trans (hS m q hq), fun x _ => ?_⟩
    have h0 : (0:ℝ) ≤ S m := zero_le_one.trans (hS1 m)
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [norm_iteratedFDeriv_zero]; simpa [hu] using h0
    · rw [hu, iteratedFDeriv_const_of_ne hq0.ne']
      simpa only [Pi.zero_apply, norm_zero] using h0
  have hsm : ∀ p ∈ localSquare, squareMap 0 s p ∈ ball (0:ℂ) s :=
    fun p hp => squareMap_mem 0 hs hp
  have h1ball : ∀ z ∈ ball (0:ℂ) s, g z ∈ ball (0 : BallModel n) 1 := fun z hz =>
    mem_ball_zero_iff.mpr ((hg1 z hz).trans_le (min_le_right _ _))
  have hloc : IsLocalDisc j ξ := by
    refine ⟨fun x hx => (hg _ (hsm x hx)).comp x (contDiff_squareMap 0 s).contDiffAt,
      fun x hx => h1ball _ (hsm x hx), fun x hx => ?_⟩
    have hw := hsm x (interior_subset hx)
    have hd : DifferentiableAt ℝ g (squareMap 0 s x) :=
      (hg _ hw).differentiableAt (by exact_mod_cast le_top)
    rw [hξ, fderiv_comp_squareMap g 0 s x _ hd, fderiv_comp_squareMap g 0 s x _ hd,
      planeC_dir, planeC_dir]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, _root_.map_smul]
    rw [heq _ hw, hj.2 _ (h1ball _ hw), smul_neg, add_neg_cancel]
  have hsum : u + ξ = ξ := by funext p; simp [hu]
  have hmain := h'' j u hj hud (hbounds l0) (hbounds (l (k + 1))) ξ
    (fun x hx => (hg1 _ (hsm x hx)).trans_le (min_le_left _ _)) (by rwa [hsum])
  have hint : ∫ x in localSquare, ‖ξ x‖ ^ 2 ≤ 1 := by
    refine (Real.le_norm_self _).trans
      ((norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq ?_)
    · refine (ae_restrict_mem isCompact_localSquare.measurableSet).mono fun x hx => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (h1ball _ (hsm x hx))).le
    · rw [measure_univ, ENNReal.one_toReal, mul_one]
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hint).trans_eq Real.sqrt_one) hC.le).trans_eq (mul_one C))

/-- Partial derivatives of a smooth map are bounded by its full derivatives. -/
lemma norm_iteratedFDeriv_partial {F1 F2 W : Type} [NormedAddCommGroup F1] [NormedSpace ℝ F1]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F1 × F2 → W} {O : Set (F1 × F2)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (a : F1) (q : F2) (h : (a, q) ∈ O) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => G (a, z)) q‖ ≤ ‖iteratedFDeriv ℝ m G (a, q)‖ := by
  let i := ContinuousLinearMap.inr ℝ F1 F2
  have hc : ∀ z : F2, ((a, 0) : F1 × F2) + i z = (a, z) := fun z => by simp [i]
  have hO' : IsOpen ((fun z : F1 × F2 => (a, 0) + z) ⁻¹' O) :=
    hO.preimage (continuous_const.add continuous_id)
  have hH : ContDiffOn ℝ ∞ (fun z : F1 × F2 => G ((a, 0) + z))
      ((fun z : F1 × F2 => (a, 0) + z) ⁻¹' O) :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have e1 : (fun z => G (a, z)) = (fun z : F1 × F2 => G ((a, 0) + z)) ∘ i := by
    funext z; simp only [Function.comp_apply, hc]
  have hq : i q ∈ (fun z : F1 × F2 => (a, 0) + z) ⁻¹' O := by
    show (a, 0) + i q ∈ O
    rwa [hc]
  have e2 := i.iteratedFDerivWithin_comp_right hH hO'.uniqueDiffOn
    (hO'.preimage i.continuous).uniqueDiffOn hq (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m (hO'.preimage i.continuous) hq,
    iteratedFDerivWithin_of_isOpen m hO' hq, iteratedFDeriv_comp_add_left, hc] at e2
  rw [e1, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_)
  exact i.opNorm_le_bound zero_le_one fun z => by simp [i, Prod.norm_def]

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The almost complex structure on `ℂ × V` whose holomorphic graphs are the
solutions of the perturbed equation. -/
def graphJ (A : V →L[ℝ] V) (a : V) : ℂ × V →L[ℝ] ℂ × V :=
  (ContinuousLinearMap.inl ℝ ℂ V).comp
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ V)) +
    (ContinuousLinearMap.inr ℝ ℂ V).comp
      (A.comp (ContinuousLinearMap.snd ℝ ℂ V) +
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ V)).smulRight a -
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ V)).smulRight (A a))

omit [FiniteDimensional ℝ V] in
lemma graphJ_apply (A : V →L[ℝ] V) (a : V) (w : ℂ) (v : V) :
    graphJ A a (w, v) = (Complex.I * w, A v + w.re • a - w.im • A a) := by
  simp [graphJ]

omit [FiniteDimensional ℝ V] in
lemma graphJ_sq {A : V →L[ℝ] V} (hA : ∀ v, A (A v) = -v) (a : V) (x : ℂ × V) :
    graphJ A a (graphJ A a x) = -x := by
  obtain ⟨w, v⟩ := x
  rw [graphJ_apply, graphJ_apply]
  refine Prod.ext ?_ ?_
  · show Complex.I * (Complex.I * w) = -w
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  · show A (A v + w.re • a - w.im • A a) + (Complex.I * w).re • a - (Complex.I * w).im • A a = -v
    rw [Complex.I_mul_re, Complex.I_mul_im, _root_.map_sub, _root_.map_add, _root_.map_smul,
      _root_.map_smul, hA, hA]
    simp only [neg_smul, smul_neg]
    abel

omit [FiniteDimensional ℝ V] in
lemma contDiffOn_graphJ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
    {A : F → V →L[ℝ] V} {a : F → V} (hA : ContDiffOn ℝ ∞ A s) (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun q => graphJ (A q) (a q)) s := by
  unfold graphJ
  refine contDiffOn_const.add (contDiffOn_const.clm_comp ?_)
  exact ((hA.clm_comp contDiffOn_const).add (contDiffOn_const.smulRight ha)).sub
    (contDiffOn_const.smulRight (hA.clm_apply ha))

set_option maxHeartbeats 1600000 in
/-- Interior bounds of every order for perturbed pseudoholomorphic discs which
stay close to a point, uniformly in the centre and in the parameter of the
perturbation. The radius `r` of the disc may be much smaller than the
oscillation tolerance `η`; only the constants depend on it. -/
theorem uniform_interior
    {J : V → V →L[ℝ] V} {Q : Set V} (hQ : IsOpen Q) (hJ : ContDiffOn ℝ ∞ J Q)
    (hJ2 : ∀ y ∈ Q, ∀ v, J y (J y v) = -v)
    {N : P × ℂ × V → V} {U : Set (P × ℂ × V)} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    {p0 : P} {x0 : ℂ} {y0 : V} (h0 : (p0, x0, y0) ∈ U) (hy0 : y0 ∈ Q) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r ≤ η → ∀ k : ℕ, ∃ C : ℝ, ∀ p ∈ ball p0 η,
      ∀ x ∈ ball x0 η, ∀ f : ℂ → V,
      (∀ w ∈ ball x r, ContDiffAt ℝ ∞ f w) → (∀ w ∈ ball x r, ‖f w - y0‖ < η) →
      (∀ w ∈ ball x r, fderiv ℝ f w Complex.I = J (f w) (fderiv ℝ f w 1) + N (p, w, f w)) →
      ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have heven : Even (Module.finrank ℝ V) := by
    have h1 : (J y0 : V →ₗ[ℝ] V) ∘ₗ (J y0 : V →ₗ[ℝ] V) = (-1 : ℝ) • LinearMap.id := by
      ext v; simp [hJ2 y0 hy0 v]
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at h2
    rcases Nat.even_or_odd (Module.finrank ℝ V) with h | h
    · exact h
    · rw [h.neg_one_pow] at h2
      nlinarith [mul_self_nonneg (LinearMap.det (J y0 : V →ₗ[ℝ] V))]
  obtain ⟨d, hd⟩ := heven
  have hdim : Module.finrank ℝ (BallModel (d + 1)) = Module.finrank ℝ (ℂ × V) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex, hd]
    ring
  let L : BallModel (d + 1) ≃L[ℝ] ℂ × V := ContinuousLinearEquiv.ofFinrankEq hdim
  let L' : BallModel (d + 1) →L[ℝ] ℂ × V := (L : BallModel (d + 1) →L[ℝ] ℂ × V)
  let Li : ℂ × V →L[ℝ] BallModel (d + 1) := (L.symm : ℂ × V →L[ℝ] BallModel (d + 1))
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp hU _ h0
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp hQ _ hy0
  set δ : ℝ := min δ1 δ2 / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos (lt_min hδ1 hδ2) two_pos
  have hδ1' : δ < δ1 := by
    have := min_le_left δ1 δ2
    rw [hδdef]; linarith [lt_min hδ1 hδ2]
  have hδ2' : δ < δ2 := by
    have := min_le_right δ1 δ2
    rw [hδdef]; linarith [lt_min hδ1 hδ2]
  set ρ : ℝ := δ / (4 * (‖L'‖ + 1)) with hρdef
  have hL1 : 0 < ‖L'‖ + 1 := by positivity
  have hρ : 0 < ρ := div_pos hδ (mul_pos (by norm_num) hL1)
  have hρL : ∀ q : BallModel (d + 1), ‖q‖ ≤ 1 → ‖ρ • L q‖ ≤ δ / 4 := by
    intro q hq
    have h1 : ‖L q‖ ≤ ‖L'‖ + 1 :=
      (L'.le_opNorm q).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans
        (le_add_of_nonneg_right zero_le_one))
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    refine (mul_le_mul_of_nonneg_left h1 hρ.le).trans_eq ?_
    rw [hρdef]; field_simp; ring
  let Φ : (P × ℂ) × BallModel (d + 1) → P × ℂ × V := fun a =>
    (a.1.1, a.1.2 + ρ • (L a.2).1, y0 + ρ • (L a.2).2)
  have hΦs : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ (fun a : (P × ℂ) × BallModel (d + 1) => L a.2) :=
      L'.contDiff.comp contDiff_snd
    exact (contDiff_fst.comp contDiff_fst).prod
      (((contDiff_snd.comp contDiff_fst).add ((contDiff_fst.comp h1).const_smul ρ)).prod
        (contDiff_const.add ((contDiff_snd.comp h1).const_smul ρ)))
  let Tc : (ℂ × V →L[ℝ] ℂ × V) →L[ℝ] (BallModel (d + 1) →L[ℝ] BallModel (d + 1)) :=
    (ContinuousLinearMap.compL ℝ (BallModel (d + 1)) (ℂ × V) (BallModel (d + 1)) Li).comp
      ((ContinuousLinearMap.compL ℝ (BallModel (d + 1)) (ℂ × V) (ℂ × V)).flip L')
  let G : (P × ℂ) × BallModel (d + 1) → BallModel (d + 1) →L[ℝ] BallModel (d + 1) := fun a =>
    Tc (graphJ (J (Φ a).2.2) (N (Φ a)))
  set O : Set ((P × ℂ) × BallModel (d + 1)) := Φ ⁻¹' U ∩ (fun a => (Φ a).2.2) ⁻¹' Q with hOdef
  have hOo : IsOpen O :=
    (hU.preimage hΦs.continuous).inter
      (hQ.preimage (continuous_snd.comp (continuous_snd.comp hΦs.continuous)))
  have hG : ContDiffOn ℝ ∞ G O := by
    refine Tc.contDiff.comp_contDiffOn (contDiffOn_graphJ ?_ ?_)
    · exact hJ.comp (contDiff_snd.comp (contDiff_snd.comp hΦs)).contDiffOn fun a ha => ha.2
    · exact hN.comp hΦs.contDiffOn fun a ha => ha.1
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  set K : Set ((P × ℂ) × BallModel (d + 1)) :=
    (closedBall p0 (δ / 2) ×ˢ closedBall x0 (δ / 2)) ×ˢ closedBall 0 1 with hKdef
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hKO : K ⊆ O := by
    rintro ⟨⟨p, x⟩, q⟩ ⟨⟨hp, hx⟩, hq⟩
    rw [mem_closedBall] at hp hx
    rw [mem_closedBall_zero_iff] at hq
    have h4 := hρL q hq
    have h5 : ‖ρ • (L q).1‖ ≤ δ / 4 := (norm_fst_le (ρ • L q)).trans h4
    have h6 : ‖ρ • (L q).2‖ ≤ δ / 4 := (norm_snd_le (ρ • L q)).trans h4
    have h7 : dist (y0 + ρ • (L q).2) y0 ≤ δ / 4 := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h6
    refine ⟨hball1 ?_, hball2 ?_⟩
    · rw [mem_ball]
      refine max_lt (by dsimp only [Φ]; linarith) (max_lt ?_ (by dsimp only [Φ]; linarith))
      have h8 := dist_triangle (x + ρ • (L q).1) x x0
      rw [dist_eq_norm (x + ρ • (L q).1) x, add_sub_cancel_left] at h8
      dsimp only [Φ]
      linarith
    · rw [mem_ball]
      dsimp only [Φ]
      linarith
  have hbd : ∀ m : ℕ, ∃ b : ℝ, ∀ a ∈ K, ‖iteratedFDeriv ℝ m G a‖ ≤ b := by
    intro m
    have hc : ContinuousOn (iteratedFDeriv ℝ m G) O :=
      (hG.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
        hOo.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen m hOo).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKO)
  choose B hB using hbd
  obtain ⟨ε, hε, hest⟩ := disc_estimate (d + 1) B
  set s : ℝ := min ε 1 / (‖Li‖ + 1) with hsdef
  have hLi : 0 < ‖Li‖ + 1 := by positivity
  have hs : 0 < s := div_pos (lt_min hε one_pos) hLi
  set η : ℝ := min (ρ * s) (δ / 2) with hηdef
  have hη : 0 < η := lt_min (mul_pos hρ hs) (half_pos hδ)
  set τ : ℝ := η / ρ with hτdef
  have hρτ : ρ * τ = η := by rw [hτdef]; field_simp
  have hτs : τ ≤ s := by
    rw [hτdef, div_le_iff₀ hρ, mul_comm]; exact min_le_left _ _
  refine ⟨η, hη, fun r hr hrη k => ?_⟩
  set σ : ℝ := r / ρ with hσdef
  have hσ : 0 < σ := div_pos hr hρ
  have hρσ : ρ * σ = r := by rw [hσdef]; field_simp
  have hστ : σ ≤ τ := div_le_div_of_nonneg_right hrη hρ.le
  cases k with
  | zero =>
    refine ⟨‖y0‖ + η, fun p _ x _ f _ hf1 _ => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have h1 := norm_le_norm_add_norm_sub' (f x) y0
    have h2 := hf1 x (mem_ball_self hr)
    linarith
  | succ k =>
    obtain ⟨Ck, hCk, hk⟩ := hest k
    let A : BallModel (d + 1) →L[ℝ] V := (ContinuousLinearMap.snd ℝ ℂ V).comp L'
    refine ⟨(ρ * σ)⁻¹ ^ (k + 1) * (‖ρ • A‖ * Ck), fun p hp x hx f hf hf1 heq => ?_⟩
    have hηδ : η ≤ δ / 2 := min_le_right _ _
    have hpK : p ∈ closedBall p0 (δ / 2) := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hηδ)) hp
    have hxK : x ∈ closedBall x0 (δ / 2) := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hηδ)) hx
    set j : BallModel (d + 1) → BallModel (d + 1) →L[ℝ] BallModel (d + 1) :=
      fun q => G ((p, x), q) with hjdef
    have hmemK : ∀ q ∈ ball (0 : BallModel (d + 1)) 1, ((p, x), q) ∈ K := fun q hq =>
      ⟨⟨hpK, hxK⟩, ball_subset_closedBall hq⟩
    have hj : ∀ q w, j q w =
        Li (graphJ (J (Φ ((p, x), q)).2.2) (N (Φ ((p, x), q))) (L w)) := fun _ _ => rfl
    have hunit : IsUnitBallStructure j := by
      refine ⟨hG.comp (contDiff_const.prod contDiff_id).contDiffOn
        fun q hq => hKO (hmemK q hq), fun q hq w => ?_⟩
      have hy : (Φ ((p, x), q)).2.2 ∈ Q := (hKO (hmemK q hq)).2
      rw [hj, hj, show ∀ a, L (Li a) = a from fun a => L.apply_symm_apply a,
        graphJ_sq (hJ2 _ hy), _root_.map_neg]
      exact congrArg Neg.neg (L.symm_apply_apply w)
    have hjB : ∀ m, ∀ q ∈ ball (0 : BallModel (d + 1)) 1, ‖iteratedFDeriv ℝ m j q‖ ≤ B m :=
      fun m q hq => (norm_iteratedFDeriv_partial hOo hG (p, x) q (hKO (hmemK q hq)) m).trans
        (hB m _ (hmemK q hq))
    obtain ⟨g, hgdef⟩ : ∃ g : ℂ → BallModel (d + 1),
        g = fun z => Li (z, ρ⁻¹ • (f (x + ρ • z) - y0)) := ⟨_, rfl⟩
    have hρz : ∀ z ∈ ball (0:ℂ) σ, x + ρ • z ∈ ball x r := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le,
        ← hρσ]
      exact mul_lt_mul_of_pos_left hz hρ
    have hgs : ∀ z ∈ ball (0:ℂ) σ, ContDiffAt ℝ ∞ g z := by
      intro z hz
      have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => x + ρ • z) z :=
        contDiffAt_const.add (contDiffAt_id.const_smul ρ)
      have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => f (x + ρ • z)) z := (hf _ (hρz z hz)).comp z h1
      have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => ((z, ρ⁻¹ • (f (x + ρ • z) - y0)) : ℂ × V)) z :=
        contDiffAt_id.prod ((h2.sub contDiffAt_const).const_smul ρ⁻¹)
      rw [hgdef]
      exact Li.contDiff.contDiffAt.comp z h3
    have hg1 : ∀ z ∈ ball (0:ℂ) σ, ‖g z‖ < min ε 1 := by
      intro z hz
      rw [hgdef]
      have h2 : ‖ρ⁻¹ • (f (x + ρ • z) - y0)‖ ≤ τ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ, hρτ]
        exact (hf1 _ (hρz z hz)).le
      have h3 : ‖((z, ρ⁻¹ • (f (x + ρ • z) - y0)) : ℂ × V)‖ ≤ τ :=
        max_le ((mem_ball_zero_iff.mp hz).le.trans hστ) h2
      have h4 : ‖Li‖ * s < min ε 1 := by
        have : (‖Li‖ + 1) * s = min ε 1 := by rw [hsdef]; field_simp
        nlinarith
      exact ((Li.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (h3.trans hτs) (norm_nonneg _))).trans_lt h4
    have hder : ∀ z ∈ ball (0:ℂ) σ, ∀ v, fderiv ℝ g z v = Li (v, fderiv ℝ f (x + ρ • z) v) := by
      intro z hz v
      have hfd := ((hf _ (hρz z hz)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
      have h1 : HasFDerivAt (fun z : ℂ => x + ρ • z) (ρ • ContinuousLinearMap.id ℝ ℂ) z :=
        ((hasFDerivAt_id z).const_smul ρ).const_add x
      have h2 := ((hfd.comp z h1).sub_const y0).const_smul ρ⁻¹
      have h3 := Li.hasFDerivAt.comp z ((hasFDerivAt_id z).prod h2)
      have h4 : fderiv ℝ g z = Li.comp ((ContinuousLinearMap.id ℝ ℂ).prod
          (ρ⁻¹ • (fderiv ℝ f (x + ρ • z)).comp (ρ • ContinuousLinearMap.id ℝ ℂ))) := by
        rw [hgdef]; exact h3.fderiv
      rw [h4]
      simp [hρ.ne']
    have hΦg : ∀ z : ℂ, Φ ((p, x), g z) = (p, x + ρ • z, f (x + ρ • z)) := by
      intro z
      have hL : L (g z) = (z, ρ⁻¹ • (f (x + ρ • z) - y0)) := by
        rw [hgdef]; exact L.apply_symm_apply _
      simp only [Φ, hL, smul_inv_smul₀ hρ.ne', add_sub_cancel]
    have hgeq : ∀ z ∈ ball (0:ℂ) σ, fderiv ℝ g z Complex.I = j (g z) (fderiv ℝ g z 1) := by
      intro z hz
      rw [hder z hz, hder z hz, hj, hΦg,
        show L (Li (1, fderiv ℝ f (x + ρ • z) 1)) = (1, fderiv ℝ f (x + ρ • z) 1) from
          L.apply_symm_apply _, graphJ_apply, heq _ (hρz z hz)]
      simp
    have hmain := hk j hunit hjB g σ hσ hgs hg1 hgeq
    refine (norm_iteratedFDeriv_le_square f x (mul_pos hρ hσ) (k + 1)).trans ?_
    have hfun : (fun p' => f (squareMap x (ρ * σ) p') - y0) =
        (ρ • A) ∘ (fun p' => g (squareMap 0 σ p')) := by
      funext p'
      have e : squareMap x (ρ * σ) p' = x + ρ • squareMap 0 σ p' := by
        simp [squareMap, smul_smul]
        ring
      have hL : L (g (squareMap 0 σ p')) = (squareMap 0 σ p',
          ρ⁻¹ • (f (x + ρ • squareMap 0 σ p') - y0)) := by
        rw [hgdef]; exact L.apply_symm_apply _
      show _ = ρ • (L (g (squareMap 0 σ p'))).2
      rw [hL, e, smul_inv_smul₀ hρ.ne']
    have hcd : ContDiffAt ℝ ∞ (fun p' => g (squareMap 0 σ p')) localCentre := by
      refine (hgs _ ?_).comp localCentre (contDiff_squareMap 0 σ).contDiffAt
      rw [squareMap_centre]; exact mem_ball_self hσ
    rw [← iteratedFDeriv_sub_const' (fun p' => f (squareMap x (ρ * σ) p')) y0 k localCentre, hfun,
      (ρ • A).iteratedFDeriv_comp_left hcd (by exact_mod_cast le_top)]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left hmain (norm_nonneg _))) (by positivity)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
