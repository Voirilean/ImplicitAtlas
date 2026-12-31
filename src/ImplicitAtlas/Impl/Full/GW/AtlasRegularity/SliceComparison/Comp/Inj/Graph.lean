import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Estimate
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Smooth

/-!
# `C¹` convergence for perturbed `J`-holomorphic discs

Gromov's graph trick: a solution of `∂ₓF + J(F) ∂ᵧF = H(z, F, p)` is turned into a
`J̃`-holomorphic disc `z ↦ (z, F z)`. The integrated interior estimate then gives uniform
second derivative bounds, and interpolation upgrades `C⁰` to `C¹` convergence.
-/

noncomputable section
open scoped ContDiff Topology
open Filter Metric Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Graph

open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir localSquare localCentre
  IsUnitBallStructure IsLocalDisc LocalDiscBounds DiscInteriorEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
  (interiorEstimateClaim isCompact_localSquare)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
  (planeC planeC_dir squareMap squareMap_mem contDiff_squareMap fderiv_comp_squareMap
    norm_iteratedFDeriv_le_square norm_fderiv_le_interpolation)

abbrev Pair (n : ℕ) := WithLp 2 (ℂ × BallModel n)

theorem finrank_pair (n : ℕ) : Module.finrank ℝ (Pair n) = 2 * (n + 1) := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × BallModel n)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  ring

instance (n : ℕ) : FiniteDimensional ℝ (Pair n) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (ℂ × BallModel n)).symm

def isoPair (n : ℕ) : BallModel (n + 1) ≃ₗᵢ[ℝ] Pair n :=
  ((stdOrthonormalBasis ℝ (Pair n)).reindex (finCongr (finrank_pair n))).repr.symm

/-- The coordinates `(z, y)` on the ball model of one dimension higher. -/
def coords (n : ℕ) : BallModel (n + 1) ≃L[ℝ] ℂ × BallModel n :=
  (isoPair n).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ (BallModel n))

theorem norm_sq_coords (n : ℕ) (x : BallModel (n + 1)) :
    ‖x‖ ^ 2 = ‖(coords n x).1‖ ^ 2 + ‖(coords n x).2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (isoPair n x)
  rw [(isoPair n).norm_map] at h
  exact h

theorem norm_coords_symm_le (n : ℕ) (a : ℂ) (b : BallModel n) :
    ‖(coords n).symm (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have h := norm_sq_coords n ((coords n).symm (a, b))
  rw [(coords n).apply_symm_apply] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  rw [h]
  nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg b)]

theorem norm_snd_coords_le (n : ℕ) (x : BallModel (n + 1)) : ‖(coords n x).2‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_sq_coords n x]
  nlinarith [sq_nonneg ‖(coords n x).1‖]

/-- The block matrix `[[i, 0], [A_h, A]]` with `A_h a = -(a.re • A h + a.im • h)`. -/
def blockT {n : ℕ} (A : BallModel n →L[ℝ] BallModel n) (h : BallModel n) :
    (ℂ × BallModel n) →L[ℝ] ℂ × BallModel n :=
  (ContinuousLinearMap.inl ℝ ℂ (BallModel n)).comp
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ (BallModel n))) +
    (ContinuousLinearMap.inr ℝ ℂ (BallModel n)).comp
      (A.comp (ContinuousLinearMap.snd ℝ ℂ (BallModel n)) -
        (ContinuousLinearMap.smulRightL ℝ (ℂ × BallModel n) (BallModel n)
            (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (BallModel n))) (A h) +
          ContinuousLinearMap.smulRightL ℝ (ℂ × BallModel n) (BallModel n)
            (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (BallModel n))) h))

theorem blockT_apply {n : ℕ} (A : BallModel n →L[ℝ] BallModel n) (h : BallModel n) (a : ℂ)
    (b : BallModel n) :
    blockT A h (a, b) = (Complex.I * a, A b - (a.re • A h + a.im • h)) := by
  refine Prod.ext ?_ ?_
  · simp [blockT]
  · simp [blockT]
    rfl

theorem blockT_sq {n : ℕ} (A : BallModel n →L[ℝ] BallModel n) (h : BallModel n)
    (hA : ∀ v, A (A v) = -v) (q : ℂ × BallModel n) : blockT A h (blockT A h q) = -q := by
  obtain ⟨a, b⟩ := q
  rw [blockT_apply, blockT_apply]
  refine Prod.ext ?_ ?_
  · show Complex.I * (Complex.I * a) = -a
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  · show A (A b - (a.re • A h + a.im • h)) -
      ((Complex.I * a).re • A h + (Complex.I * a).im • h) = -b
    simp only [map_sub, map_add, ContinuousLinearMap.map_smul, hA, Complex.I_mul_re,
      Complex.I_mul_im]
    module

theorem contDiffOn_blockT {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → BallModel n →L[ℝ] BallModel n} {g : E → BallModel n}
    (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun x => blockT (f x) (g x)) S := by
  unfold blockT
  refine contDiffOn_const.add (contDiffOn_const.clm_comp
    ((hf.clm_comp contDiffOn_const).sub (ContDiffOn.add ?_ ?_)))
  · exact (ContinuousLinearMap.smulRightL ℝ (ℂ × BallModel n) (BallModel n)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (BallModel n)))).contDiff.comp_contDiffOn
      (hf.clm_apply hg)
  · exact (ContinuousLinearMap.smulRightL ℝ (ℂ × BallModel n) (BallModel n)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (BallModel n)))).contDiff.comp_contDiffOn
      hg

/-- Derivative bounds for the rescaled slices `x ↦ G (R • x, p)`. -/
theorem norm_iteratedFDeriv_slice {W V Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (G : W × Q → V) {O : Set (W × Q)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (p : Q) {x : W} (hx : (R • x, p) ∈ O) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => G (R • y, p)) x‖ ≤ ‖iteratedFDeriv ℝ m G (R • x, p)‖ := by
  set L : W →L[ℝ] W × Q := R • ContinuousLinearMap.inl ℝ W Q with hL
  set g : W × Q → V := fun q => G ((0, p) + q) with hg
  set s : Set (W × Q) := (fun q => ((0 : W), p) + q) ⁻¹' O with hs
  have hso : IsOpen s := hO.preimage (continuous_const.add continuous_id)
  have hLx : ((0 : W), p) + L x = (R • x, p) := by
    simp [hL, Prod.ext_iff]
  have hxs : L x ∈ s := by rw [hs, mem_preimage, hLx]; exact hx
  have hfun : (fun y => G (R • y, p)) = g ∘ L := by
    funext y
    show G (R • y, p) = G ((0, p) + L y)
    congr 1
    simp [hL, Prod.ext_iff]
  have hgs : ContDiffOn ℝ ∞ g s :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hLo : IsOpen (L ⁻¹' s) := hso.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hgs hso.uniqueDiffOn hLo.uniqueDiffOn hxs
    (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hLo hxs, iteratedFDerivWithin_of_isOpen m hso hxs] at h1
  rw [hfun, h1, hg, iteratedFDeriv_comp_add_left, hLx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  have : ‖L y‖ = R * ‖y‖ := by
    simp [hL, Prod.norm_def, norm_smul, abs_of_nonneg hR0,
      mul_nonneg hR0 (norm_nonneg y)]
  rw [this, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg y) hR1

set_option maxHeartbeats 1000000 in
/-- **Interior `C¹` convergence** for solutions of `∂ₓF + J(F) ∂ᵧF = H(z, F, p)` which
converge uniformly and whose parameters converge. -/
theorem tendsto_fderiv_perturbed {n : ℕ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (J : BallModel n → BallModel n →L[ℝ] BallModel n) (hJ : ContDiffOn ℝ ∞ J (ball 0 2))
    (hJ2 : ∀ y ∈ ball (0 : BallModel n) 2, ∀ v, J y (J y v) = -v)
    (H : (ℂ × BallModel n) × Q → BallModel n) {O : Set ((ℂ × BallModel n) × Q)} (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ H O) {p0 : Q} (h0 : ((0, 0), p0) ∈ O)
    {K : Type*} (l : Filter K) (p : K → Q) (hp : Tendsto p l (𝓝 p0))
    (F : K → ℂ → BallModel n) (F0 : ℂ → BallModel n) {r : ℝ} (hr : 0 < r)
    (hF : ∀ᶠ k in l, ContDiffOn ℝ ∞ (F k) (ball 0 r)) (hF0 : ContDiffOn ℝ ∞ F0 (ball 0 r))
    (hF00 : F0 0 = 0) (hunif : TendstoUniformlyOn F F0 l (ball 0 r))
    (heq : ∀ᶠ k in l, ∀ z ∈ ball (0 : ℂ) r,
      fderiv ℝ (F k) z 1 + J (F k z) (fderiv ℝ (F k) z Complex.I) = H ((z, F k z), p k)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ c : ℝ, 0 < c → ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) δ,
      ‖fderiv ℝ (F k) w - fderiv ℝ F0 w‖ ≤ c := by
  obtain ⟨l0, lk, hlk, hest⟩ := interiorEstimateClaim
  -- the almost complex structure of the graph
  obtain ⟨P, hPsymm, hPsnd⟩ : ∃ P : BallModel (n + 1) ≃L[ℝ] ℂ × BallModel n,
      (∀ a b, ‖P.symm (a, b)‖ ≤ ‖a‖ + ‖b‖) ∧ (∀ x, ‖(P x).2‖ ≤ ‖x‖) :=
    ⟨coords n, norm_coords_symm_le n, norm_snd_coords_le n⟩
  set G : BallModel (n + 1) × Q → BallModel (n + 1) →L[ℝ] BallModel (n + 1) := fun xp =>
    (P.symm : (ℂ × BallModel n) →L[ℝ] BallModel (n + 1)).comp
      ((blockT (J (P xp.1).2) (H (P xp.1, xp.2))).comp
        (P : BallModel (n + 1) →L[ℝ] ℂ × BallModel n)) with hG
  set O' : Set (BallModel (n + 1) × Q) :=
    {xp | (P xp.1).2 ∈ ball (0 : BallModel n) 2 ∧ (P xp.1, xp.2) ∈ O} with hO'
  have hc1 : Continuous fun xp : BallModel (n + 1) × Q => P xp.1 := P.continuous.comp continuous_fst
  have hO'o : IsOpen O' :=
    (isOpen_ball.preimage (continuous_snd.comp hc1)).inter
      (hO.preimage (hc1.prod_mk continuous_snd))
  have h0' : ((0 : BallModel (n + 1)), p0) ∈ O' := by
    refine ⟨?_, ?_⟩
    · show (P 0).2 ∈ ball (0 : BallModel n) 2
      rw [map_zero]
      exact mem_ball_self (by norm_num)
    · show (P 0, p0) ∈ O
      rw [map_zero]
      exact h0
  have hPs : ContDiff ℝ ∞ fun xp : BallModel (n + 1) × Q => P xp.1 :=
    P.contDiff.comp contDiff_fst
  have hGs : ContDiffOn ℝ ∞ G O' := by
    refine contDiffOn_const.clm_comp ((contDiffOn_blockT ?_ ?_).clm_comp contDiffOn_const)
    · exact hJ.comp (contDiff_snd.comp hPs).contDiffOn fun xp h => h.1
    · exact hH.comp (hPs.prod contDiff_snd).contDiffOn fun xp h => h.2
  -- uniform derivative bounds near the centre
  set M := lk 2 with hM
  have hbound : ∀ m, ∀ᶠ xp in 𝓝 ((0 : BallModel (n + 1)), p0),
      ‖iteratedFDeriv ℝ m G xp‖ ≤ ‖iteratedFDeriv ℝ m G (0, p0)‖ + 1 := by
    intro m
    have hc : ContinuousOn (iteratedFDeriv ℝ m G) O' :=
      (hGs.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
        hO'o.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen m hO'o hx).symm
    have := (hc.continuousAt (hO'o.mem_nhds h0')).norm
    exact (this.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  set B : ℝ := 1 + ∑ m ∈ Finset.range (M + 1), ‖iteratedFDeriv ℝ m G (0, p0)‖ with hB
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (M + 1), ‖iteratedFDeriv ℝ m G (0, p0)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB0 : 0 < B := by rw [hB]; linarith
  have hnear : ∀ᶠ xp in 𝓝 ((0 : BallModel (n + 1)), p0),
      xp ∈ O' ∧ ∀ m ∈ Finset.range (M + 1), ‖iteratedFDeriv ℝ m G xp‖ ≤ B := by
    have hmemO : ∀ᶠ xp in 𝓝 ((0 : BallModel (n + 1)), p0), xp ∈ O' := hO'o.mem_nhds h0'
    refine hmemO.and ((Finset.range (M + 1)).eventually_all.2 fun m hm => ?_)
    refine (hbound m).mono fun xp h => h.trans ?_
    rw [hB, add_comm 1]
    exact add_le_add_right (Finset.single_le_sum
      (f := fun m => ‖iteratedFDeriv ℝ m G (0, p0)‖) (fun _ _ => norm_nonneg _) hm) 1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set R : ℝ := min (ρ / 2) 1 with hR
  have hR0 : 0 < R := lt_min (by positivity) one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRρ : R < ρ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ε, hε, hest'⟩ := hest (n + 1) B hB0
  obtain ⟨C, hC, hest''⟩ := hest' 2 B le_rfl
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  -- the size of the squares
  have hF0c : ContinuousAt F0 0 :=
    (hF0.continuousOn).continuousAt (ball_mem_nhds _ hr)
  obtain ⟨ρ1, hρ1, hF0small⟩ := Metric.continuousAt_iff.1 hF0c (R * ε' / 4) (by positivity)
  set t : ℝ := min (min (r / 4) (R * ε' / 8)) (ρ1 / 4) with ht
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have htr : t ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have htR : t ≤ R * ε' / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have htρ : t ≤ ρ1 / 4 := min_le_right _ _
  set V0 : ℝ := ∫ _x in localSquare, (1 : ℝ) with hV0
  set L2 : ℝ := t⁻¹ ^ 2 * (C * Real.sqrt V0) with hL2
  have hL20 : 0 ≤ L2 := mul_nonneg (pow_nonneg (inv_nonneg.2 ht0.le) _)
    (mul_nonneg hC.le (Real.sqrt_nonneg _))
  -- the second derivative bound
  have hC2 : ∀ᶠ k in l, ∀ w ∈ closedBall (0 : ℂ) t, ‖iteratedFDeriv ℝ 2 (F k) w‖ ≤ L2 := by
    have hpk : ∀ᶠ k in l, dist (p k) p0 < ρ := Metric.tendsto_nhds.1 hp ρ hρ
    have hu := Metric.tendstoUniformlyOn_iff.1 hunif (R * ε' / 4) (by positivity)
    filter_upwards [hF, heq, hpk, hu] with k hFk heqk hpk huk w hw
    have hwn : ‖w‖ ≤ t := mem_closedBall_zero_iff.1 hw
    have hmem : ∀ z ∈ ball w t, ‖z‖ < 2 * t := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have := norm_le_norm_add_norm_sub' z w
      linarith
    have hsub : ball w t ⊆ ball (0 : ℂ) r := fun z hz => by
      rw [mem_ball_zero_iff]
      linarith [hmem z hz]
    have hsmall : ∀ z ∈ ball w t, ‖z‖ + ‖F k z‖ < R * ε' := by
      intro z hz
      have h1 := hmem z hz
      have h2 : ‖F0 z‖ < R * ε' / 4 := by
        have := hF0small (x := z) (by rw [dist_zero_right]; linarith)
        rwa [hF00, dist_zero_right] at this
      have h3 : ‖F0 z - F k z‖ < R * ε' / 4 := by
        rw [← dist_eq_norm]; exact huk z (hsub hz)
      have h4 := norm_le_norm_add_norm_sub' (F k z) (F0 z)
      rw [norm_sub_rev] at h4
      linarith
    set j : BallModel (n + 1) → BallModel (n + 1) →L[ℝ] BallModel (n + 1) :=
      fun x => G (R • x, p k) with hj
    have hin : ∀ x ∈ ball (0 : BallModel (n + 1)) 1,
        (R • x, p k) ∈ ball ((0 : BallModel (n + 1)), p0) ρ := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR0.le]
      exact ⟨(mul_le_of_le_one_right hR0.le hx.le).trans_lt hRρ, hpk⟩
    have hjs : ContDiffOn ℝ ∞ j (ball 0 1) :=
      hGs.comp ((contDiff_id.const_smul R).prod contDiff_const).contDiffOn
        fun x hx => (hball _ (hin x hx)).1
    have hunit : IsUnitBallStructure j := by
      refine ⟨hjs, fun x hx v => ?_⟩
      have h2 := (hball _ (hin x hx)).1.1
      show P.symm (blockT (J (P (R • x)).2) (H (P (R • x), p k))
        (P (P.symm (blockT (J (P (R • x)).2) (H (P (R • x), p k)) (P v))))) = -v
      rw [P.apply_symm_apply, blockT_sq _ _ (hJ2 _ h2), map_neg, P.symm_apply_apply]
    set u0 : PlaneCoord → BallModel (n + 1) := fun _ => 0 with hu0
    have hud : IsLocalDisc j u0 :=
      ⟨fun _ _ => contDiffAt_const, fun _ _ => mem_ball_self one_pos,
        fun x _ => by simp [hu0]⟩
    have hbounds : ∀ m ≤ M, LocalDiscBounds j u0 m B := by
      intro m hm q hq
      have hqM : q ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
      refine ⟨fun x hx => ?_, fun x _ => ?_⟩
      · have h := hball _ (hin x hx)
        exact (norm_iteratedFDeriv_slice G hO'o hGs hR0.le hR1 (p k) h.1 q).trans (h.2 q hqM)
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · rw [norm_iteratedFDeriv_zero]; simpa [hu0] using hB0.le
        · rw [hu0, iteratedFDeriv_const_of_ne hq0.ne']
          simpa using hB0.le
    set Ef : ℂ → BallModel (n + 1) := fun z => R⁻¹ • P.symm (z, F k z) with hEf
    have hFd : ∀ z ∈ ball w t, HasFDerivAt (F k) (fderiv ℝ (F k) z) z := fun z hz =>
      ((hFk.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have hEd : ∀ z ∈ ball w t, HasFDerivAt Ef
        (R⁻¹ • (P.symm : (ℂ × BallModel n) →L[ℝ] BallModel (n + 1)).comp
          ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ (F k) z))) z := fun z hz =>
      (((P.symm : (ℂ × BallModel n) →L[ℝ] BallModel (n + 1)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prod (hFd z hz))).const_smul R⁻¹)
    have hEs : ContDiffOn ℝ ∞ Ef (ball (0 : ℂ) r) :=
      (P.symm.contDiff.comp_contDiffOn (contDiffOn_id.prod hFk)).const_smul R⁻¹
    have hnorm : ∀ z ∈ ball w t, ‖Ef z‖ < ε' := by
      intro z hz
      show ‖R⁻¹ • P.symm (z, F k z)‖ < ε'
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0]
      exact (hPsymm z (F k z)).trans_lt (hsmall z hz)
    set ξ : PlaneCoord → BallModel (n + 1) := fun q => Ef (squareMap w t q) with hξ
    have hsum : u0 + ξ = ξ := by funext q; simp [hu0]
    have hξd : IsLocalDisc j ξ := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · have hz := hsub (squareMap_mem w ht0 hx)
        exact (hEs.contDiffAt (isOpen_ball.mem_nhds hz)).comp x (contDiff_squareMap w t).contDiffAt
      · exact mem_ball_zero_iff.2 ((hnorm _ (squareMap_mem w ht0 hx)).trans_le (min_le_right _ _))
      · have hz := squareMap_mem w ht0 (interior_subset hx)
        set z := squareMap w t x with hzdef
        have hd : DifferentiableAt ℝ Ef z := (hEd z hz).differentiableAt
        show fderiv ℝ (fun q => Ef (squareMap w t q)) x (planeDir 0) +
          j (ξ x) (fderiv ℝ (fun q => Ef (squareMap w t q)) x (planeDir 1)) = 0
        rw [fderiv_comp_squareMap Ef w t x _ hd, fderiv_comp_squareMap Ef w t x _ hd,
          planeC_dir, planeC_dir, ← hzdef, (hEd z hz).fderiv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hRξ : R • ξ x = P.symm (z, F k z) := by
          show R • (R⁻¹ • P.symm (z, F k z)) = _
          rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
        have happ : ∀ v : ℂ, (R⁻¹ • (P.symm : (ℂ × BallModel n) →L[ℝ] BallModel (n + 1)).comp
            ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ (F k) z))) v =
              R⁻¹ • P.symm (v, fderiv ℝ (F k) z v) := fun v => rfl
        rw [happ, happ]
        show R⁻¹ • P.symm (t • (1 : ℂ), fderiv ℝ (F k) z (t • (1 : ℂ))) +
          P.symm (blockT (J (P (R • ξ x)).2) (H (P (R • ξ x), p k))
            (P (R⁻¹ • P.symm (t • Complex.I, fderiv ℝ (F k) z (t • Complex.I))))) = 0
        rw [hRξ, P.apply_symm_apply, _root_.map_smul P, P.apply_symm_apply,
          (blockT _ _).map_smul, _root_.map_smul P.symm, ← smul_add, ← map_add,
          blockT_apply]
        dsimp only
        have hzr : z ∈ ball (0 : ℂ) r := hsub hz
        have hzero : (t • (1 : ℂ), fderiv ℝ (F k) z (t • (1 : ℂ))) +
            (Complex.I * (t • Complex.I),
              J (F k z) (fderiv ℝ (F k) z (t • Complex.I)) -
                ((t • Complex.I).re • J (F k z) (H ((z, F k z), p k)) +
                  (t • Complex.I).im • H ((z, F k z), p k))) = 0 := by
          refine Prod.ext ?_ ?_
          · show t • (1 : ℂ) + Complex.I * (t • Complex.I) = 0
            rw [mul_smul_comm, Complex.I_mul_I, ← smul_add, add_neg_cancel, smul_zero]
          · show fderiv ℝ (F k) z (t • (1 : ℂ)) + (J (F k z) (fderiv ℝ (F k) z (t • Complex.I)) -
              ((t • Complex.I).re • J (F k z) (H ((z, F k z), p k)) +
                (t • Complex.I).im • H ((z, F k z), p k))) = 0
            have hre : (t • Complex.I).re = 0 := by simp
            have him : (t • Complex.I).im = t := by simp
            rw [hre, him, zero_smul, zero_add, ContinuousLinearMap.map_smul,
              ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ← add_sub_assoc,
              ← smul_add, ← smul_sub, heqk z hzr, sub_self, smul_zero]
        rw [hzero, map_zero, smul_zero]
    have hmain := hest'' j u0 hunit hud (hbounds l0 (hlk 2)) (hbounds (lk 2) le_rfl) ξ
      (fun x hx => (hnorm _ (squareMap_mem w ht0 hx)).trans_le (min_le_left _ _))
      (by rw [hsum]; exact hξd)
    have hint : (∫ x in localSquare, ‖ξ x‖ ^ 2) ≤ V0 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (integrableOn_const.2 (Or.inr isCompact_localSquare.measure_lt_top)) ?_
      refine (ae_restrict_iff' isCompact_localSquare.measurableSet).2 (ae_of_all _ fun x hx => ?_)
      have h1 : ‖ξ x‖ < 1 := (hnorm _ (squareMap_mem w ht0 hx)).trans_le (min_le_right _ _)
      exact pow_le_one₀ (norm_nonneg _) h1.le
    have hξ2 : ‖iteratedFDeriv ℝ 2 ξ localCentre‖ ≤ C * Real.sqrt V0 :=
      hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint) hC.le)
    -- back to `F k`
    set Lm : BallModel (n + 1) →L[ℝ] BallModel n :=
      R • (ContinuousLinearMap.snd ℝ ℂ (BallModel n)).comp
        (P : BallModel (n + 1) →L[ℝ] ℂ × BallModel n) with hLm
    have hFL : (fun q => F k (squareMap w t q)) = Lm ∘ ξ := by
      funext q
      show F k (squareMap w t q) =
        R • (P (R⁻¹ • P.symm (squareMap w t q, F k (squareMap w t q)))).2
      rw [_root_.map_smul, P.apply_symm_apply, Prod.smul_snd, smul_smul, mul_inv_cancel₀ hR0.ne',
        one_smul]
    set U : Set PlaneCoord := squareMap w t ⁻¹' ball (0 : ℂ) r with hU
    have hUo : IsOpen U := isOpen_ball.preimage (contDiff_squareMap w t).continuous
    have hcU : localCentre ∈ U :=
      hsub (squareMap_mem w ht0
        (interior_subset ImplicitAtlas.Full.EL.localCentre_interior))
    have hξU : ContDiffOn ℝ ∞ ξ U :=
      hEs.comp (contDiff_squareMap w t).contDiffOn (mapsTo_preimage _ _)
    have hcomp := Lm.iteratedFDerivWithin_comp_left (hξU localCentre hcU) hUo.uniqueDiffOn hcU (i := 2)
      (WithTop.coe_le_coe.2 le_top)
    rw [iteratedFDerivWithin_of_isOpen 2 hUo hcU, iteratedFDerivWithin_of_isOpen 2 hUo hcU]
      at hcomp
    have hLm1 : ‖Lm‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      show ‖R • (P x).2‖ ≤ 1 * ‖x‖
      rw [norm_smul, Real.norm_of_nonneg hR0.le]
      exact mul_le_mul hR1 (hPsnd x) (norm_nonneg _) zero_le_one
    have h2 : ‖iteratedFDeriv ℝ 2 (fun q => F k (squareMap w t q)) localCentre‖ ≤
        C * Real.sqrt V0 := by
      rw [hFL, hcomp]
      refine (Lm.norm_compContinuousMultilinearMap_le _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hLm1).trans hξ2
    exact (norm_iteratedFDeriv_le_square (F k) w ht0 2).trans
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 ht0.le) _))
  -- interpolation
  have htr' : closedBall (0 : ℂ) t ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  have hF02 : ∃ L0 : ℝ, 0 ≤ L0 ∧ ∀ w ∈ closedBall (0 : ℂ) t, ‖iteratedFDeriv ℝ 2 F0 w‖ ≤ L0 := by
    have hc : ContinuousOn (iteratedFDeriv ℝ 2 F0) (ball 0 r) :=
      (hF0.continuousOn_iteratedFDerivWithin (m := 2) (WithTop.coe_le_coe.2 le_top)
        isOpen_ball.uniqueDiffOn).congr fun x hx =>
          (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hx).symm
    obtain ⟨L0, hL0⟩ := (isCompact_closedBall (0 : ℂ) t).exists_bound_of_continuousOn
      (hc.mono htr')
    exact ⟨max L0 0, le_max_right _ _, fun w hw => (hL0 w hw).trans (le_max_left _ _)⟩
  obtain ⟨L0, hL00, hL0⟩ := hF02
  refine ⟨t / 2, by positivity, by linarith, fun c hc => ?_⟩
  set L : ℝ := L2 + L0 with hL
  have hL0' : 0 ≤ L := add_nonneg hL20 hL00
  set d : ℝ := min (t / 2) (c / (2 * (L + 1))) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hdt : d ≤ t / 2 := min_le_left _ _
  have hLd : L * d ≤ c / 2 := by
    have h1 : d * (2 * (L + 1)) ≤ c :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hu := Metric.tendstoUniformlyOn_iff.1 hunif (c * d / 4) (by positivity)
  filter_upwards [hF, hC2, hu] with k hFk hC2k huk w hw
  have hwn : ‖w‖ ≤ t / 2 := mem_closedBall_zero_iff.1 hw
  have hsub : closedBall w d ⊆ closedBall (0 : ℂ) t := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y w
    linarith
  have hat : ∀ (f : ℂ → BallModel n), ContDiffOn ℝ ∞ f (ball 0 r) → ∀ y ∈ closedBall w d,
      ContDiffAt ℝ ∞ f y := fun f hf y hy =>
    hf.contDiffAt (isOpen_ball.mem_nhds (htr' (hsub hy)))
  have hlipf : ∀ (f : ℂ → BallModel n) (N : ℝ), ContDiffOn ℝ ∞ f (ball 0 r) →
      (∀ y ∈ closedBall w d, ‖iteratedFDeriv ℝ 2 f y‖ ≤ N) → ∀ y ∈ closedBall w d,
      ‖fderiv ℝ f y - fderiv ℝ f w‖ ≤ N * ‖y - w‖ := by
    intro f N hf hN y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (fun x hx => ?_)
      (fun x hx => ?_) (convex_closedBall w d) (mem_closedBall_self hd0.le) hy
    · have h2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := WithTop.coe_le_coe.2 le_top
      exact ((hat f hf x hx).fderiv_right (m := 1) h2).differentiableAt le_rfl
    · rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)),
        norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      exact hN x hx
  have hdiff : ∀ (f : ℂ → BallModel n), ContDiffOn ℝ ∞ f (ball 0 r) → ∀ y ∈ closedBall w d,
      DifferentiableAt ℝ f y := fun f hf y hy =>
    (hat f hf y hy).differentiableAt (by exact_mod_cast le_top)
  have hmain := norm_fderiv_le_interpolation (G := fun y => F k y - F0 y) (w := w) (δ := d)
    (a := c * d / 4) (L := L) hd0 hL0' (fun y hy => (hdiff _ hFk y hy).sub (hdiff _ hF0 y hy))
    (fun y hy => by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (huk y (htr' (hsub hy))).le)
    (fun y hy => by
      have hw' : w ∈ closedBall w d := mem_closedBall_self hd0.le
      rw [fderiv_sub (hdiff _ hFk y hy) (hdiff _ hF0 y hy),
        fderiv_sub (hdiff _ hFk w hw') (hdiff _ hF0 w hw')]
      have h1 := hlipf (F k) L2 hFk (fun x hx => hC2k x (hsub hx)) y hy
      have h2 := hlipf F0 L0 hF0 (fun x hx => hL0 x (hsub hx)) y hy
      have e : fderiv ℝ (F k) y - fderiv ℝ F0 y - (fderiv ℝ (F k) w - fderiv ℝ F0 w) =
          (fderiv ℝ (F k) y - fderiv ℝ (F k) w) - (fderiv ℝ F0 y - fderiv ℝ F0 w) := by abel
      rw [e, hL, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2))
  have hw' : w ∈ closedBall w d := mem_closedBall_self hd0.le
  rw [fderiv_sub (hdiff _ hFk w hw') (hdiff _ hF0 w hw')] at hmain
  refine hmain.trans ?_
  have : 2 * (c * d / 4) / d = c / 2 := by field_simp; ring
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Graph
