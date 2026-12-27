import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Pieces

/-!
# The solution far out on an end

For every end of a cylindrical elliptic datum, the part of a target element lying far out is solved
by the translation invariant limit operator on the whole cylinder, cut off.  The error splits into
a part which is small when the cut off is far out (the difference between the coefficients and their
limit) and a part which is compact (it is supported where the derivative of the cut off is non zero)
(Pardon, arXiv:1309.2370v6, B.5.2 and C.4).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extMem_idx extWd_congr)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Square integrable sums -/

theorem lp_le_sum {α : Type*} (s : Finset α) (F : α → PlaneCoord → ℝ) (μ : Measure PlaneCoord)
    (hF : ∀ t ∈ s, Memℒp (F t) 2 μ) {K : ℝ} (hK : 0 ≤ K) {E : PlaneCoord → ℝ}
    (hE : AEStronglyMeasurable E μ) (h : ∀ᵐ y ∂μ, |E y| ≤ K * ∑ t ∈ s, |F t y|) :
    Memℒp E 2 μ ∧ (eLpNorm E 2 μ).toReal ≤ K * ∑ t ∈ s, (eLpNorm (F t) 2 μ).toReal := by
  have h1 : eLpNorm E 2 μ ≤ ENNReal.ofReal K * eLpNorm (fun y => ∑ t ∈ s, |F t y|) 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    filter_upwards [h] with y hy
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact hy
  have h2 : eLpNorm (fun y => ∑ t ∈ s, |F t y|) 2 μ ≤ ∑ t ∈ s, eLpNorm (F t) 2 μ := by
    have e : (fun y => ∑ t ∈ s, |F t y|) = ∑ t ∈ s, (fun y => ‖F t y‖) := by
      funext y
      rw [Finset.sum_apply]
      rfl
    rw [e]
    refine (eLpNorm_sum_le (fun t ht => ((hF t ht).norm).1) (by norm_num)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun t _ => eLpNorm_norm (F t)
  have h3 := h1.trans (mul_le_mul_left' h2 _)
  have fin : ∑ t ∈ s, eLpNorm (F t) 2 μ ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun t ht => (hF t ht).2).ne
  have fin' : ENNReal.ofReal K * ∑ t ∈ s, eLpNorm (F t) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin
  refine ⟨⟨hE, h3.trans_lt fin'.lt_top⟩, ?_⟩
  refine (ENNReal.toReal_mono fin' h3).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_sum fun t ht => (hF t ht).eLpNorm_ne_top]

theorem lintegral_rpow_of_lp {μ : Measure PlaneCoord} {f : PlaneCoord → ℝ} (hf : Memℒp f 2 μ)
    {B : ℝ} (h : (eLpNorm f 2 μ).toReal ≤ B) :
    ∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂μ ≤ ENNReal.ofReal B ^ (2:ℝ) := by
  have h1 : eLpNorm f 2 μ ≤ ENNReal.ofReal B :=
    (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top (ENNReal.toReal_nonneg.trans h)).2 h
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (zero_le_two (α := ℝ))
  rw [← ENNReal.rpow_mul] at h2
  norm_num at h2 ⊢
  exact h2

theorem lp_of_lintegral_rpow {μ : Measure PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : AEStronglyMeasurable f μ) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂μ ≤ B) :
    Memℒp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ (B ^ (1 / 2 : ℝ)).toReal := by
  have h1 : eLpNorm f 2 μ ≤ B ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simpa using h
  have h2 : B ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  exact ⟨⟨hf, h1.trans_lt h2.lt_top⟩, ENNReal.toReal_mono h2 h1⟩

theorem jet_first {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {f : PlaneCoord → ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ} (h : IsWordJet U n f F) (hn : 1 ≤ n) :
    chartWeakDeriv U (planeDir 0) f (F (1, 0)) ∧ chartWeakDeriv U (planeDir 1) f (F (0, 1)) := by
  have h0 : f =ᵐ[volume.restrict U] F (0, 0) := h.ae_zero
  have a := h.step hU (m := (0, 0)) (m' := (1, 0)) (extMem_idx.mpr (by simp))
    (extMem_idx.mpr (by simpa using hn)) (word_x (0, 0))
  have b := h.step hU (m := (0, 0)) (m' := (0, 1)) (extMem_idx.mpr (by simp))
    (extMem_idx.mpr (by simpa using hn)) (word_y (0, 0) rfl)
  exact ⟨extWd_congr a h0.symm EventuallyEq.rfl, extWd_congr b h0.symm EventuallyEq.rfl⟩

/-! ### Cut offs -/

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-- `0` up to distance `T`, `1` from distance `T + 1` on. -/
def cut (D : CylindricalEllipticData ι) (e : D.E) (T : ℝ) (y : PlaneCoord) : ℝ :=
  Real.smoothTransition ((D.endData e).region.distance y - T)

theorem cut_contDiff (e : D.E) (T : ℝ) : ContDiff ℝ ∞ (cut D e T) :=
  Real.smoothTransition.contDiff.comp ((contDiff_distance e).sub contDiff_const)

theorem cut_smooth (e : D.E) (T : ℝ) (U : Set PlaneCoord) : SmoothOnAll U (cut D e T) := fun m =>
  (contDiff_infty.1 (cut_contDiff e T) m).contDiffOn

theorem cut_zero (e : D.E) {T : ℝ} {y : PlaneCoord} (h : (D.endData e).region.distance y ≤ T) :
    cut D e T y = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)

theorem cut_one (e : D.E) {T : ℝ} {y : PlaneCoord} (h : T + 1 ≤ (D.endData e).region.distance y) :
    cut D e T y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_periodic (e : D.E) (T : ℝ) (y : PlaneCoord) :
    cut D e T (y + planeDir 0) = cut D e T y := by
  have h := distance_shift (D := D) e y 1
  rw [one_smul] at h
  unfold cut
  rw [h]

theorem cut_fderiv (e : D.E) (T : ℝ) (y v : PlaneCoord) :
    fderiv ℝ (cut D e T) y v =
      _root_.deriv Real.smoothTransition ((D.endData e).region.distance y - T) *
        (sg (D.endData e).direction * v 1) := by
  set σ := sg (D.endData e).direction with hσ
  set N := (D.endData e).start with hN
  have hd : ∀ z, (D.endData e).region.distance z = σ * (z 1 - N) := fun z =>
    end_distance _ _ z
  have h1 : HasFDerivAt (fun z : PlaneCoord => σ * (z 1 - N) - T)
      (σ • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ)) y := by
    have h0 : HasFDerivAt (fun z : PlaneCoord => z 1)
        (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    exact ((h0.sub_const N).const_mul σ).sub_const T
  have h2 : HasDerivAt Real.smoothTransition
      (_root_.deriv Real.smoothTransition (σ * (y 1 - N) - T)) (σ * (y 1 - N) - T) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable le_rfl _).hasDerivAt
  have h3 := h2.comp_hasFDerivAt y h1
  have e : cut D e T = Real.smoothTransition ∘ fun z : PlaneCoord => σ * (z 1 - N) - T := by
    funext z
    simp only [cut, Function.comp, hd]
  rw [e, h3.fderiv, hd]
  simp

theorem cut_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : D.E) (T : ℝ), ∀ m ≤ n, ∀ x,
    ‖iteratedFDeriv ℝ m (cut D e T) x‖ ≤ K := by
  have h := fun j => transition_bound j
  choose B hB0 hB using h
  set M : ℝ := ∑ j ∈ Finset.range (n + 1), B j with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => hB0 _
  refine ⟨M, M0, fun e T j hj z => ?_⟩
  have BM : B j ≤ M :=
    Finset.single_le_sum (f := B) (fun _ _ => hB0 _) (Finset.mem_range.2 (by omega))
  set σ := sg (D.endData e).direction with hσ
  set N := (D.endData e).start with hN
  have hσ1 : |σ| = 1 := abs_sg _
  set L : PlaneCoord →L[ℝ] ℝ := σ • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ) with hL
  have Ln : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, hL]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_eq_abs, hσ1, one_mul]
    exact abs_coord_le y 1
  set c : ℝ := -(σ * N) - T with hc
  set s : ℝ → ℝ := fun t => Real.smoothTransition (t + c) with hs
  have ss : ContDiff ℝ (j : ℕ∞) s :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have e' : cut D e T = s ∘ L := by
    funext y
    show Real.smoothTransition ((D.endData e).region.distance y - T) =
      Real.smoothTransition (σ * y 1 + c)
    have hd : (D.endData e).region.distance y = σ * (y 1 - N) := end_distance _ _ y
    rw [hd, hc]
    ring_nf
  rw [e', L.iteratedFDeriv_comp_right ss z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs, iteratedFDeriv_comp_add_right]
  refine le_trans (mul_le_mul (hB j _) (pow_le_one₀ (norm_nonneg _) Ln)
    (pow_nonneg (norm_nonneg _) _) (hB0 _)) ?_
  rw [mul_one]
  exact BM

/-! ### A partition of unity of the circle direction -/

def theta (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 1 / 2) - Real.smoothTransition (2 * (t - 1) + 1 / 2)

theorem theta_zero {t : ℝ} (h : t ≤ -(1 / 4) ∨ 5 / 4 ≤ t) : theta t = 0 := by
  unfold theta
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem theta_contDiff : ContDiff ℝ ∞ theta :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))

theorem tsum_theta (t : ℝ) : ∑' n : ℤ, theta (t + n) = 1 := by
  set M : ℕ := ⌈|t|⌉₊ + 2 with hM
  have hM' : |t| + 2 ≤ M := by
    have := Nat.le_ceil |t|
    rw [hM]
    push_cast
    linarith
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |t|)
  set S : ℕ → ℝ := fun i => Real.smoothTransition (2 * (t + ((i:ℤ) - M - 1 : ℤ)) + 1 / 2) with hS
  have tel : ∑ i ∈ Finset.range (2 * M + 1), theta (t + ((i:ℤ) - M : ℤ)) =
      S (2 * M + 1) - S 0 := by
    rw [← Finset.sum_range_sub S]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hS, theta]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have e1 : S (2 * M + 1) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    push_cast
    have : (0:ℝ) ≤ |t| := abs_nonneg t
    linarith
  have e0 : S 0 = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    push_cast
    linarith
  set I : Finset ℤ := (Finset.range (2 * M + 1)).image fun i : ℕ => (i:ℤ) - M with hI
  have hsum : ∑' n : ℤ, theta (t + n) = ∑ n ∈ I, theta (t + n) := by
    refine tsum_eq_sum fun n hn => theta_zero ?_
    by_contra hc
    push_neg at hc
    refine hn ?_
    have a1 : -(M:ℝ) ≤ n := by linarith
    have a2 : (n:ℝ) ≤ M := by linarith
    have b1 : -(M:ℤ) ≤ n := by exact_mod_cast a1
    have b2 : n ≤ (M:ℤ) := by exact_mod_cast a2
    refine Finset.mem_image.2 ⟨(n + M).toNat, Finset.mem_range.2 ?_, ?_⟩
    · omega
    · omega
  rw [hsum, hI, Finset.sum_image (fun a _ b _ h => by omega), tel, e1, e0, sub_zero]

theorem per_theta {Q : PlaneCoord → ι → ℝ} (hQ : ∀ y, Q (y + planeDir 0) = Q y) :
    per (fun y => theta (y 0) • Q y) = Q := by
  funext y i
  unfold per
  have e : (fun n : ℤ => (theta ((y + (n:ℝ) • planeDir 0) 0) • Q (y + (n:ℝ) • planeDir 0)) i) =
      fun n : ℤ => theta (y 0 + n) * Q y i := by
    funext n
    rw [shift_coord, periodic_int hQ, Pi.smul_apply, smul_eq_mul]
  rw [e, tsum_mul_right, tsum_theta, one_mul]

/-! ### The datum of the model problem -/

theorem datum_jets (hD : D.Admissible k δb δm) (e : D.E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 < T → ∀ w : PlaneCoord → ι → ℝ,
      IsEndSobolevVec (D.endData e).region (k - 1) w → ∀ M : ℝ,
      endSobolevNormVec (D.endData e).region (k - 1) w ≤ M →
      ∃ g : PlaneCoord → ι → ℝ, (∀ y, g (y + planeDir 0) = g y) ∧
        (∀ i, AEStronglyMeasurable (fun y => g y i) volume) ∧
        (∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
          (D.endData e).limit.a₁ (y 0) *ᵥ g y = cut D e T y • w y) ∧
        ∃ G : ι → ℕ × ℕ → PlaneCoord → ℝ, ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
          chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G i ab) ∧
            Memℒp (G i ab) 2 (volume.restrict strip01) ∧
            (eLpNorm (G i ab) 2 (volume.restrict strip01)).toReal ≤ B * M := by
  classical
  have hk6 : 6 ≤ k := hD.order
  set en := D.endData e with hen
  set N := en.start with hN
  set σ := sg en.direction with hσ_def
  set L := en.limit with hL
  set S : Set PlaneCoord := en.region.strip with hS
  have hStr : S = {y | 0 < σ * (y 1 - N)} := end_strip en.direction N
  have hdist : ∀ y, en.region.distance y = σ * (y 1 - N) := end_distance en.direction N
  have hSo : IsOpen S := en.region.isOpen_strip
  have hσ : σ = 1 ∨ σ = -1 := sg_cases _
  obtain ⟨h₁, -, -⟩ := end_circle D k δb δm hD e σ hσ
  have sinv : ∀ i j, ContDiff ℝ ∞ fun t => (L.a₁ t)⁻¹ i j := contDiff_inv_a₁ L h₁
  have pinv : ∀ i j, Function.Periodic (fun t => (L.a₁ t)⁻¹ i j) 1 := fun i j t => by
    simp only [L.smooth_a₁.1 t]
  have binv : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ i j, ∀ m ≤ k - 1, ∀ x : PlaneCoord,
      ‖iteratedFDeriv ℝ m (fun y : PlaneCoord => (L.a₁ (y 0))⁻¹ i j) x‖ ≤ B1 := by
    have h := fun p : ι × ι => angle_bound (sinv p.1 p.2) (pinv p.1 p.2) (k - 1)
    choose B hB0 hB using h
    refine ⟨∑ p, B p, Finset.sum_nonneg fun _ _ => hB0 _, fun i j m hm x => ?_⟩
    exact (hB (i, j) m hm x).trans
      (Finset.single_le_sum (f := B) (fun _ _ => hB0 _) (Finset.mem_univ (i, j)))
  obtain ⟨B1, hB10, hB1⟩ := binv
  obtain ⟨K, hK0, hK⟩ := cut_bound (D := D) (k - 1)
  set B0 : ℝ := 2 ^ (k - 1) * (2 ^ (k - 1) * (K * B1)) with hB0
  have B00 : 0 ≤ B0 := by positivity
  set I : Finset (ι × (ℕ × ℕ)) := Finset.univ ×ˢ chartMultiIndices (k - 1) with hI
  refine ⟨B0 * I.card, by positivity, fun T hT w hw M hM => ?_⟩
  have hwi : ∀ i, endSobolevNorm en.region (k - 1) (fun y => w y i) ≤ M := fun i =>
    (Finset.single_le_sum (f := fun i => endSobolevNorm en.region (k - 1) (fun y => w y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans hM
  have M0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg).trans hM
  have hE : ∀ i, ∃ E, HasEndWeakJet en.region (k - 1) (fun y => w y i) E := fun i => (hw i).2
  choose E hE using hE
  have hEj : ∀ i, IsWordJet S (k - 1) (fun y => w y i) (E i) := fun i ab hab => (hE i ab hab).1
  have hEm : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      AEStronglyMeasurable (E i ab) (volume.restrict S) := fun i ab hab =>
    jet_meas hSo (by omega) (hEj i) ab (extMem_idx.mp hab)
  have hEl : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      Memℒp (E i ab) 2 (volume.restrict en.region.period) ∧
        (eLpNorm (E i ab) 2 (volume.restrict en.region.period)).toReal ≤ M := by
    intro i ab hab
    have hm : ∀ cd ∈ chartMultiIndices (k - 1),
        AEStronglyMeasurable (E i cd) (volume.restrict en.region.period) := fun cd hcd =>
      (hEm i cd hcd).mono_measure (period_le_strip _ _)
    refine ⟨⟨hm ab hab, ?_⟩, ((endNorm_jet (hE i) hm).1 ab hab).trans (hwi i)⟩
    have h := (hE i ab hab).2
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    simpa [enorm_eq_nnnorm] using h.ne
  -- a periodic representative
  set wt : ι → PlaneCoord → ℝ := fun i y => S.indicator (fun z => w z i) (fold y) with hwt
  have hinv : ∀ y : PlaneCoord, y + planeDir 0 ∈ S ↔ y ∈ S := by
    intro y
    have h1 := distance_shift (D := D) e y 1
    rw [one_smul, ← hen, hdist, hdist] at h1
    rw [hStr]
    show 0 < σ * ((y + planeDir 0) 1 - N) ↔ 0 < σ * (y 1 - N)
    rw [h1]
  have hind : ∀ i, (fun y => S.indicator (fun z => w z i) (y + planeDir 0)) =ᵐ[volume]
      S.indicator (fun z => w z i) := by
    intro i
    have h1 := (ae_restrict_iff' hSo.measurableSet).1 (hw i).1
    filter_upwards [h1] with y hy
    by_cases hy' : y ∈ S
    · rw [indicator_of_mem hy', indicator_of_mem ((hinv y).2 hy')]
      exact hy hy'
    · rw [indicator_of_not_mem hy', indicator_of_not_mem (fun h => hy' ((hinv y).1 h))]
  have hwt_ae : ∀ i, wt i =ᵐ[volume] S.indicator (fun z => w z i) := fun i => fold_ae (hind i)
  have hwtS : ∀ i, wt i =ᵐ[volume.restrict S] fun y => w y i := by
    intro i
    filter_upwards [ae_restrict_of_ae (hwt_ae i), ae_restrict_mem hSo.measurableSet] with y h1 h2
    rw [h1, indicator_of_mem h2]
  have h00 : ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices (k - 1) := extMem_idx.mpr (by simp)
  have hwtm : ∀ i, AEStronglyMeasurable (wt i) volume := by
    intro i
    refine AEStronglyMeasurable.congr ?_ (hwt_ae i).symm
    rw [aestronglyMeasurable_indicator_iff hSo.measurableSet]
    exact (hEm i _ h00).congr (hEj i).ae_zero.symm
  have hwtp : ∀ i y, wt i (y + planeDir 0) = wt i y := fun i y => by
    simp only [hwt, fold_add_period]
  set c : ι → ι → PlaneCoord → ℝ := fun i j y => cut D e T y * (L.a₁ (y 0))⁻¹ i j with hc
  have cs : ∀ i j (U : Set PlaneCoord), SmoothOnAll U (c i j) := by
    intro i j U m
    exact ((cut_smooth e T U) m).mul
      (((smoothOnAll_angle (sinv i j)) m).mono (subset_univ _))
  set g : PlaneCoord → ι → ℝ := fun y i => ∑ j, c i j y * wt j y with hg
  have hgp : ∀ y, g (y + planeDir 0) = g y := by
    intro y
    funext i
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
      have := shift_coord y 1
      rwa [one_smul] at this
    have p : (L.a₁ (y 0 + 1))⁻¹ i j = (L.a₁ (y 0))⁻¹ i j := pinv i j (y 0)
    simp only [hc, cut_periodic, hwtp, e1, p]
  have hgm : ∀ i, AEStronglyMeasurable (fun y => g y i) volume := by
    intro i
    have h2 : ∀ j ∈ (Finset.univ : Finset ι),
        AEStronglyMeasurable (fun y => c i j y * wt j y) volume := by
      intro j _
      have h1 : Continuous (c i j) :=
        ((cut_contDiff e T).continuous).mul
          ((sinv i j).continuous.comp (continuous_coord 0))
      exact h1.aestronglyMeasurable.mul (hwtm j)
    exact Finset.aestronglyMeasurable_sum _ h2
  have hmul : ∀ᵐ y ∂volume.restrict S, L.a₁ (y 0) *ᵥ g y = cut D e T y • w y := by
    have h1 : ∀ᵐ y ∂volume.restrict S, ∀ j, wt j y = w y j := ae_all_iff.2 hwtS
    filter_upwards [h1] with y hy
    have e1 : g y = cut D e T y • ((L.a₁ (y 0))⁻¹ *ᵥ w y) := by
      funext i
      show ∑ j, c i j y * wt j y = cut D e T y * ∑ j, (L.a₁ (y 0))⁻¹ i j * w y j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy j, hc]
      ring
    rw [e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h₁ _)), one_mulVec]
  -- jets on the strip
  set GS : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j, evalTerms (termsXY (c i j) ab.2 ab.1) (E j) y with hGS
  have hGSj : ∀ i, IsWordJet S (k - 1) (fun y => g y i) (GS i) := by
    intro i
    refine IsWordJet.sum hSo Finset.univ (fun j y => c i j y * wt j y)
      (fun j ab => evalTerms (termsXY (c i j) ab.2 ab.1) (E j)) fun j _ => ?_
    exact ((hEj j).congr_fun (hwtS j).symm).mul hSo (cs i j S)
  set G : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab =>
    {y | T ≤ σ * (y 1 - N)}.indicator (GS i ab) with hG
  have hgz : ∀ i y, σ * (y 1 - N) < T → g y i = 0 := by
    intro i y hy
    refine Finset.sum_eq_zero fun j _ => ?_
    have : cut D e T y = 0 := cut_zero e (by rw [← hen, hdist]; exact hy.le)
    simp only [hc, this, zero_mul]
  have hGz : ∀ i ab y, σ * (y 1 - N) < T → G i ab y = 0 := by
    intro i ab y hy
    exact indicator_of_not_mem (show y ∉ {y | T ≤ σ * (y 1 - N)} from not_le.2 hy) _
  have hGae : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), GS i ab =ᵐ[volume.restrict S] G i ab := by
    intro i ab hab
    set W : Set PlaneCoord := {y | 0 < σ * (y 1 - N) ∧ σ * (y 1 - N) < T} with hW
    have hWo : IsOpen W := (isOpen_lt continuous_const (continuous_dist σ N)).inter
      (isOpen_lt (continuous_dist σ N) continuous_const)
    have hWS : W ⊆ S := fun y hy => by
      rw [hStr]
      exact hy.1
    have h1 : (fun y => g y i) =ᵐ[volume.restrict W] fun _ => 0 :=
      (ae_restrict_mem hWo.measurableSet).mono fun y hy => hgz i y hy.2
    have h2 : GS i ab =ᵐ[volume.restrict W] fun _ => 0 :=
      weakWordUnique_ae _ hWo _ _ _ _ _ h1
        (word_restrict hSo hWo hWS _ _ _ (hGSj i ab hab)) (word_zero W _)
    have h3 := (ae_restrict_iff' hWo.measurableSet).1 h2
    filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem hSo.measurableSet] with y h4 h5
    by_cases hy : T ≤ σ * (y 1 - N)
    · exact (indicator_of_mem (show y ∈ {y | T ≤ σ * (y 1 - N)} from hy) _).symm
    · have h6 : y ∈ W := by
        rw [hStr] at h5
        exact ⟨h5, not_le.1 hy⟩
      rw [h4 h6, hGz i ab y (not_le.1 hy)]
  have hGj : ∀ i, IsWordJet S (k - 1) (fun y => g y i) (G i) := fun i ab hab =>
    word_target (hGSj i ab hab) (hGae i ab hab)
  have hGu : ∀ i, IsWordJet univ (k - 1) (fun y => g y i) (G i) := by
    intro i
    refine jet_extend σ N hT ?_ (hgz i) (hGz i)
    rw [← hStr]
    exact hGj i
  refine ⟨g, hgp, hgm, hmul, G, fun i ab hab => ?_⟩
  have hGm : AEStronglyMeasurable (G i ab) volume :=
    word_aesm (hGu i ab hab) (hgm i)
  -- the bound over one period
  have hb : ∀ᵐ y ∂volume.restrict en.region.period,
      |GS i ab y| ≤ B0 * ∑ t ∈ I, |E t.1 t.2 y| := by
    have h1 : ∀ᵐ y ∂volume.restrict en.region.period, y ∈ S :=
      (ae_restrict_mem hSo.measurableSet).filter_mono (ae_mono (period_le_strip _ _))
    filter_upwards [h1] with y hy
    have hterm : ∀ j, |evalTerms (termsXY (c i j) ab.2 ab.1) (E j) y| ≤
        B0 * ∑ cd ∈ chartMultiIndices (k - 1), |E j cd y| := by
      intro j
      refine terms_bound hSo (cs i j S) (extMem_idx.mp hab) hy
        (by positivity) (fun m hm => ?_) (E j)
      refine mul_bound hSo (cut_smooth e T S)
        (fun m => ((smoothOnAll_angle (sinv i j)) m).mono (subset_univ _)) hK0 hy
        (fun m hm => hK e T m hm y) (fun m hm => hB1 i j m hm y) hm
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_))
    rw [hI, Finset.sum_product, Finset.mul_sum]
  have hFm : AEStronglyMeasurable (GS i ab) (volume.restrict en.region.period) := by
    refine AEStronglyMeasurable.mono_measure ?_ (period_le_strip _ _)
    exact hGm.restrict.congr (hGae i ab hab).symm
  have h1 := lp_le_sum I (fun t => E t.1 t.2) _ (fun t ht => (hEl t.1 t.2
    (Finset.mem_product.1 ht).2).1) B00 hFm hb
  have h2 : (eLpNorm (GS i ab) 2 (volume.restrict en.region.period)).toReal ≤
      B0 * I.card * M := by
    have hsum : ∑ t ∈ I, (eLpNorm (E t.1 t.2) 2 (volume.restrict en.region.period)).toReal ≤
        I.card * M := by
      refine (Finset.sum_le_sum fun t ht => (hEl t.1 t.2 (Finset.mem_product.1 ht).2).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact h1.2.trans ((mul_le_mul_of_nonneg_left hsum B00).trans (le_of_eq (by ring)))
  have h3 : ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ) ≤ ENNReal.ofReal (B0 * I.card * M) ^ (2:ℝ) := by
    refine le_trans ?_ (lintegral_rpow_of_lp h1.1 h2)
    have hFt : MeasurableSet {y : PlaneCoord | T ≤ σ * (y 1 - N)} :=
      (isClosed_le continuous_const (continuous_dist σ N)).measurableSet
    have e : (fun y => ‖G i ab y‖ₑ ^ (2:ℝ)) =
        {y : PlaneCoord | T ≤ σ * (y 1 - N)}.indicator (fun y => ‖GS i ab y‖ₑ ^ (2:ℝ)) := by
      funext y
      by_cases hy : y ∈ {y : PlaneCoord | T ≤ σ * (y 1 - N)}
      · simp only [hG, indicator_of_mem hy]
      · simp only [hG, indicator_of_not_mem hy]
        simp
    rw [e, lintegral_indicator hFt, Measure.restrict_restrict hFt]
    refine lintegral_mono' (Measure.restrict_mono (fun y hy => ?_) le_rfl) le_rfl
    exact end_period en.direction N y hy.2 (lt_of_lt_of_le hT hy.1)
  have h4 := lp_of_lintegral_rpow (μ := volume.restrict strip01) hGm.restrict
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) h3
  refine ⟨hGu i ab hab, h4.1, h4.2.trans (le_of_eq ?_)⟩
  rw [← ENNReal.rpow_mul, show (2:ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg B00 (Nat.cast_nonneg _)) M0)]

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
