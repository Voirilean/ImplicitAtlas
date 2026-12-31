import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Interior
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Interp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.NeckC0

/-!
# Pointwise exponential decay on a neck

A periodic solution of `∂₀β = 2π J(β) ∂₁β` on a long cylinder which stays close to a point has
all its derivatives exponentially small away from the two ends, at any rate `ν < 1`.
This combines interior elliptic estimates, interpolation and the circle-average decay.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL (PlaneCoord planeDir)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (iteratedFDeriv_sub_const')

noncomputable section

/-- Derivatives of a map which is locally an affine reparametrisation of another one. -/
lemma norm_iteratedFDeriv_affine {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E →L[ℝ] F) {β : E → W} {g : F → W} (y : E) {O : Set F} (hO : IsOpen O)
    (h0 : (0 : F) ∈ O) (hg : ContDiffOn ℝ ∞ g O) (heq : ∀ᶠ z in 𝓝 y, β z = g (L (z - y)))
    (m : ℕ) : ‖iteratedFDeriv ℝ m β y‖ ≤ ‖iteratedFDeriv ℝ m g 0‖ * ‖L‖ ^ m := by
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 heq
  have h1 : iteratedFDeriv ℝ m β y = iteratedFDeriv ℝ m (fun z => (g ∘ L) (-y + z)) y := by
    rw [← iteratedFDerivWithin_of_isOpen m hUo hyU, ← iteratedFDerivWithin_of_isOpen m hUo hyU]
    exact iteratedFDerivWithin_congr
      (fun z hz => by rw [hU z hz, Function.comp_apply, neg_add_eq_sub]) hyU m
  have h2 : iteratedFDeriv ℝ m β y = iteratedFDeriv ℝ m (g ∘ L) 0 := by
    rw [h1, iteratedFDeriv_comp_add_left, neg_add_cancel]
  have hO' : IsOpen (L ⁻¹' O) := hO.preimage L.continuous
  have h0' : (0 : E) ∈ L ⁻¹' O := by
    show L 0 ∈ O
    rwa [map_zero]
  have e := L.iteratedFDerivWithin_comp_right hg hO.uniqueDiffOn hO'.uniqueDiffOn h0' (i := m)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hO' h0',
    iteratedFDerivWithin_of_isOpen m hO (show L 0 ∈ O by rwa [map_zero]), map_zero] at e
  rw [h2, e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1600000 in
/-- Derivatives of a cylinder solution on the middle of a long neck decay exponentially. -/
theorem neck_decay {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V → V →L[ℝ] V) {Q : Set V} (hQ : IsOpen Q) (hJ : ContDiffOn ℝ ∞ J Q)
    (hJ2 : ∀ y ∈ Q, ∀ v, J y (J y v) = -v) {q0 : V} (hq0 : q0 ∈ Q)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    ∃ η > (0:ℝ), ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ (β : PlaneCoord → V) (T0 T3 : ℝ),
      ContDiffOn ℝ ∞ β {y | T0 < y 1 ∧ y 1 < T3} →
      (∀ y, T0 < y 1 → y 1 < T3 → β (y + planeDir 0) = β y) →
      (∀ y, T0 < y 1 → y 1 < T3 → ‖β y - q0‖ < η) →
      (∀ y, T0 < y 1 → y 1 < T3 →
        fderiv ℝ β y (planeDir 0) = (2 * Real.pi) • J (β y) (fderiv ℝ β y (planeDir 1))) →
      ∀ y, T0 + 3 ≤ y 1 → y 1 ≤ T3 - 3 →
        ‖iteratedFDeriv ℝ m (fun z => β z - ∫ t in Ioc (0:ℝ) 1, β !₂[t, (T0 + T3) / 2]) y‖ ≤
          C * Real.exp (-ν * min (y 1 - T0) (T3 - y 1)) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have h2π : (0:ℝ) < 2 * Real.pi := by positivity
  have h2π1 : (2 * Real.pi)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have := Real.pi_gt_three
    linarith
  have h00 : (planeDir 0) 0 = 1 := by simp [planeDir]
  have h01 : (planeDir 0) 1 = 0 := by simp [planeDir]
  have h10 : (planeDir 1) 0 = 0 := by simp [planeDir]
  have h11 : (planeDir 1) 1 = 1 := by simp [planeDir]
  have hnd : ∀ i, ‖planeDir i‖ = 1 := fun i => by
    show ‖EuclideanSpace.single i (1:ℝ)‖ = 1
    rw [EuclideanSpace.norm_single, norm_one]
  have hcoord : ∀ (v : PlaneCoord) (i : Fin 2), |v i| ≤ ‖v‖ := fun v i => by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using this
  -- the two affine charts
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] PlaneCoord,
      ∀ z, L z = z.im • (2 * Real.pi)⁻¹ • planeDir 0 + z.re • planeDir 1 := by
    refine ⟨Complex.imCLM.smulRight ((2 * Real.pi)⁻¹ • planeDir 0) +
      Complex.reCLM.smulRight (planeDir 1), fun z => ?_⟩
    rfl
  obtain ⟨Li, hLi⟩ : ∃ Li : PlaneCoord →L[ℝ] ℂ,
      ∀ v, Li v = ((v 1 : ℝ) : ℂ) + ((2 * Real.pi * v 0 : ℝ) : ℂ) * Complex.I := by
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (1 : ℂ) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I), fun v => ?_⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, Complex.real_smul]
    push_cast
    ring
  have hLn : ∀ z, ‖L z‖ ≤ 2 * ‖z‖ := by
    intro z
    rw [hL, two_mul ‖z‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, hnd, mul_one, Real.norm_of_nonneg (inv_nonneg.2 h2π.le),
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2π1).trans (Complex.abs_im_le_abs z)
    · rw [norm_smul, hnd, mul_one, Real.norm_eq_abs]
      exact Complex.abs_re_le_abs z
  have hL1 : ∀ z, (L z) 1 = z.re := fun z => by
    rw [hL]
    simp [h01, h11]
  have hL_one : L 1 = planeDir 1 := by rw [hL]; simp
  have hL_I : L Complex.I = (2 * Real.pi)⁻¹ • planeDir 0 := by rw [hL]; simp
  have hLLi : ∀ v, L (Li v) = v := by
    intro v
    have hre : (Li v).re = v 1 := by rw [hLi]; simp
    have him : (Li v).im = 2 * Real.pi * v 0 := by rw [hLi]; simp
    have hv : (2 * Real.pi * v 0) * (2 * Real.pi)⁻¹ = v 0 := by
      field_simp
    rw [hL, hre, him, smul_smul, hv]
    ext i
    fin_cases i
    · simp [h00, h10]
    · simp [h01, h11]
  have hLin : ‖Li‖ ≤ 9 := by
    refine Li.opNorm_le_bound (by norm_num) fun v => ?_
    rw [hLi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos h2π]
    have h1 := hcoord v 1
    have h2 : 2 * Real.pi * |v 0| ≤ 8 * ‖v‖ :=
      mul_le_mul (by linarith) (hcoord v 0) (abs_nonneg _) (by norm_num)
    linarith
  -- interior estimates
  obtain ⟨ηU, hηU, HU⟩ := uniform_interior (P := ℝ) (V := V) (J := J) (Q := Q) hQ hJ hJ2
    (N := fun _ => 0) (U := univ) isOpen_univ contDiffOn_const (p0 := 0) (x0 := 0) (y0 := q0)
    (mem_univ _) hq0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min ηU (1/4) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min hηU (by norm_num)
  have hrU : r ≤ ηU := hr ▸ min_le_left _ _
  have hr4 : r ≤ 1/4 := hr ▸ min_le_right _ _
  choose Cint hCint using fun k => HU r hr0 hrU k
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ k, B k = Cint k * 9 ^ k := ⟨_, fun _ => rfl⟩
  -- the angular circle decay
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (1 + ν) / 2 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hμ1 : μ < 1 := by rw [hμ]; linarith
  obtain ⟨ηN, hηN, CN, hCN, HN⟩ :=
    neck_C0 J Q hQ hJ q0 hq0 (fun a => hJ2 q0 hq0 a) hμ0 hμ1
  -- smallness of the first derivative
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℕ → ℝ, ∀ k, B1 k = if k = 0 then 1 else B k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C1, hC1, H1⟩ := iteratedFDeriv_interp 1 (θ := 1/2) (by norm_num) (by norm_num)
    (r := 1) one_pos B1 (K := 1) zero_le_one
  obtain ⟨δQ, hδQ, hballQ⟩ := Metric.isOpen_iff.mp hQ _ hq0
  obtain ⟨ε1, hε1⟩ : ∃ ε1 : ℝ, ε1 = ηN / (C1 + 1) := ⟨_, rfl⟩
  have hε10 : 0 < ε1 := by rw [hε1]; exact div_pos hηN (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min ηU δQ) (min (min ηN 1) (ε1 ^ 2 / 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (lt_min hηU hδQ) (lt_min (lt_min hηN one_pos) (by positivity))
  have hηU' : η ≤ ηU := hη ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hηQ : η ≤ δQ := hη ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hηN' : η ≤ ηN := hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη1 : η ≤ 1 := hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηε : η < ε1 ^ 2 := by
    have h1 : η ≤ ε1 ^ 2 / 2 := hη ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < ε1 ^ 2 := by positivity
    linarith
  have hC1η : C1 * η ^ (1/2 : ℝ) < ηN := by
    have h1 : η ^ (1/2 : ℝ) < ε1 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' hε10]
      exact hηε
    have h2 : (C1 + 1) * ε1 = ηN := by
      rw [hε1]
      field_simp
    have h3 : C1 * η ^ (1/2 : ℝ) ≤ C1 * ε1 := mul_le_mul_of_nonneg_left h1.le hC1
    nlinarith
  refine ⟨η, hη0, fun m => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CN * ηN * Real.exp 3 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℕ → ℝ, ∀ k, B2 k = if k = 0 then K else B k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C2, hC2, H2⟩ := iteratedFDeriv_interp m (θ := μ) hμ0.le hμ1
    (r := 1/2) (by norm_num) B2 (K := K) hK0
  refine ⟨C2, hC2, fun β T0 T3 hβ hper hclose heq y hy0 hy3 => ?_⟩
  have hopen : IsOpen {y : PlaneCoord | T0 < y 1 ∧ y 1 < T3} := by
    have hc : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hat : ∀ y : PlaneCoord, T0 < y 1 → y 1 < T3 → ContDiffAt ℝ ∞ β y := fun y h1 h2 =>
    hβ.contDiffAt (hopen.mem_nhds ⟨h1, h2⟩)
  -- bounded derivatives
  have hbound : ∀ (k : ℕ) (y : PlaneCoord), T0 + 1 ≤ y 1 → y 1 ≤ T3 - 1 →
      ‖iteratedFDeriv ℝ k β y‖ ≤ B k := by
    intro k y h1 h2
    obtain ⟨f, hf⟩ : ∃ f : ℂ → V, ∀ z, f z = β (y + L z) := ⟨_, fun _ => rfl⟩
    have hin : ∀ w ∈ ball (0:ℂ) r, T0 < (y + L w) 1 ∧ (y + L w) 1 < T3 := by
      intro w hw
      have h3 : |w.re| < r := lt_of_le_of_lt (Complex.abs_re_le_abs w) (mem_ball_zero_iff.mp hw)
      rw [abs_lt] at h3
      rw [PiLp.add_apply, hL1]
      constructor <;> linarith [h3.1, h3.2]
    have hfe : f = fun z => β (y + L z) := funext hf
    have hfat : ∀ w ∈ ball (0:ℂ) r, ContDiffAt ℝ ∞ f w := by
      intro w hw
      rw [hfe]
      exact (hat _ (hin w hw).1 (hin w hw).2).comp w (contDiff_const.add L.contDiff).contDiffAt
    have hfd : ∀ w ∈ ball (0:ℂ) r, ∀ v : ℂ, fderiv ℝ f w v = fderiv ℝ β (y + L w) (L v) := by
      intro w hw v
      have h3 : HasFDerivAt (fun z => y + L z) L w := by
        simpa using (hasFDerivAt_const y w).add L.hasFDerivAt
      have h4 : HasFDerivAt f ((fderiv ℝ β (y + L w)).comp L) w := by
        rw [hfe]
        exact ((hat _ (hin w hw).1 (hin w hw).2).differentiableAt
          (by exact_mod_cast le_top)).hasFDerivAt.comp w h3
      rw [h4.fderiv]
      rfl
    have h5 := hCint k 0 (mem_ball_self hηU) 0 (mem_ball_self hηU) f hfat
      (fun w hw => by
        rw [hf]
        exact (hclose _ (hin w hw).1 (hin w hw).2).trans_le hηU')
      (fun w hw => by
        rw [hfd w hw, hfd w hw, hL_I, hL_one, _root_.map_smul,
          heq _ (hin w hw).1 (hin w hw).2, smul_smul, inv_mul_cancel₀ h2π.ne', one_smul, hf]
        simp)
    have h6 := norm_iteratedFDeriv_affine Li (β := β) (g := f) y (O := ball 0 r) isOpen_ball
      (mem_ball_self hr0) (fun w hw => (hfat w hw).contDiffWithinAt)
      (Eventually.of_forall fun z => by
        rw [hf, hLLi, add_sub_cancel]) k
    rw [hB]
    exact h6.trans (mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) hLin k)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans h5))
  -- points of a ball stay in the strip
  have hball : ∀ (x z : PlaneCoord) (s : ℝ), z ∈ ball x s → x 1 - s < z 1 ∧ z 1 < x 1 + s := by
    intro x z s hz
    have h1 := hcoord (z - x) 1
    rw [PiLp.sub_apply] at h1
    have h2 := lt_of_le_of_lt h1 (mem_ball_iff_norm.mp hz)
    rw [abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  -- small first derivative
  have hsmall : ∀ x : PlaneCoord, T0 + 2 < x 1 → x 1 < T3 - 2 →
      ‖fderiv ℝ β x (planeDir 0)‖ < ηN := by
    intro x h1 h2
    have hin : ∀ z ∈ ball x 1, T0 + 1 ≤ z 1 ∧ z 1 ≤ T3 - 1 := by
      intro z hz
      have h3 := hball x z 1 hz
      constructor <;> linarith [h3.1, h3.2]
    have h4 := H1 PlaneCoord V (fun z => β z - q0) x η hη0.le hη1
      (fun z hz => ((hat z (by linarith [(hin z hz).1]) (by linarith [(hin z hz).2])).sub
        contDiffAt_const).contDiffWithinAt)
      (fun j z hz => by
        rw [hB1]
        cases j with
        | zero =>
          rw [if_pos rfl, norm_iteratedFDeriv_zero]
          exact (hclose z (by linarith [(hin z hz).1]) (by linarith [(hin z hz).2])).le.trans hη1
        | succ j =>
          rw [if_neg (Nat.succ_ne_zero j), iteratedFDeriv_sub_const']
          exact hbound _ z (hin z hz).1 (hin z hz).2)
      (fun z hz => by
        rw [one_mul]
        exact (hclose z (by linarith [(hin z hz).1]) (by linarith [(hin z hz).2])).le)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, fderiv_sub_const] at h4
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt h4 hC1η)
    have := (fderiv ℝ β x).le_opNorm (planeDir 0)
    rwa [hnd, mul_one] at this
  -- the circle average
  obtain ⟨c, hc⟩ : ∃ c : V, c = ∫ t in Ioc (0:ℝ) 1, β !₂[t, (T0 + T3) / 2] := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] PlaneCoord, ∀ p, A p = !₂[p.2, p.1] := by
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeDir 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeDir 0), fun p => ?_⟩
    ext i
    fin_cases i
    · simp [h00, h10]
    · simp [h01, h11]
  have hA1 : ∀ p, (A p) 1 = p.1 := fun p => by rw [hA]; simp
  have hA10 : A (1, 0) = planeDir 1 := by
    rw [hA]
    ext i
    fin_cases i
    · simp [h10]
    · simp [h11]
  have hA01 : A (0, 1) = planeDir 0 := by
    rw [hA]
    ext i
    fin_cases i
    · simp [h00]
    · simp [h01]
  have hC0 : ∀ x : PlaneCoord, T0 + 5/2 ≤ x 1 → x 1 ≤ T3 - 5/2 →
      ‖β x - c‖ ≤ CN * ηN * Real.exp (-μ * (min (x 1 - T0) (T3 - x 1) - 5/2)) := by
    intro x h1 h2
    have hI : ∀ s ∈ Ioo (T0 + 2) (T3 - 2), ∀ θ : ℝ,
        T0 + 2 < (A (s, θ)) 1 ∧ (A (s, θ)) 1 < T3 - 2 := fun s hs θ => by
      rw [hA1]; exact hs
    have hwat : ∀ p : ℝ × ℝ, T0 < (A p) 1 → (A p) 1 < T3 →
        HasFDerivAt (β ∘ A) ((fderiv ℝ β (A p)).comp A) p := fun p h3 h4 =>
      (((hat _ h3 h4).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt).comp p
        A.hasFDerivAt
    have hper' : ∀ s ∈ Ioo (T0 + 2) (T3 - 2), ∀ θ : ℝ,
        (β ∘ A) (s, θ + 1) = (β ∘ A) (s, θ) := by
      intro s hs θ
      have h3 := hI s hs θ
      have e : A (s, θ + 1) = A (s, θ) + planeDir 0 := by
        rw [← hA01, ← map_add]
        simp
      rw [Function.comp_apply, Function.comp_apply, e]
      exact hper _ (by linarith [h3.1]) (by linarith [h3.2])
    have hdT : ∀ s ∈ Ioo (T0 + 2) (T3 - 2), ∀ θ : ℝ,
        dT (β ∘ A) (s, θ) = fderiv ℝ β (A (s, θ)) (planeDir 0) := by
      intro s hs θ
      have h3 := hI s hs θ
      rw [dT, (hwat (s, θ) (by linarith [h3.1]) (by linarith [h3.2])).fderiv,
        ContinuousLinearMap.comp_apply, hA01]
    have hdS : ∀ s ∈ Ioo (T0 + 2) (T3 - 2), ∀ θ : ℝ,
        dS (β ∘ A) (s, θ) = fderiv ℝ β (A (s, θ)) (planeDir 1) := by
      intro s hs θ
      have h3 := hI s hs θ
      rw [dS, (hwat (s, θ) (by linarith [h3.1]) (by linarith [h3.2])).fderiv,
        ContinuousLinearMap.comp_apply, hA10]
    have hQw : ∀ y : PlaneCoord, T0 < y 1 → y 1 < T3 → β y ∈ Q := fun y h3 h4 =>
      hballQ (mem_ball_iff_norm.mpr ((hclose y h3 h4).trans_le hηQ))
    have h5 := HN (Ioo (T0 + 2) (T3 - 2)) isOpen_Ioo (T0 + 5/2) (T3 - 5/2)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (β ∘ A)
      (fun p hp => by
        have h3 := hI p.1 hp.1 p.2
        exact ((hat _ (by linarith [h3.1]) (by linarith [h3.2])).comp p
          A.contDiff.contDiffAt).contDiffWithinAt)
      hper'
      (fun s hs θ => by
        have h3 := hI s hs θ
        have h4 := heq (A (s, θ)) (by linarith [h3.1]) (by linarith [h3.2])
        have h6 := hQw (A (s, θ)) (by linarith [h3.1]) (by linarith [h3.2])
        rw [hdS s hs θ, hdT s hs θ, h4, Function.comp_apply, _root_.map_smul, hJ2 _ h6,
          smul_neg, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h2π.ne', one_smul])
      (fun s hs θ => by
        have h3 := hI s hs θ
        refine ⟨hQw _ (by linarith [h3.1]) (by linarith [h3.2]),
          (hclose _ (by linarith [h3.1]) (by linarith [h3.2])).trans_le hηN', ?_⟩
        rw [hdT s hs θ]
        exact hsmall _ h3.1 h3.2)
      ηN
    by_cases hlen : T0 + 5/2 ≤ T3 - 5/2
    swap
    · exact absurd (h1.trans h2) hlen
    have hend : ∀ T ∈ Icc (T0 + 5/2) (T3 - 5/2), ∀ θ : ℝ, ‖dT (β ∘ A) (T, θ)‖ ≤ ηN := by
      intro T hT θ
      have hT' : T ∈ Ioo (T0 + 2) (T3 - 2) := ⟨by linarith [hT.1], by linarith [hT.2]⟩
      have h3 := hI T hT' θ
      rw [hdT T hT' θ]
      exact (hsmall _ h3.1 h3.2).le
    have h7 := h5 (hend _ (left_mem_Icc.2 hlen)) (hend _ (right_mem_Icc.2 hlen)) (x 1) ⟨h1, h2⟩
      (x 0)
    have hx : (β ∘ A) (x 1, x 0) = β x := by
      rw [Function.comp_apply, hA]
      congr 1
      ext i
      fin_cases i <;> rfl
    have hcw : (∫ t in (0:ℝ)..1, (β ∘ A) ((T0 + 5/2 + (T3 - 5/2)) / 2, t)) = c := by
      rw [hc, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show β (A ((T0 + 5/2 + (T3 - 5/2)) / 2, t)) = β !₂[t, (T0 + T3) / 2]
      rw [hA]
      congr 2
      ring_nf
    have hmin : min (x 1 - (T0 + 5/2)) (T3 - 5/2 - x 1) =
        min (x 1 - T0) (T3 - x 1) - 5/2 := by
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    rw [hx, hcw, hmin] at h7
    exact h7
  -- all derivatives
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (y 1 - T0) (T3 - y 1) := ⟨_, rfl⟩
  rw [← hd]
  have hd3 : 3 ≤ d := by rw [hd]; exact le_min (by linarith) (by linarith)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.exp (-μ * d) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have hℓ1 : ℓ ≤ 1 := by
    rw [hℓ, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hμ0.le (by linarith)
  have hin : ∀ z ∈ ball y (1/2), T0 + 5/2 ≤ z 1 ∧ z 1 ≤ T3 - 5/2 := by
    intro z hz
    have h3 := hball y z (1/2) hz
    constructor <;> linarith [h3.1, h3.2]
  have hKz : ∀ z ∈ ball y (1/2), ‖β z - c‖ ≤ K * ℓ := by
    intro z hz
    have h3 := hC0 z (hin z hz).1 (hin z hz).2
    refine h3.trans ?_
    rw [hK, hℓ, mul_assoc (CN * ηN), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h4 := hball y z (1/2) hz
    have h5 : d - 1/2 ≤ min (z 1 - T0) (T3 - z 1) := by
      have h6 : d ≤ y 1 - T0 := hd ▸ min_le_left _ _
      have h7 : d ≤ T3 - y 1 := hd ▸ min_le_right _ _
      exact le_min (by linarith [h4.1]) (by linarith [h4.2])
    have h8 : μ * (d - 1/2 - 5/2) ≤ μ * (min (z 1 - T0) (T3 - z 1) - 5/2) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0.le
    nlinarith
  have h9 := H2 PlaneCoord V (fun z => β z - c) y ℓ hℓ0 hℓ1
    (fun z hz => ((hat z (by linarith [(hin z hz).1]) (by linarith [(hin z hz).2])).sub
      contDiffAt_const).contDiffWithinAt)
    (fun j z hz => by
      rw [hB2]
      cases j with
      | zero =>
        rw [if_pos rfl, norm_iteratedFDeriv_zero]
        exact (hKz z hz).trans (mul_le_of_le_one_right hK0 hℓ1)
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero j), iteratedFDeriv_sub_const']
        exact hbound _ z (by linarith [(hin z hz).1]) (by linarith [(hin z hz).2]))
    hKz
  refine h9.trans (mul_le_mul_of_nonneg_left ?_ hC2)
  rw [hℓ, ← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  have h10 : ν ≤ μ * μ := by
    rw [hμ]
    nlinarith [sq_nonneg (1 - ν)]
  have h11 : ν * d ≤ μ * μ * d := mul_le_mul_of_nonneg_right h10 (by linarith)
  nlinarith

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
