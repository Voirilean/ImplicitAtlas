import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetSmooth

/-!
# Exponential decay of disc pullbacks on a half-cylinder

If `H : ℂ → E` is `ContDiffOn ℝ ∞` on `Metric.ball 0 r` (`r > 0`), then pulling `H` back along
`disc y = exp (-y 1 - 2π i y 0)` gives exponential decay `‖H (disc y) - H 0‖ ≤ C e^{-y 1}` and
`‖partialWord w (H ∘ disc) y‖ ≤ C e^{-y 1}` for all `1 ≤ w.length ≤ k` and `y 1 ≥ -log (r / 2)`.
For a `1`-periodic smooth function `F : PlaneCoord → E` on `y 1 > -1/4` that agrees with
`H ∘ disc` for large `y 1`, compactness of `[0, 1] × [0, R]` extends the bound to all `y 1 ≥ 0`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Linear log-coordinate map `y ↦ -y 1 - 2π i y 0` from `PlaneCoord` to `ℂ`. -/
def discLogCLM : PlaneCoord →L[ℝ] ℂ :=
  ((-1 : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))) +
  ((-(2 * Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))))

lemma discLogCLM_apply (y : PlaneCoord) :
    discLogCLM y = (-(y 1 : ℂ)) + (-(2 * Real.pi * y 0 : ℂ)) * Complex.I := by
  simp only [discLogCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  change (-1 : ℂ) * (y 1 : ℂ) + (-(2 * (Real.pi : ℂ)) * Complex.I) * (y 0 : ℂ) = _
  ring

/-- `disc y = Complex.exp (discLogCLM y)`. -/
lemma disc_eq_exp (y : PlaneCoord) : disc y = Complex.exp (discLogCLM y) := by
  rw [discLogCLM_apply]
  apply Complex.ext
  · change Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) = _
    rw [Complex.exp_re]; simp [Real.cos_neg]
  · change -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) = _
    rw [Complex.exp_im]; simp [Real.sin_neg, mul_neg]

lemma norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  rw [disc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp, discLogCLM_apply]
  simp

lemma contDiff_disc : ContDiff ℝ ∞ disc := by
  have h : disc = fun y => Complex.exp (discLogCLM y) := funext disc_eq_exp
  rw [h]
  exact (ContDiff.restrict_scalars (𝕜' := ℂ) ℝ Complex.contDiff_exp).comp discLogCLM.contDiff

/-- Direction coefficient `discLogCLM (planeDir d)`. -/
def discDirCoeff (d : Fin 2) : ℂ :=
  if d = 0 then -(2 * Real.pi : ℂ) * Complex.I else -1

lemma discLogCLM_planeDir (d : Fin 2) : discLogCLM (planeDir d) = discDirCoeff d := by
  rw [discLogCLM_apply, discDirCoeff]
  fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]

lemma hasFDerivAt_disc (y : PlaneCoord) :
    HasFDerivAt disc
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (disc y)).restrictScalars ℝ).comp
        discLogCLM) y := by
  have h1 : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (discLogCLM y))).restrictScalars ℝ)
      (discLogCLM y) :=
    (Complex.hasDerivAt_exp (discLogCLM y)).hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp y discLogCLM.hasFDerivAt
  have heq : (Complex.exp ∘ ⇑discLogCLM) = disc := funext fun z => (disc_eq_exp z).symm
  rw [heq, ← disc_eq_exp] at h2
  exact h2

lemma fderiv_disc_planeDir (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ disc y (planeDir d) = discDirCoeff d * disc y := by
  rw [(hasFDerivAt_disc y).fderiv]
  simp [discLogCLM_planeDir]

/-- Differential operator on `ℂ → E` corresponding to `∂_d` pulled back by `disc`. -/
def opDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin 2) (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z (discDirCoeff d * z)

/-- Iterated `opDisc` along a word of directions. -/
def opDiscWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Fin 2) → (ℂ → E) → (ℂ → E)
  | [], f => f
  | d :: w, f => opDisc d (opDiscWord w f)

lemma opDisc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin 2) (f : ℂ → E) : opDisc d f 0 = 0 := by
  simp [opDisc]

lemma opDiscWord_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : List (Fin 2)} (hw : w ≠ []) (f : ℂ → E) : opDiscWord w f 0 = 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons d w' => exact opDisc_zero d (opDiscWord w' f)

lemma opDisc_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r)) (d : Fin 2) :
    ContDiffOn ℝ ∞ (opDisc d f) (Metric.ball 0 r) :=
  (hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
    (contDiffOn_const.mul contDiffOn_id)

lemma opDiscWord_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r)) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (opDiscWord w f) (Metric.ball 0 r)
  | [] => hf
  | d :: w => opDisc_contDiffOn (opDiscWord_contDiffOn hf w) d

/-- `partialWord w (f ∘ disc) y = opDiscWord w f (disc y)` wherever `disc y ∈ ball 0 r`. -/
lemma partialWord_comp_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r)) :
    ∀ (w : List (Fin 2)) (y : PlaneCoord), disc y ∈ Metric.ball 0 r →
      partialWord w (f ∘ disc) y = opDiscWord w f (disc y)
  | [], _, _ => rfl
  | d :: w, y, hy => by
    have hU : IsOpen (disc ⁻¹' Metric.ball 0 r) :=
      Metric.isOpen_ball.preimage contDiff_disc.continuous
    have heq : partialWord w (f ∘ disc) =ᶠ[𝓝 y] (fun z => opDiscWord w f (disc z)) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_comp_disc hf w z hz
    have hfd_eq : fderiv ℝ (partialWord w (f ∘ disc)) y =
        fderiv ℝ (fun z => opDiscWord w f (disc z)) y := heq.fderiv_eq
    have hdiff_op : DifferentiableAt ℝ (opDiscWord w f) (disc y) :=
      ((opDiscWord_contDiffOn hf w).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)
    have hcomp : HasFDerivAt (fun z => opDiscWord w f (disc z))
        ((fderiv ℝ (opDiscWord w f) (disc y)).comp (fderiv ℝ disc y)) y := by
      have h1 := hdiff_op.hasFDerivAt
      have h2 := (hasFDerivAt_disc y)
      rw [h2.fderiv]
      exact h1.comp y h2
    simp only [partialWord, opDiscWord, opDisc, hfd_eq, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_disc_planeDir]

/-- Lipschitz bound on `closedBall 0 (r / 2)` for a smooth map on `ball 0 r`. -/
lemma exists_lipschitz_on_half_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {H : ℂ → E} (hH : ContDiffOn ℝ ∞ H (Metric.ball 0 r)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (r / 2), ‖H z - H 0‖ ≤ L * ‖z‖ := by
  have hsub : Metric.closedBall (0 : ℂ) (r / 2) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont_fd : ContinuousOn (fun z => ‖fderiv ℝ H z‖) (Metric.closedBall (0 : ℂ) (r / 2)) :=
    ((hH.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hsub).norm
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont_fd
  refine ⟨max L 0, le_max_right _ _, fun z hz => ?_⟩
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℂ) (r / 2), ‖fderiv ℝ H x‖ ≤ max L 0 := fun x hx => by
    have h1 := hL x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have hdiff : ∀ x ∈ Metric.closedBall (0 : ℂ) (r / 2), DifferentiableAt ℝ H x := fun x hx =>
    (hH.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (r / 2) :=
    Metric.mem_closedBall_self (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hdiff x hx) hbound (convex_closedBall (0 : ℂ) (r / 2)) h0 hz
  simpa only [sub_zero] using hmvt

/-- Exponential decay of `H ∘ disc - H 0` and all derivatives `partialWord w (H ∘ disc)`
for `1 ≤ w.length ≤ k` on `y 1 ≥ -Real.log (r / 2)`. -/
lemma disc_decay_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {H : ℂ → E} (hH : ContDiffOn ℝ ∞ H (Metric.ball 0 r)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : PlaneCoord, -Real.log (r / 2) ≤ y 1 →
        ‖H (disc y) - H 0‖ ≤ C * Real.exp (-y 1) ∧
        ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k →
          ‖partialWord w (H ∘ disc) y‖ ≤ C * Real.exp (-y 1) := by
  obtain ⟨L0, hL0_nn, hL0⟩ := exists_lipschitz_on_half_ball hr hH
  have hwords : ∀ n : ℕ, ∀ w : Fin n → Fin 2,
      ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (r / 2),
        ‖opDiscWord (List.ofFn w) H z - opDiscWord (List.ofFn w) H 0‖ ≤ L * ‖z‖ := fun n w =>
    exists_lipschitz_on_half_ball hr (opDiscWord_contDiffOn hH (List.ofFn w))
  choose Lw hLw_nn hLw using hwords
  let C : ℝ := L0 + ∑ n ∈ Finset.Icc 1 k, ∑ w : Fin n → Fin 2, Lw n w
  have hC_nn : 0 ≤ C := add_nonneg hL0_nn (Finset.sum_nonneg fun n _ =>
    Finset.sum_nonneg fun w _ => hLw_nn n w)
  refine ⟨C, hC_nn, fun y hy => ?_⟩
  have hdy_mem : disc y ∈ Metric.closedBall (0 : ℂ) (r / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_disc]
    have hlog : -y 1 ≤ Real.log (r / 2) := by linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by linarith))
  have hdy_ball : disc y ∈ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (by linarith) hdy_mem
  have hL0_le : L0 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
    Finset.sum_nonneg fun w _ => hLw_nn n w)
  refine ⟨?_, fun w hw1 hwk => ?_⟩
  · calc ‖H (disc y) - H 0‖ ≤ L0 * ‖disc y‖ := hL0 (disc y) hdy_mem
      _ = L0 * Real.exp (-y 1) := by rw [norm_disc]
      _ ≤ C * Real.exp (-y 1) :=
          mul_le_mul_of_nonneg_right hL0_le (Real.exp_pos _).le
  · have hw_ne : w ≠ [] := by intro h; simp [h] at hw1
    let wf : Fin w.length → Fin 2 := fun i => w.get i
    have hofFn : List.ofFn wf = w := List.ofFn_get w
    rw [partialWord_comp_disc hH w y hdy_ball, ← hofFn]
    have h0 : opDiscWord (List.ofFn wf) H 0 = 0 := by
      rw [hofFn]; exact opDiscWord_zero hw_ne H
    have hLw_le : Lw w.length wf ≤ C := by
      have h1 : Lw w.length wf ≤ ∑ u : Fin w.length → Fin 2, Lw w.length u :=
        Finset.single_le_sum (fun u _ => hLw_nn w.length u) (Finset.mem_univ wf)
      have h2 : ∑ u : Fin w.length → Fin 2, Lw w.length u ≤
          ∑ n ∈ Finset.Icc 1 k, ∑ u : Fin n → Fin 2, Lw n u :=
        Finset.single_le_sum (f := fun n => ∑ u : Fin n → Fin 2, Lw n u)
          (fun n _ => Finset.sum_nonneg fun u _ => hLw_nn n u)
          (Finset.mem_Icc.mpr ⟨hw1, hwk⟩)
      exact (h1.trans h2).trans (le_add_of_nonneg_left hL0_nn)
    calc ‖opDiscWord (List.ofFn wf) H (disc y)‖
        = ‖opDiscWord (List.ofFn wf) H (disc y) - opDiscWord (List.ofFn wf) H 0‖ := by
          rw [h0, sub_zero]
      _ ≤ Lw w.length wf * ‖disc y‖ := hLw w.length wf (disc y) hdy_mem
      _ = Lw w.length wf * Real.exp (-y 1) := by rw [norm_disc]
      _ ≤ C * Real.exp (-y 1) :=
          mul_le_mul_of_nonneg_right hLw_le (Real.exp_pos _).le

lemma extend_decay_to_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PlaneCoord → E} {v : E} {k : ℕ} {ε R C₀ : ℝ}
    (hε : 0 < ε) (_hR : 0 ≤ R) (hC₀ : 0 ≤ C₀)
    (hsmooth : ContDiffOn ℝ ∞ F {y : PlaneCoord | -ε < y 1})
    (hper : ∀ y : PlaneCoord, -ε < y 1 → F (y + planeDir 0) = F y)
    (hdecay : ∀ y : PlaneCoord, R ≤ y 1 →
      ‖F y - v‖ ≤ C₀ * Real.exp (-y 1) ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k →
        ‖partialWord w F y‖ ≤ C₀ * Real.exp (-y 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 0 ≤ y 1 →
      ‖F y - v‖ ≤ C * Real.exp (-y 1) ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k →
        ‖partialWord w F y‖ ≤ C * Real.exp (-y 1) := by
  have hU : IsOpen {y : PlaneCoord | -ε < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let K : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 R}
  have hK_cpt : IsCompact K := by
    have hhomeo : IsCompact ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Icc (0 : ℝ) 1 else Icc 0 R))) :=
      (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    convert hhomeo using 1; ext y; constructor
    · rintro ⟨h0, h1⟩; refine ⟨fun i => y i, fun i _ => by fin_cases i <;> simpa using ‹_›, by ext i; simp⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa using hx 0 (mem_univ _), by simpa using hx 1 (mem_univ _)⟩
  have hK_sub : K ⊆ {y : PlaneCoord | -ε < y 1} := fun y hy => by change -ε < y 1; linarith [hy.2.1]
  have hcont0 : ContinuousOn (fun y => ‖F y - v‖) K :=
    ((hsmooth.continuousOn.mono hK_sub).sub continuousOn_const).norm
  obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuousOn hcont0
  have hMw : ∀ n : ℕ, ∀ w : Fin n → Fin 2,
      ∃ M : ℝ, ∀ y ∈ K, ‖partialWord (List.ofFn w) F y‖ ≤ M := fun n w => by
    have hcw : ContinuousOn (fun y => ‖partialWord (List.ofFn w) F y‖) K :=
      ((partialWord_contDiffOn hU hsmooth (List.ofFn w)).continuousOn.mono hK_sub).norm
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hcw
    exact ⟨M, fun y hy => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM y hy⟩
  choose Mw hMw using hMw
  have hshift1 : ∀ (m : ℤ) (y : PlaneCoord), (y + (m : ℝ) • planeDir 0) 1 = y 1 := fun m y => by
    simp [planeDir, EuclideanSpace.single_apply]
  have hper_int : ∀ (m : ℤ) (y : PlaneCoord), -ε < y 1 → F (y + (m : ℝ) • planeDir 0) = F y := by
    intro m
    induction m using Int.induction_on with
    | hz => intro y _; simp
    | hp n ih =>
      intro y hy
      have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [h1, hper _ (by rw [hshift1]; exact hy), ih y hy]
    | hn n ih =>
      intro y hy
      have h1 : (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
          y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
        push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
      rw [← hper (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) (by rw [hshift1]; exact hy), h1, ih y hy]
  have hper_word : ∀ (w : List (Fin 2)) (m : ℤ) (y : PlaneCoord), -ε < y 1 →
      partialWord w F (y + (m : ℝ) • planeDir 0) = partialWord w F y := by
    intro w m
    induction w with
    | nil => exact hper_int m
    | cons d w ih =>
      intro y hy
      simp only [partialWord]
      have hev : (fun z => partialWord w F (z + (m : ℝ) • planeDir 0)) =ᶠ[𝓝 y] partialWord w F := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ih z hz
      have hfd : fderiv ℝ (fun z => partialWord w F (z + (m : ℝ) • planeDir 0)) y =
          fderiv ℝ (partialWord w F) (y + (m : ℝ) • planeDir 0) :=
        fderiv_comp_add_right _
      rw [← hfd, hev.fderiv_eq]
  let M : ℝ := max M0 0 + ∑ n ∈ Finset.Icc 1 k, ∑ w : Fin n → Fin 2, max (Mw n w) 0
  have hM_nn : 0 ≤ M := add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun w _ => le_max_right _ _)
  let C : ℝ := max C₀ (M * Real.exp R)
  have hC_nn : 0 ≤ C := le_trans hC₀ (le_max_left _ _)
  refine ⟨C, hC_nn, fun y hy0 => ?_⟩
  by_cases hyR : R ≤ y 1
  · obtain ⟨h0, hw⟩ := hdecay y hyR
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
      fun w hw1 hwk => (hw w hw1 hwk).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  · push_neg at hyR
    let m : ℤ := ⌊y 0⌋
    let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
    have hy'_mem : y' ∈ K := by
      refine ⟨?_, ?_⟩
      · change y' 0 ∈ Icc 0 1
        have hy0' : y' 0 = Int.fract (y 0) := by
          rw [Int.fract]
          change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]
          ring
        rw [hy0']
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change y' 1 ∈ Icc 0 R
        have hy1' : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
        rw [hy1']; exact ⟨hy0, hyR.le⟩
    have hexp : 1 ≤ Real.exp R * Real.exp (-y 1) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    refine ⟨?_, fun w hw1 hwk => ?_⟩
    · have hFeq : F y = F y' := (hper_int (-m) y (by linarith)).symm
      rw [hFeq]
      have h1 : ‖F y' - v‖ ≤ M0 := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM0 y' hy'_mem
      have h2 : M0 ≤ M := (le_max_left M0 0).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun w _ => le_max_right _ _))
      calc ‖F y' - v‖ ≤ M := h1.trans h2
        _ ≤ M * (Real.exp R * Real.exp (-y 1)) := le_mul_of_one_le_right hM_nn hexp
        _ = (M * Real.exp R) * Real.exp (-y 1) := by ring
        _ ≤ C * Real.exp (-y 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have hweq : partialWord w F y = partialWord w F y' := (hper_word w (-m) y (by linarith)).symm
      rw [hweq]
      let wf : Fin w.length → Fin 2 := fun i => w.get i
      have hofFn : List.ofFn wf = w := List.ofFn_get w
      rw [← hofFn]
      have h1 : ‖partialWord (List.ofFn wf) F y'‖ ≤ max (Mw w.length wf) 0 :=
        (hMw w.length wf y' hy'_mem).trans (le_max_left _ _)
      have h2 : max (Mw w.length wf) 0 ≤ M := by
        have ha : max (Mw w.length wf) 0 ≤ ∑ u : Fin w.length → Fin 2, max (Mw w.length u) 0 :=
          Finset.single_le_sum (f := fun u => max (Mw w.length u) 0)
            (fun u _ => le_max_right _ _) (Finset.mem_univ wf)
        have hb : ∑ u : Fin w.length → Fin 2, max (Mw w.length u) 0 ≤
            ∑ n ∈ Finset.Icc 1 k, ∑ u : Fin n → Fin 2, max (Mw n u) 0 :=
          Finset.single_le_sum (f := fun n => ∑ u : Fin n → Fin 2, max (Mw n u) 0)
            (fun n _ => Finset.sum_nonneg fun u _ => le_max_right _ _)
            (Finset.mem_Icc.mpr ⟨hw1, hwk⟩)
        exact (ha.trans hb).trans (le_add_of_nonneg_left (le_max_right M0 0))
      calc ‖partialWord (List.ofFn wf) F y'‖ ≤ M := h1.trans h2
        _ ≤ M * (Real.exp R * Real.exp (-y 1)) := le_mul_of_one_le_right hM_nn hexp
        _ = (M * Real.exp R) * Real.exp (-y 1) := by ring
        _ ≤ C * Real.exp (-y 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
