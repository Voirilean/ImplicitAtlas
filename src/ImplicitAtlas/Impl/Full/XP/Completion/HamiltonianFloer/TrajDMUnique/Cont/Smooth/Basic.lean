import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

/-!
# Smooth-locus limit of canonical cross-ratio points along a base sequence

Normal-family argument for `SmoothLocusLimitStep`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Smooth.Basic


/-! ## The Riemann sphere inside `ℝ³` -/

abbrev S2 : Type := ImplicitAtlas.Full.AN.RiemannSphere

/-- Instance search for `T2Space R3` is very slow in this import closure; provide it directly. -/
local instance (priority := high) instT2R3 : T2Space R3 := by
  refine ⟨fun x y hxy => ?_⟩
  have h : 0 < dist x y := dist_pos.mpr hxy
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self (half_pos h), Metric.mem_ball_self (half_pos h),
    Metric.ball_disjoint_ball (by linarith)⟩

def north : R3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]

def flip3 (v : R3) : R3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![v 0, -v 1, -v 2]

def sst : S2 → R3
  | OnePoint.infty => north
  | OnePoint.some z => st z

lemma sst_coe (z : ℂ) : sst (OnePoint.some z) = st z := rfl

lemma sst_infty : sst OnePoint.infty = north := rfl

lemma st_apply0 (z : ℂ) : st z 0 = 2 * z.re / (1 + ‖z‖ ^ 2) := rfl

lemma st_apply1 (z : ℂ) : st z 1 = 2 * z.im / (1 + ‖z‖ ^ 2) := rfl

lemma st_apply2 (z : ℂ) : st z 2 = (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := rfl

lemma st_north_sq (z : ℂ) : ‖st z - north‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h0 : (st z - north) 0 = 2 * z.re / (1 + ‖z‖ ^ 2) := by
    change st z 0 - 0 = _
    rw [st_apply0, sub_zero]
  have h1 : (st z - north) 1 = 2 * z.im / (1 + ‖z‖ ^ 2) := by
    change st z 1 - 0 = _
    rw [st_apply1, sub_zero]
  have h2 : (st z - north) 2 = -2 / (1 + ‖z‖ ^ 2) := by
    change st z 2 - 1 = _
    rw [st_apply2]
    field_simp
    ring
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_three, h0, h1, h2, Real.norm_eq_abs, sq_abs]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
    div_eq_div_iff (pow_ne_zero _ hpos.ne') hpos.ne']
  have hre := norm_sq_eq_re_im z
  generalize ‖z‖ = r at hre ⊢
  linear_combination (-4 * (1 + r ^ 2)) * hre

lemma st_north_le (z : ℂ) : ‖st z - north‖ ≤ 4 * (1 + ‖z‖)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : ‖st z - north‖ ^ 2 ≤ (4 * (1 + ‖z‖)⁻¹) ^ 2 := by
    rw [st_north_sq, mul_pow, inv_pow, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

lemma continuous_sst : Continuous sst := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    change Tendsto (fun z : ℂ => st z) (Bornology.cobounded ℂ) (𝓝 north)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) st_north_le ?_
    have h : Tendsto (fun z : ℂ => (1 + ‖z‖)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 tendsto_norm_cobounded_atTop)
    have h4 := h.const_mul 4
    rwa [mul_zero] at h4
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuous_st.continuousAt

lemma sst_injective : Function.Injective sst := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      apply st_z_ne_one w
      have := congrArg (fun v : R3 => v 2) h
      exact this.symm
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      apply st_z_ne_one z
      have := congrArg (fun v : R3 => v 2) h
      exact this
    | coe w =>
      have := congrArg stInv h
      rw [sst_coe, sst_coe, stInv_st, stInv_st] at this
      rw [this]

lemma tendsto_of_sst {α : Type*} {l : Filter α} {u : α → S2} {a : S2}
    (h : Tendsto (fun k => sst (u k)) l (𝓝 (sst a))) : Tendsto u l (𝓝 a) := by
  rw [tendsto_nhds]
  intro V hV haV
  have hc : IsCompact (Vᶜ : Set S2) := hV.isClosed_compl.isCompact
  have hK : IsClosed (sst '' Vᶜ) := (hc.image continuous_sst).isClosed
  have ha : sst a ∈ (sst '' Vᶜ)ᶜ := by
    rintro ⟨y, hy, hya⟩
    exact hy (sst_injective hya ▸ haV)
  filter_upwards [h (hK.isOpen_compl.mem_nhds ha)] with k hk
  by_contra hcon
  exact hk ⟨u k, hcon, rfl⟩

lemma sst_inv (x : S2) : sst (RiemannSphere.inv x) = flip3 (sst x) := by
  induction x using OnePoint.rec with
  | infty =>
    change st 0 = flip3 north
    ext i
    fin_cases i
    · change st 0 0 = (north : R3) 0
      rw [st_apply0]; simp [north]
    · change st 0 1 = -(north : R3) 1
      rw [st_apply1]; simp [north]
    · change st 0 2 = -(north : R3) 2
      rw [st_apply2]; simp [north]
  | coe z =>
    rw [RiemannSphere.inv_coe]
    split_ifs with hz
    · subst hz
      change north = flip3 (st 0)
      ext i
      fin_cases i
      · change (north : R3) 0 = st 0 0
        rw [st_apply0]; simp [north]
      · change (north : R3) 1 = -st 0 1
        rw [st_apply1]; simp [north]
      · change (north : R3) 2 = -st 0 2
        rw [st_apply2]; simp [north]
    · change st z⁻¹ = flip3 (st z)
      have hn : ‖z‖ ≠ 0 := by simpa using hz
      have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
      have hsq : Complex.normSq z = ‖z‖ ^ 2 := by
        rw [Complex.norm_eq_abs, Complex.sq_abs]
      ext i
      fin_cases i
      · change st z⁻¹ 0 = st z 0
        rw [st_apply0, st_apply0, Complex.inv_re, hsq, norm_inv]
        generalize ‖z‖ = r at hn hpos ⊢
        field_simp
        first | ring1 | exact Or.inl (by ring)
      · change st z⁻¹ 1 = -st z 1
        rw [st_apply1, st_apply1, Complex.inv_im, hsq, norm_inv]
        generalize ‖z‖ = r at hn hpos ⊢
        field_simp
        ring1
      · change st z⁻¹ 2 = -st z 2
        rw [st_apply2, st_apply2, norm_inv]
        generalize ‖z‖ = r at hn hpos ⊢
        field_simp
        first | ring1 | exact Or.inl (by ring)

lemma norm_flip3_sub (v w : R3) : ‖flip3 v - flip3 w‖ = ‖v - w‖ := by
  have h0 : (flip3 v - flip3 w) 0 = (v - w) 0 := rfl
  have h1 : (flip3 v - flip3 w) 1 = -((v - w) 1) := by
    change -v 1 - -w 1 = -(v 1 - w 1); ring
  have h2 : (flip3 v - flip3 w) 2 = -((v - w) 2) := by
    change -v 2 - -w 2 = -(v 2 - w 2); ring
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, h0, h1, h2, norm_neg]

lemma dist_sst_inv (x y : S2) :
    ‖sst (RiemannSphere.inv x) - sst (RiemannSphere.inv y)‖ = ‖sst x - sst y‖ := by
  rw [sst_inv, sst_inv, norm_flip3_sub]


/-! ## Holomorphy of sphere-valued maps in the two charts -/

lemma chartAt_zero : chartAt ℂ (OnePoint.some (0:ℂ) : S2) = RiemannSphere.chart0 := by
  classical
  exact if_neg (OnePoint.coe_ne_infty 0)

lemma chartAt_infty : chartAt ℂ (OnePoint.infty : S2) = RiemannSphere.chartInf := by
  classical
  exact if_pos rfl

lemma diff_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ,ℂ) ω X]
    (x₀ : X) {F : ℂ → X} {w : ℂ}
    (hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F w) (hm : F w ∈ (chartAt ℂ x₀).source) :
    DifferentiableAt ℂ (fun v => chartAt ℂ x₀ (F v)) w := by
  have hc := (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ω) (x := x₀)).contMDiffAt
    ((chartAt ℂ x₀).open_source.mem_nhds hm)
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp w hF)).differentiableAt le_top

lemma diff_toC {F : ℂ → S2} {w : ℂ} (hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F w)
    (hm : F w ≠ OnePoint.infty) : DifferentiableAt ℂ (fun v => RiemannSphere.toC (F v)) w := by
  have := diff_chart (OnePoint.some 0) hF
    (by rw [chartAt_zero]; exact (RiemannSphere.mem_chart0_source _).mpr hm)
  rw [chartAt_zero] at this
  exact this

lemma diff_toC_inv {F : ℂ → S2} {w : ℂ} (hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F w)
    (hm : F w ≠ OnePoint.some 0) :
    DifferentiableAt ℂ (fun v => RiemannSphere.toC (RiemannSphere.inv (F v))) w := by
  have := diff_chart OnePoint.infty hF
    (by rw [chartAt_infty]; exact (RiemannSphere.mem_chartInf_source _).mpr hm)
  rw [chartAt_infty] at this
  exact this

lemma coe_toC {x : S2} (hx : x ≠ OnePoint.infty) :
    (OnePoint.some (RiemannSphere.toC x) : S2) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

lemma inv_ne_infty {x : S2} (hx : x ≠ OnePoint.some 0) :
    RiemannSphere.inv x ≠ OnePoint.infty := by
  intro h
  apply hx
  rw [← RiemannSphere.inv_inv x, h, RiemannSphere.inv_infty]

/-! ## Oscillation of an injective disc omitting two of `0, 1, ∞` -/

lemma eta_eq {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    4 * Real.sqrt (Real.pi ^ 3 /
      Real.log (ρ / (ρ * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))))) = t := by
  have h1 : ρ / (ρ * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2)))
      = Real.exp (16 * Real.pi ^ 3 / t ^ 2) := by
    rw [Real.exp_neg]
    field_simp
  rw [h1, Real.log_exp]
  have h2 : Real.pi ^ 3 / (16 * Real.pi ^ 3 / t ^ 2) = (t / 4) ^ 2 := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by positivity)]
  ring

lemma osc_core {h : ℂ → ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t < 1/4)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 ρ)) (hinj : InjOn h (Metric.ball 0 ρ))
    {α : ℂ} (hα : α = 0 ∨ α = 1) (hα' : α ∉ h '' Metric.ball 0 ρ) :
    ∀ w ∈ Metric.ball (0:ℂ) (ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))),
      ‖st (h w) - st (h 0)‖ ≤ 2 * t := by
  have hρ' : 0 < ρ/2 := by positivity
  have hsub : Metric.closedBall (0:ℂ) (ρ/2) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (ρ/2)).exists_bound_of_continuousOn
    (hh.continuousOn.mono hsub)
  set M : ℝ := max (C + 1) 4 with hM
  have hM4 : (4:ℝ) ≤ M := le_max_right _ _
  have hCM : C + 1 ≤ M := le_max_left _ _
  have hM0 : (0:ℝ) < M := by linarith
  have hnM : ‖(M:ℂ)‖ = M := by
    rw [Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_pos hM0]
  have hMnot : (M : ℂ) ∉ h '' Metric.ball 0 (ρ/2) := by
    rintro ⟨w, hw, hwM⟩
    have := hC w (Metric.ball_subset_closedBall hw)
    rw [hwM, hnM] at this
    linarith
  have hsep : 1 < ‖st α - st (M:ℂ)‖ := by
    have h2 : (1:ℝ)^2 < ‖st α - st (M:ℂ)‖^2 := by
      rw [st_dist_sq, one_pow, one_lt_div (by positivity)]
      rcases hα with rfl | rfl
      · rw [zero_sub, norm_neg, norm_zero, hnM]; nlinarith
      · have : ‖(1:ℂ) - (M:ℂ)‖ = M - 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_eq_abs,
            Complex.abs_ofReal, abs_of_nonpos (by linarith)]
          ring
        rw [this, norm_one, hnM]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  set δ := ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ρ/2 := by
    have : Real.exp (-(16 * Real.pi ^ 3 / t ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
    calc δ < ρ/2 * 1 := mul_lt_mul_of_pos_left this hρ'
      _ = ρ/2 := mul_one _
  have heta : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ρ/2 / δ)) = t := eta_eq hρ' ht
  intro w hw
  have hmono : Metric.ball (0:ℂ) (ρ/2) ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (by linarith)
  have := chordal_diam_disc_le hδ0 hδε (hh.mono hmono) (hinj.mono hmono) (α₁ := α)
    (α₂ := (M:ℂ)) (fun hc => hα' (image_subset _ hmono hc)) hMnot
    (by rw [heta]; exact ht') (by rw [heta]; linarith)
    w hw 0 (Metric.mem_ball_self hδ0)
  rwa [heta] at this

lemma delta_le {ρ t : ℝ} (hρ : 0 < ρ) :
    ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2)) ≤ ρ := by
  have h1 : Real.exp (-(16 * Real.pi ^ 3 / t ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ρ/2 by positivity)
  linarith

lemma osc_sphere {F : ℂ → S2} {h : ℂ → ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t < 1/4)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 ρ)) (hinj : InjOn F (Metric.ball 0 ρ))
    (G : S2 → S2) (hG : Function.Injective G)
    (heq : ∀ w ∈ Metric.ball (0:ℂ) ρ, G (F w) = OnePoint.some (h w))
    {α : ℂ} (hα : α = 0 ∨ α = 1) (hα' : ∀ w ∈ Metric.ball (0:ℂ) ρ, G (F w) ≠ OnePoint.some α) :
    ∀ w ∈ Metric.ball (0:ℂ) (ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))),
      ‖sst (G (F w)) - sst (G (F 0))‖ ≤ 2 * t := by
  have hh_inj : InjOn h (Metric.ball 0 ρ) := by
    intro x hx y hy hxy
    apply hinj hx hy
    apply hG
    rw [heq x hx, heq y hy, hxy]
  have hα'' : α ∉ h '' Metric.ball 0 ρ := by
    rintro ⟨w, hw, hwα⟩
    exact hα' w hw (by rw [heq w hw, hwα])
  intro w hw
  have hwρ : w ∈ Metric.ball (0:ℂ) ρ := Metric.ball_subset_ball (delta_le hρ) hw
  rw [heq w hwρ, heq 0 (Metric.mem_ball_self hρ), sst_coe, sst_coe]
  exact osc_core hρ ht ht' hh hh_inj hα hα'' w hw

/-- The three marked values. -/
def IsMarkValue (a : S2) : Prop :=
  a = OnePoint.some 0 ∨ a = OnePoint.some 1 ∨ a = OnePoint.infty

lemma osc_disk {F : ℂ → S2} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t < 1/4)
    (hF : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (Metric.ball 0 ρ))
    (hinj : InjOn F (Metric.ball 0 ρ)) {a b : S2} (hab : a ≠ b)
    (ha : IsMarkValue a) (hb : IsMarkValue b)
    (ha' : ∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ a) (hb' : ∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ b) :
    ∀ w ∈ Metric.ball (0:ℂ) (ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))),
      ‖sst (F w) - sst (F 0)‖ ≤ 2 * t := by
  have hat : ∀ w ∈ Metric.ball (0:ℂ) ρ, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F w := fun w hw =>
    hF.contMDiffAt (Metric.isOpen_ball.mem_nhds hw)
  have caseA : ∀ α : ℂ, α = 0 ∨ α = 1 →
      (∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ OnePoint.some α) →
      (∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ OnePoint.infty) →
      ∀ w ∈ Metric.ball (0:ℂ) (ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))),
        ‖sst (F w) - sst (F 0)‖ ≤ 2 * t := by
    intro α hα hα' hinf
    exact osc_sphere (h := fun w => RiemannSphere.toC (F w)) hρ ht ht'
      (fun w hw => (diff_toC (hat w hw) (hinf w hw)).differentiableWithinAt) hinj
      id Function.injective_id (fun w hw => (coe_toC (hinf w hw)).symm) hα hα'
  have caseB : (∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ OnePoint.some 0) →
      (∀ w ∈ Metric.ball (0:ℂ) ρ, F w ≠ OnePoint.some 1) →
      ∀ w ∈ Metric.ball (0:ℂ) (ρ / 2 * Real.exp (-(16 * Real.pi ^ 3 / t ^ 2))),
        ‖sst (F w) - sst (F 0)‖ ≤ 2 * t := by
    intro h0 h1 w hw
    have := osc_sphere (h := fun w => RiemannSphere.toC (RiemannSphere.inv (F w))) hρ ht ht'
      (fun w hw => (diff_toC_inv (hat w hw) (h0 w hw)).differentiableWithinAt) hinj
      RiemannSphere.inv (Function.LeftInverse.injective RiemannSphere.inv_inv)
      (fun w hw => (coe_toC (inv_ne_infty (h0 w hw))).symm) (α := 1) (Or.inr rfl)
      (fun w hw hc => h1 w hw (by
        rw [← RiemannSphere.inv_inv (F w), hc, RiemannSphere.inv_coe, if_neg one_ne_zero,
          inv_one])) w hw
    rwa [dist_sst_inv] at this
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact caseB ha' hb'
  · exact caseA 0 (Or.inl rfl) ha' hb'
  · exact caseB hb' ha'
  · exact absurd rfl hab
  · exact caseA 1 (Or.inr rfl) ha' hb'
  · exact caseA 0 (Or.inl rfl) hb' ha'
  · exact caseA 1 (Or.inr rfl) hb' ha'
  · exact absurd rfl hab


/-! ## Auxiliary facts on the sphere and on limits of holomorphic functions -/

-- Several instance searches time out under this import closure; provide them explicitly.
theorem sc_complex : SecondCountableTopology ℂ := secondCountable_of_proper

local instance (priority := high) instSCC : SecondCountableTopology ℂ := sc_complex

local instance (priority := high) instSCTE : SecondCountableTopologyEither ℝ ℂ :=
  secondCountableTopologyEither_of_right ℝ ℂ

theorem fc_R3 : FirstCountableTopology R3 :=
  ⟨fun _ => Filter.HasBasis.isCountablyGenerated Metric.nhds_basis_ball_inv_nat_succ⟩

local instance (priority := high) instFCR3 : FirstCountableTopology R3 := fc_R3

theorem fc_pi (D : Type*) [Countable D] : FirstCountableTopology (D → R3) := by
  refine ⟨fun f => ?_⟩
  rw [nhds_pi]
  infer_instance

lemma norm_sst (x : S2) : ‖sst x‖ = 1 := by
  induction x using OnePoint.rec with
  | infty => simp [sst, north, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  | coe z => exact st_norm z

lemma norm_toC_le {x : S2} {ε : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ ‖sst x - north‖) :
    x ≠ OnePoint.infty ∧ ‖RiemannSphere.toC x‖ ≤ 1 / ε := by
  induction x using OnePoint.rec with
  | infty =>
    rw [sst_infty, sub_self, norm_zero] at h
    linarith
  | coe z =>
    refine ⟨OnePoint.coe_ne_infty z, ?_⟩
    have h1 : (2 * ε) ^ 2 ≤ ‖st z - north‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [st_north_sq, le_div_iff₀ (by positivity)] at h1
    change ‖z‖ ≤ 1 / ε
    rw [le_div_iff₀ hε]
    nlinarith [sq_nonneg (‖z‖ * ε - 1), sq_nonneg ε]

lemma chart_data (L : S2) : ∃ J : S2 → S2,
    (∀ x, J (J x) = x) ∧ (∀ x y, ‖sst (J x) - sst (J y)‖ = ‖sst x - sst y‖) ∧
    J L ≠ OnePoint.infty ∧ (∀ x, chartAt ℂ L x = RiemannSphere.toC (J x)) ∧
    (∀ x, x ∈ (chartAt ℂ L).source ↔ J x ≠ OnePoint.infty) := by
  by_cases hL : L = OnePoint.infty
  · subst hL
    refine ⟨RiemannSphere.inv, RiemannSphere.inv_inv, dist_sst_inv,
      by rw [RiemannSphere.inv_infty]; exact OnePoint.coe_ne_infty 0,
      fun x => by rw [chartAt_infty]; rfl, fun x => ?_⟩
    rw [chartAt_infty, RiemannSphere.mem_chartInf_source]
    exact ⟨inv_ne_infty, fun h hx => h (by rw [hx]; simp [RiemannSphere.inv_coe])⟩
  · have hc : chartAt ℂ L = RiemannSphere.chart0 := by
      classical
      exact if_neg hL
    exact ⟨id, fun _ => rfl, fun _ _ => rfl, hL, fun x => by rw [hc]; rfl,
      fun x => by rw [hc]; exact RiemannSphere.mem_chart0_source x⟩

lemma holo_of_tendsto {h : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {R : NNReal} (hR : 0 < R) {M : ℝ}
    (hk : ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (Metric.closedBall 0 R) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) R, ‖h k z‖ ≤ M)
    (hl : ∀ z ∈ Metric.closedBall (0:ℂ) R, Tendsto (fun k => h k z) atTop (𝓝 (H z))) :
    DifferentiableOn ℂ H (Metric.ball 0 R) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk
  have hmem : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.closedBall (0:ℂ) R :=
    fun θ => circleMap_mem_closedBall 0 R.coe_nonneg θ
  have hk' : ∀ k, DifferentiableOn ℂ (h (k + N)) (Metric.closedBall 0 R) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) R, ‖h (k + N) z‖ ≤ M := fun k => hN _ (Nat.le_add_left _ _)
  have hl' : ∀ z ∈ Metric.closedBall (0:ℂ) R,
      Tendsto (fun k => h (k + N) z) atTop (𝓝 (H z)) :=
    fun z hz => (hl z hz).comp (tendsto_add_atTop_nat N)
  have hcont : ∀ k, Continuous (fun θ => h (k + N) (circleMap 0 R θ)) := fun k =>
    (hk' k).1.continuousOn.comp_continuous (continuous_circleMap 0 R) hmem
  have hHb : ∀ z ∈ Metric.closedBall (0:ℂ) R, ‖H z‖ ≤ M := fun z hz =>
    le_of_tendsto (hl' z hz).norm (Eventually.of_forall fun k => (hk' k).2 z hz)
  have hint : CircleIntegrable H 0 R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const ?_
      (Eventually.of_forall fun θ => hHb _ (hmem θ))
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hcont k).aestronglyMeasurable)
      (Eventually.of_forall fun θ => hl' _ (hmem θ))
  have hd : Continuous (deriv (circleMap (0:ℂ) R)) := by
    have : deriv (circleMap (0:ℂ) R) = fun θ => circleMap 0 R θ * Complex.I :=
      funext fun θ => deriv_circleMap _ _ _
    rw [this]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hid : ∀ w ∈ Metric.ball (0:ℂ) R,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (fun z => (z - w)⁻¹ • H z) 0 R = H w := by
    intro w hw
    have hne : ∀ θ, circleMap 0 R θ - w ≠ 0 := fun θ =>
      sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ)
    have h3 : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have e : ∀ k, (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        circleIntegral (fun z => (z - w)⁻¹ • h (k + N) z) 0 R = h (k + N) w := fun k => by
      rw [(hk' k).1.circleIntegral_sub_inv_smul hw, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
    have ht : Tendsto (fun k => circleIntegral (fun z => (z - w)⁻¹ • h (k + N) z) 0 R) atTop
        (𝓝 (circleIntegral (fun z => (z - w)⁻¹ • H z) 0 R)) := by
      unfold circleIntegral
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => R * ((R - ‖w‖)⁻¹ * M)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun k => (hd.smul
          ((((continuous_circleMap 0 R).sub continuous_const).inv₀ hne).smul
            (hcont k))).aestronglyMeasurable
      · refine Eventually.of_forall fun k => Eventually.of_forall fun θ _ => ?_
        have h1 : ‖circleMap 0 (R:ℝ) θ‖ = R := by
          rw [← dist_zero_right]
          exact circleMap_mem_sphere 0 R.coe_nonneg θ
        have h2 : (R:ℝ) - ‖w‖ ≤ ‖circleMap 0 R θ - w‖ := by
          have := norm_sub_norm_le (circleMap 0 R θ) w
          linarith
        rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, h1, Complex.norm_I, mul_one,
          norm_inv]
        refine mul_le_mul_of_nonneg_left ?_ R.coe_nonneg
        exact mul_le_mul (inv_anti₀ (by linarith) h2) ((hk' k).2 _ (hmem θ)) (norm_nonneg _)
          (inv_nonneg.mpr (by linarith))
      · refine Eventually.of_forall fun θ _ => ?_
        exact ((hl' _ (hmem θ)).const_smul _).const_smul _
    have := ht.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
    simp_rw [e] at this
    exact tendsto_nhds_unique this (hl' w (Metric.ball_subset_closedBall hw))
  have hF := (hasFPowerSeriesOn_cauchy_integral hint hR).differentiableOn
  rw [Metric.emetric_ball_nnreal] at hF
  exact hF.congr fun w hw => (hid w hw).symm

/-! ## Fibre geometry -/

section Fibre

variable (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n) (P : DM.CurvePatch 0 n)
  (t : MarkTriple n)

abbrev Sm : Set P.T := P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)

def gmap (b : P.B) (x : (P.obj b).val.curve.N) : S2 :=
  canonicalThreeMarkMap hEU hn (P.obj b) t ((P.obj b).val.curve.ν x)

def cr (z : P.T) : S2 := canonicalCrossRatioPt hEU n hn t (P.total z)

lemma cr_eq (z : P.T) (b' : P.B) (h : P.F.proj z = b') :
    cr hEU hn P t z
      = canonicalThreeMarkMap hEU hn (P.obj b') t ((P.realise b').symm ⟨z, h⟩) := by
  subst h; rfl

lemma cr_realise (b : P.B) (c : (P.obj b).val.curve.C) :
    cr hEU hn P t (P.realise b c).val = canonicalThreeMarkMap hEU hn (P.obj b) t c := by
  rw [cr_eq hEU hn P t _ b (P.realise b c).property]
  exact congrArg _ ((P.realise b).symm_apply_apply c)

def mk3 (i : Fin 3) : Fin n := ![t.1.1, t.1.2.1, t.1.2.2] i

def val3 (i : Fin 3) : S2 := ![OnePoint.some 0, OnePoint.some 1, OnePoint.infty] i

lemma val3_isMark (i : Fin 3) : IsMarkValue (val3 i) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma val3_inj : Function.Injective val3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [val3] at h ⊢

lemma mk3_inj : Function.Injective (mk3 t) := by
  obtain ⟨h1, h2, h3⟩ := t.2
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h h1
    | exact absurd h.symm h1
    | exact absurd h h2
    | exact absurd h.symm h2
    | exact absurd h h3
    | exact absurd h.symm h3

lemma map_mark (b : P.B) (i : Fin 3) :
    canonicalThreeMarkMap hEU hn (P.obj b) t ((P.obj b).val.mark (mk3 t i)) = val3 i := by
  have s := canonicalThreeMarkMap_spec hEU hn (P.obj b) t
  fin_cases i
  · exact s.2.2.1
  · exact s.2.2.2.1
  · exact s.2.2.2.2.1

lemma cr_mark (b : P.B) (i : Fin 3) :
    cr hEU hn P t (P.F.mark (mk3 t i) b) = val3 i := by
  rw [← P.mark b (mk3 t i), cr_realise, map_mark]

lemma inj_of_smooth (b : P.B) {a a' : (P.obj b).val.curve.N}
    (h : (P.realise b ((P.obj b).val.curve.ν a)).val ∈ Sm P)
    (hv : (P.obj b).val.curve.ν a' = (P.obj b).val.curve.ν a) : a' = a := by
  have h1 := P.descent b a
  have h2 := P.descent b a'
  have h3 : (P.geom.norm b).ν (P.norm b a) = (P.geom.norm b).ν (P.norm b a') := by
    rw [← h1, ← h2, hv]
  have h4 := (P.geom.norm b).unique_lift (P.norm b a) (P.norm b a') (by rw [← h1]; exact h) h3
  exact ((P.norm b).injective h4).symm

lemma smooth_of_not_branch (b : P.B) {a : (P.obj b).val.curve.N}
    (ha : a ∉ (P.obj b).val.curve.branchPoints) :
    (P.realise b ((P.obj b).val.curve.ν a)).val ∈ Sm P := by
  by_contra hns
  obtain ⟨z, w, hzw, hiff⟩ :=
    (P.geom.norm b).two_lifts (P.realise b ((P.obj b).val.curve.ν a)) hns
  have key : ∀ q, (P.geom.norm b).ν q = P.realise b ((P.obj b).val.curve.ν a) →
      (P.norm b).symm q = a := by
    intro q hq
    by_contra hne
    apply ha
    refine ⟨(P.norm b).symm q, Ne.symm hne, ?_⟩
    apply (P.realise b).injective
    rw [P.descent b ((P.norm b).symm q), Diffeomorph.apply_symm_apply, hq]
  have hz := key z ((hiff z).mpr (Or.inl rfl))
  have hw := key w ((hiff w).mpr (Or.inr rfl))
  exact hzw ((P.norm b).symm.injective (hz.trans hw.symm))

lemma exists_median_value (b : P.B) (K : ConnectedComponents (P.obj b).val.curve.N)
    (hconst : ∀ K' : ConnectedComponents (P.obj b).val.curve.N, K' ≠ K →
      ∀ x y : (P.obj b).val.curve.N, ConnectedComponents.mk x = K' →
        ConnectedComponents.mk y = K' → gmap hEU hn P t b x = gmap hEU hn P t b y)
    (x : (P.obj b).val.curve.N) :
    ∃ y, ConnectedComponents.mk y = K ∧ gmap hEU hn P t b y = gmap hEU hn P t b x ∧
      (y = x ∨ y ∈ (P.obj b).val.curve.branchPoints) := by
  by_cases hx : ConnectedComponents.mk x = K
  · exact ⟨x, hx, rfl, Or.inl rfl⟩
  haveI : LocallyConnectedSpace (P.obj b).val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI := P.geom.total_hausdorff
  haveI : T2Space (P.obj b).val.curve.C := (P.realise b).symm.t2Space
  set S : Set (P.obj b).val.curve.N :=
    {x' | ConnectedComponents.mk x' ≠ K ∧ gmap hEU hn P t b x' = gmap hEU hn P t b x} with hS
  have hcomp : ∀ u v : (P.obj b).val.curve.N, v ∈ connectedComponent u →
      (ConnectedComponents.mk v : ConnectedComponents (P.obj b).val.curve.N)
        = ConnectedComponents.mk u :=
    fun u v h => ConnectedComponents.coe_eq_coe'.mpr h
  have hconst' : ∀ u v : (P.obj b).val.curve.N, v ∈ connectedComponent u →
      ConnectedComponents.mk u ≠ K → gmap hEU hn P t b v = gmap hEU hn P t b u :=
    fun u v h hu => hconst _ hu v u (hcomp u v h) rfl
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) ?_
    intro v hv
    exact ⟨by rw [hcomp u v hv]; exact hu.1, (hconst' u v hv hu.1).trans hu.2⟩
  have hSc : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) ?_
    intro v hv hvS
    apply hu
    have h1 : ConnectedComponents.mk u ≠ K := by rw [← hcomp u v hv]; exact hvS.1
    exact ⟨h1, (hconst' u v hv h1).symm.trans hvS.2⟩
  have hνc := (P.obj b).val.curve.isQuotientMap.continuous
  have h1 : IsClosed ((P.obj b).val.curve.ν '' S) :=
    ((isOpen_compl_iff.mp hSc).isCompact.image hνc).isClosed
  have h2 : IsClosed ((P.obj b).val.curve.ν '' Sᶜ) :=
    (hSo.isClosed_compl.isCompact.image hνc).isClosed
  have hcov : (univ : Set (P.obj b).val.curve.C) ⊆
      (P.obj b).val.curve.ν '' S ∪ (P.obj b).val.curve.ν '' Sᶜ := by
    intro c _
    obtain ⟨u, rfl⟩ := (P.obj b).val.curve.isQuotientMap.surjective c
    by_cases hu : u ∈ S
    · exact Or.inl (mem_image_of_mem _ hu)
    · exact Or.inr (mem_image_of_mem _ hu)
  have hne1 : (univ ∩ (P.obj b).val.curve.ν '' S).Nonempty :=
    ⟨(P.obj b).val.curve.ν x, trivial, mem_image_of_mem _ ⟨hx, rfl⟩⟩
  obtain ⟨k, hk⟩ := ConnectedComponents.surjective_coe K
  have hne2 : (univ ∩ (P.obj b).val.curve.ν '' Sᶜ).Nonempty :=
    ⟨(P.obj b).val.curve.ν k, trivial, mem_image_of_mem _ (fun h => h.1 hk)⟩
  haveI : ConnectedSpace (P.obj b).val.curve.C := (P.obj b).val.curve.connected
  obtain ⟨c, _, ⟨a, ha, hac⟩, ⟨a', ha', ha'c⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _ h1 h2 hcov hne1 hne2
  have haa : a ≠ a' := fun h => ha' (h ▸ ha)
  have hν : (P.obj b).val.curve.ν a = (P.obj b).val.curve.ν a' := hac.trans ha'c.symm
  have hg : gmap hEU hn P t b a' = gmap hEU hn P t b x := by
    rw [← ha.2]
    exact (congrArg _ hν).symm
  refine ⟨a', ?_, hg, Or.inr ⟨a, haa.symm, hν.symm⟩⟩
  by_contra hne
  exact ha' ⟨hne, hg⟩

/-! ## Discs in isothermal charts -/

variable {P} in
def Gm {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) (b : P.B) (w : ℂ) : S2 :=
  gmap hEU hn P t b (C.lift b w)

lemma Gm_hol {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) {b : P.B}
    (hb : b ∈ C.U) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (Gm hEU hn t C b) (Metric.ball 0 C.r) :=
  (canonicalThreeMarkMap_spec hEU hn (P.obj b) t).2.1.comp_contMDiffOn (C.lift_hol b hb)

lemma cr_Phi {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) {b : P.B}
    (hb : b ∈ C.U) {w : ℂ} (hw : w ∈ Metric.ball (0:ℂ) C.r) :
    cr hEU hn P t (C.Φ b w) = Gm hEU hn t C b w := by
  rw [← C.lift_eq b hb w hw, cr_realise]
  rfl

lemma disc_dichotomy {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) {b : P.B}
    (hb : b ∈ C.U) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ C.r) :
    (∀ w ∈ Metric.ball (0:ℂ) ρ, Gm hEU hn t C b w = Gm hEU hn t C b 0) ∨
    (InjOn (Gm hEU hn t C b) (Metric.ball 0 ρ) ∧ ∀ i : Fin 3,
      (∀ w ∈ Metric.ball (0:ℂ) ρ, C.Φ b w ≠ P.F.mark (mk3 t i) b) →
      ∀ w ∈ Metric.ball (0:ℂ) ρ, Gm hEU hn t C b w ≠ val3 i) := by
  obtain ⟨-, -, -, -, -, K, ⟨hinj, hconst⟩, -⟩ := canonicalThreeMarkMap_spec hEU hn (P.obj b) t
  have hsub : Metric.ball (0:ℂ) ρ ⊆ Metric.ball 0 C.r := Metric.ball_subset_ball hρr
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) ρ := Metric.mem_ball_self hρ
  have hcont : ContinuousOn (C.lift b) (Metric.ball 0 ρ) := (C.lift_hol b hb).continuousOn.mono hsub
  have hcompo : ∀ w ∈ Metric.ball (0:ℂ) ρ,
      (ConnectedComponents.mk (C.lift b w) : ConnectedComponents (P.obj b).val.curve.N)
        = ConnectedComponents.mk (C.lift b 0) := by
    intro w hw
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact ((convex_ball (0:ℂ) ρ).isPreconnected.image _ hcont).subset_connectedComponent
      (mem_image_of_mem _ h0) (mem_image_of_mem _ hw)
  by_cases hK : (ConnectedComponents.mk (C.lift b 0) :
      ConnectedComponents (P.obj b).val.curve.N) = K
  · right
    have hK' : ∀ w ∈ Metric.ball (0:ℂ) ρ,
        C.lift b w ∈ {x | (ConnectedComponents.mk x :
          ConnectedComponents (P.obj b).val.curve.N) = K} :=
      fun w hw => (hcompo w hw).trans hK
    refine ⟨fun x hx y hy hxy =>
      (C.lift_inj b hb) (hsub hx) (hsub hy) (hinj (hK' x hx) (hK' y hy) hxy), ?_⟩
    intro i hav w hw hG
    obtain ⟨u, hu⟩ := (P.obj b).val.curve.isQuotientMap.surjective
      ((P.obj b).val.mark (mk3 t i))
    have hgu : gmap hEU hn P t b u = val3 i := by
      unfold gmap
      rw [hu]
      exact map_mark hEU hn P t b i
    obtain ⟨y, hyK, hgy, hy⟩ := exists_median_value hEU hn P t b K hconst u
    have hyw : C.lift b w = y :=
      hinj (hK' w hw) hyK (hG.trans (hgu.symm.trans hgy.symm))
    have hsm : (P.realise b ((P.obj b).val.curve.ν (C.lift b w))).val ∈ Sm P := by
      rw [C.lift_eq b hb w (hsub hw)]
      exact C.smooth_mem b hb w (hsub hw)
    rcases hy with h | hy
    · apply hav w hw
      rw [← C.lift_eq b hb w (hsub hw), hyw, h, hu, P.mark]
    · rw [← hyw] at hy
      obtain ⟨a', haa, hν⟩ := hy
      exact haa (inj_of_smooth P b hsm hν.symm).symm
  · left
    intro w hw
    exact hconst _ hK _ _ (hcompo w hw) rfl

lemma equi {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ C.r ∧ ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ C.U ∧
      ∀ ε > 0, ∃ δ > 0, δ ≤ ρ ∧ ∀ b ∈ V, ∀ w ∈ Metric.ball (0:ℂ) δ,
        ‖sst (Gm hEU hn t C b w) - sst (Gm hEU hn t C b 0)‖ ≤ ε := by
  have h2 : ∃ i j : Fin 3, i ≠ j ∧ P.F.mark (mk3 t i) b₀ ≠ p₀ ∧ P.F.mark (mk3 t j) b₀ ≠ p₀ := by
    have key : ∀ i j : Fin 3, i ≠ j → P.F.mark (mk3 t i) b₀ = p₀ →
        P.F.mark (mk3 t j) b₀ ≠ p₀ :=
      fun i j hij hi hj => hij (mk3_inj t (P.F.distinct b₀ (hi.trans hj.symm)))
    by_cases h0 : P.F.mark (mk3 t 0) b₀ = p₀
    · exact ⟨1, 2, by decide, key 0 1 (by decide) h0, key 0 2 (by decide) h0⟩
    by_cases h1 : P.F.mark (mk3 t 1) b₀ = p₀
    · exact ⟨0, 2, by decide, h0, key 1 2 (by decide) h1⟩
    · exact ⟨0, 1, by decide, h0, h1⟩
  have hΦ : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, 0) :=
    C.continuousOn_Φ.continuousAt
      ((C.isOpen_U.prod Metric.isOpen_ball).mem_nhds ⟨C.mem_U, Metric.mem_ball_self C.hr⟩)
  have hav : ∀ i : Fin 3, P.F.mark (mk3 t i) b₀ ≠ p₀ →
      ∀ᶠ q : P.B × ℂ in 𝓝 (b₀, 0), C.Φ q.1 q.2 ≠ P.F.mark (mk3 t i) q.1 := by
    intro i hi
    haveI := P.geom.total_hausdorff
    have h1 : ContinuousAt (fun q : P.B × ℂ => P.F.mark (mk3 t i) q.1) (b₀, 0) :=
      ((P.F.mark_continuous _).comp continuous_fst).continuousAt
    have hpair := hΦ.prod h1
    have hopen : IsOpen {p : P.T × P.T | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    refine hpair (hopen.mem_nhds ?_)
    change C.Φ b₀ 0 ≠ P.F.mark (mk3 t i) b₀
    rw [C.center]
    exact Ne.symm hi
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  have hev := (hav i hi).and (hav j hj)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hboth⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨V, hVsub, hVo, hbV⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hpa (C.isOpen_U.mem_nhds C.mem_U))
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.mp hpb
  have hρ : 0 < min ρ' C.r := lt_min hρ' C.hr
  refine ⟨min ρ' C.r, hρ, min_le_right _ _, V, hVo, hbV, fun b hb => (hVsub hb).2, ?_⟩
  intro ε hε
  set ρ := min ρ' C.r with hρdef
  set s := min (ε/2) (1/8) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
  have hs4 : s < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2s : 2 * s ≤ ε := by
    have := min_le_left (ε/2) (1/8 : ℝ)
    linarith
  refine ⟨ρ/2 * Real.exp (-(16 * Real.pi^3 / s^2)), by positivity, delta_le hρ, ?_⟩
  intro b hb w hw
  have hbU : b ∈ C.U := (hVsub hb).2
  refine le_trans ?_ h2s
  rcases disc_dichotomy hEU hn P t C hbU hρ (min_le_right _ _) with hc | ⟨hinj, hom⟩
  · rw [hc w (Metric.ball_subset_ball (delta_le hρ) hw), sub_self, norm_zero]
    positivity
  · refine osc_disk hρ hs0 hs4 (F := Gm hEU hn t C b)
      ((Gm_hol hEU hn P t C hbU).mono (Metric.ball_subset_ball (min_le_right _ _))) hinj
      (a := val3 i) (b := val3 j) (fun h => hij (val3_inj h)) (val3_isMark i) (val3_isMark j)
      (hom i fun w' hw' => ?_) (hom j fun w' hw' => ?_) w hw
    · exact (hboth (hVsub hb).1 (hball w' (Metric.ball_subset_ball (min_le_left _ _) hw'))).1
    · exact (hboth (hVsub hb).1 (hball w' (Metric.ball_subset_ball (min_le_left _ _) hw'))).2

lemma tendsto_chart {b₀ : P.B} {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) {w : ℂ}
    (hw : w ∈ Metric.ball (0:ℂ) C.r) {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun k => C.Φ (b k) w) atTop (𝓝 (C.Φ b₀ w)) := by
  have hΦ : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, w) :=
    C.continuousOn_Φ.continuousAt
      ((C.isOpen_U.prod Metric.isOpen_ball).mem_nhds ⟨C.mem_U, hw⟩)
  exact hΦ.tendsto.comp (hb.prod_mk_nhds tendsto_const_nhds)

/-! ## Convergence at a smooth point -/

lemma limit_at {b₀ : P.B} {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b₀))
    (hdense : ∀ O : Set P.T, IsOpen O → ∀ z ∈ O, P.F.proj z = b₀ → z ∈ Sm P →
      ∃ s : ℕ → P.T, (∀ᶠ k in atTop, s k ∈ O) ∧ (∀ᶠ k in atTop, P.F.proj (s k) = b k) ∧
        ∃ L, Tendsto (fun k => sst (cr hEU hn P t (s k))) atTop (𝓝 L))
    {z₀ : P.T} (hz₀ : P.F.proj z₀ = b₀) (hsm : z₀ ∈ Sm P) (C : IsothermalFibreChart P b₀ z₀) :
    ∃ a : S2, ∀ z : ℕ → P.T, (∀ᶠ k in atTop, P.F.proj (z k) = b k) →
      Tendsto z atTop (𝓝 z₀) → Tendsto (fun k => cr hEU hn P t (z k)) atTop (𝓝 a) := by
  obtain ⟨ρ, hρ, hρr, V, hVo, hbV, hVU, heq⟩ := equi hEU hn P t C
  have hV : ∀ᶠ k in atTop, b k ∈ V := hb (hVo.mem_nhds hbV)
  set u : ℕ → R3 := fun k => sst (cr hEU hn P t (C.Φ (b k) 0)) with hu
  have near : ∀ ε > 0, ∃ O : Set P.T, IsOpen O ∧ z₀ ∈ O ∧ ∀ z : ℕ → P.T,
      (∀ᶠ k in atTop, z k ∈ O) → (∀ᶠ k in atTop, P.F.proj (z k) = b k) →
      ∀ᶠ k in atTop, ‖sst (cr hEU hn P t (z k)) - u k‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ0, hδρ, hδ⟩ := heq ε hε
    refine ⟨C.W ∩ C.coord ⁻¹' Metric.ball 0 δ,
      C.continuousOn_coord.isOpen_inter_preimage C.isOpen_W Metric.isOpen_ball,
      ⟨C.mem_W, ?_⟩, ?_⟩
    · rw [mem_preimage, C.coord_center]
      exact Metric.mem_ball_self hδ0
    · intro z hz hp
      filter_upwards [hz, hp, hV] with k h1 h3 h4
      have hm := C.mapsTo_W _ h1.1
      have hzk : C.Φ (b k) (C.coord (z k)) = z k := by
        rw [← h3]
        exact hm.2.2
      have e1 : cr hEU hn P t (z k) = Gm hEU hn t C (b k) (C.coord (z k)) := by
        rw [← cr_Phi hEU hn P t C (hVU h4)
          (Metric.ball_subset_ball (hδρ.trans hρr) h1.2), hzk]
      have e2 : u k = sst (Gm hEU hn t C (b k) 0) :=
        congrArg sst (cr_Phi hEU hn P t C (hVU h4) (Metric.mem_ball_self C.hr))
      rw [e1, e2]
      exact hδ _ h4 _ h1.2
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨O, hO, hz₀O, hnear⟩ := near (ε/4) (by positivity)
    obtain ⟨s, hsO, hsp, L, hL⟩ := hdense O hO z₀ hz₀O hz₀ hsm
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hL.cauchySeq (ε/4) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hnear s hsO hsp)
    refine ⟨max N M, fun k hk => ?_⟩
    set w : ℕ → R3 := fun k => sst (cr hEU hn P t (s k)) with hw
    have a1 : dist (u k) (w k) ≤ ε/4 := by
      rw [dist_comm, dist_eq_norm]
      exact hM k (le_trans (le_max_right _ _) hk)
    have a2 : dist (w (max N M)) (u (max N M)) ≤ ε/4 := by
      rw [dist_eq_norm]
      exact hM _ (le_max_right _ _)
    have a3 : dist (w k) (w N) < ε/4 := hN k (le_trans (le_max_left _ _) hk)
    have a4 : dist (w (max N M)) (w N) < ε/4 := hN _ (le_max_left _ _)
    have t1 := dist_triangle4 (u k) (w k) (w N) (u (max N M))
    have t2 := dist_triangle (w N) (w (max N M)) (u (max N M))
    rw [dist_comm (w N) (w (max N M))] at t2
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hLr : L ∈ range sst :=
    (isCompact_range continuous_sst).isClosed.mem_of_tendsto hL
      (Eventually.of_forall fun k => mem_range_self _)
  obtain ⟨a, rfl⟩ := hLr
  refine ⟨a, fun z hzp hz => ?_⟩
  apply tendsto_of_sst
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨O, hO, hz₀O, hnear⟩ := near (ε/3) (by positivity)
  filter_upwards [hnear z (hz (hO.mem_nhds hz₀O)) hzp,
    Metric.tendsto_nhds.mp hL (ε/3) (by positivity)] with k c1 c2
  have := dist_triangle (sst (cr hEU hn P t (z k))) (u k) (sst a)
  rw [dist_eq_norm (sst (cr hEU hn P t (z k))) (u k)] at this
  linarith

/-! ## Holomorphy of the limit on the complement of the branch points -/

def pt (b₀ : P.B) (x : (P.obj b₀).val.curve.N) : P.T :=
  (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val

lemma pt_cont (b₀ : P.B) : Continuous (pt P b₀) :=
  continuous_subtype_val.comp ((P.realise b₀).continuous.comp
    (P.obj b₀).val.curve.isQuotientMap.continuous)

lemma holo_at {b₀ : P.B} {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b₀))
    (f : P.F.fibre b₀ → S2)
    (hf : ∀ z : P.F.fibre b₀, z.val ∈ Sm P → ∀ zs : ℕ → P.T,
      (∀ᶠ k in atTop, P.F.proj (zs k) = b k) → Tendsto zs atTop (𝓝 z.val) →
      Tendsto (fun k => cr hEU hn P t (zs k)) atTop (𝓝 (f z)))
    (x₀ : (P.obj b₀).val.curve.N)
    (C : IsothermalFibreChart P b₀ (P.realise b₀ ((P.obj b₀).val.curve.ν x₀)).val) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun x => f (P.realise b₀ ((P.obj b₀).val.curve.ν x))) x₀ := by
  classical
  have hΩ : IsOpen (pt P b₀ ⁻¹' C.W) := C.isOpen_W.preimage (pt_cont P b₀)
  have hmem : x₀ ∈ pt P b₀ ⁻¹' C.W := C.mem_W
  have back : ∀ x ∈ pt P b₀ ⁻¹' C.W, C.coord (pt P b₀ x) ∈ Metric.ball (0:ℂ) C.r ∧
      C.Φ b₀ (C.coord (pt P b₀ x)) = pt P b₀ x ∧ C.lift b₀ (C.coord (pt P b₀ x)) = x := by
    intro x hx
    have hm := C.mapsTo_W _ hx
    have hp : P.F.proj (pt P b₀ x) = b₀ := (P.realise b₀ _).property
    have hΦ : C.Φ b₀ (C.coord (pt P b₀ x)) = pt P b₀ x := by
      have := hm.2.2
      rwa [hp] at this
    refine ⟨hm.2.1, hΦ, ?_⟩
    have hl := C.lift_eq b₀ C.mem_U _ hm.2.1
    have hsm : (P.realise b₀ ((P.obj b₀).val.curve.ν
        (C.lift b₀ (C.coord (pt P b₀ x))))).val ∈ Sm P := by
      rw [hl]
      exact C.smooth_mem b₀ C.mem_U _ hm.2.1
    have hv : (P.obj b₀).val.curve.ν x
        = (P.obj b₀).val.curve.ν (C.lift b₀ (C.coord (pt P b₀ x))) := by
      apply (P.realise b₀).injective
      apply Subtype.ext
      exact (hl.trans hΦ).symm
    exact (inj_of_smooth P b₀ hsm hv).symm
  have hc0 : C.coord (pt P b₀ x₀) = 0 := C.coord_center
  have hl0 : C.lift b₀ 0 = x₀ := by
    have := (back x₀ hmem).2.2
    rwa [hc0] at this
  have h0r : (0:ℂ) ∈ Metric.ball (0:ℂ) C.r := Metric.mem_ball_self C.hr
  obtain ⟨g, hg⟩ : ∃ g : ℂ → S2, g = fun w => if h : w ∈ Metric.ball (0:ℂ) C.r then
      f ⟨C.Φ b₀ w, C.proj_eq b₀ C.mem_U w h⟩ else OnePoint.some 0 := ⟨_, rfl⟩
  have gval : ∀ w (hw : w ∈ Metric.ball (0:ℂ) C.r),
      g w = f ⟨C.Φ b₀ w, C.proj_eq b₀ C.mem_U w hw⟩ := fun w hw => by
    rw [hg]
    exact dif_pos hw
  have hU : ∀ᶠ k in atTop, b k ∈ C.U := hb (C.isOpen_U.mem_nhds C.mem_U)
  have hgl : ∀ w ∈ Metric.ball (0:ℂ) C.r,
      Tendsto (fun k => Gm hEU hn t C (b k) w) atTop (𝓝 (g w)) := by
    intro w hw
    have h1 := hf ⟨C.Φ b₀ w, C.proj_eq b₀ C.mem_U w hw⟩ (C.smooth_mem b₀ C.mem_U w hw)
      (fun k => C.Φ (b k) w) (hU.mono fun k hk => C.proj_eq _ hk w hw) (tendsto_chart P C hw hb)
    rw [gval w hw]
    exact h1.congr' (hU.mono fun k hk => cr_Phi hEU hn P t C hk hw)
  obtain ⟨J, hJJ, hJd, hJL, hJc, hJs⟩ := chart_data (g 0)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = ‖sst (J (g 0)) - north‖ / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    refine div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hJL ?_)) (by norm_num)
    exact sst_injective (h.trans sst_infty.symm)
  obtain ⟨ρ, hρ, hρr, V, hVo, hbV, hVU, heq⟩ := equi hEU hn P t C
  obtain ⟨δ, hδ0, hδρ, hδ⟩ := heq ε hε
  have hδr : δ ≤ C.r := hδρ.trans hρr
  have hclose : ∀ᶠ k in atTop, b k ∈ V ∧ ‖sst (Gm hEU hn t C (b k) 0) - sst (g 0)‖ ≤ ε := by
    refine Filter.Eventually.and (hb (hVo.mem_nhds hbV)) ?_
    have := (continuous_sst.tendsto (g 0)).comp (hgl 0 h0r)
    filter_upwards [Metric.tendsto_nhds.mp this ε hε] with k hk
    rw [dist_eq_norm] at hk
    exact hk.le
  have far : ∀ᶠ k in atTop, ∀ w ∈ Metric.ball (0:ℂ) δ,
      2 * ε ≤ ‖sst (J (Gm hEU hn t C (b k) w)) - north‖ := by
    filter_upwards [hclose] with k hk w hw
    have h1 : ‖sst (Gm hEU hn t C (b k) w) - sst (g 0)‖ ≤ 2 * ε := by
      have := norm_sub_le_norm_sub_add_norm_sub (sst (Gm hEU hn t C (b k) w))
        (sst (Gm hEU hn t C (b k) 0)) (sst (g 0))
      have h2 := hδ (b k) hk.1 w hw
      linarith [hk.2]
    rw [← hJd] at h1
    have := norm_sub_le_norm_sub_add_norm_sub (sst (J (g 0)))
      (sst (J (Gm hEU hn t C (b k) w))) north
    rw [norm_sub_rev (sst (J (g 0))) (sst (J (Gm hEU hn t C (b k) w)))] at this
    linarith
  have farg : ∀ w ∈ Metric.ball (0:ℂ) δ, 2 * ε ≤ ‖sst (J (g w)) - north‖ := by
    intro w hw
    have hwr := Metric.ball_subset_ball hδr hw
    have e : ∀ x, ‖sst (J x) - north‖ = ‖sst x - sst (J OnePoint.infty)‖ := fun x => by
      rw [← hJd x (J OnePoint.infty), hJJ, sst_infty]
    have h1 : Tendsto (fun k => ‖sst (Gm hEU hn t C (b k) w) - sst (J OnePoint.infty)‖) atTop
        (𝓝 ‖sst (g w) - sst (J OnePoint.infty)‖) :=
      (((continuous_sst.tendsto _).comp (hgl w hwr)).sub_const _).norm
    rw [e]
    exact ge_of_tendsto h1 (far.mono fun k hk => by rw [← e]; exact hk w hw)
  have inS : ∀ x : S2, 2 * ε ≤ ‖sst (J x) - north‖ →
      x ∈ (chartAt ℂ (g 0)).source ∧ ‖chartAt ℂ (g 0) x‖ ≤ 1 / ε := by
    intro x hx
    have := norm_toC_le hε hx
    exact ⟨(hJs x).mpr this.1, by rw [hJc]; exact this.2⟩
  obtain ⟨R, hRdef⟩ : ∃ R : NNReal, (R:ℝ) = δ/2 := ⟨⟨δ/2, by positivity⟩, rfl⟩
  have hRpos : (0:ℝ) < R := by rw [hRdef]; positivity
  have hR0 : 0 < R := by exact_mod_cast hRpos
  have hsub : Metric.closedBall (0:ℂ) R ⊆ Metric.ball 0 δ := by
    rw [hRdef]
    exact Metric.closedBall_subset_ball (by linarith)
  have hH : DifferentiableOn ℂ (fun w => chartAt ℂ (g 0) (g w)) (Metric.ball 0 R) := by
    refine holo_of_tendsto (h := fun k w => chartAt ℂ (g 0) (Gm hEU hn t C (b k) w)) hR0
      (M := 1 / ε) ?_ ?_
    · filter_upwards [far, hclose] with k hk hk'
      refine ⟨fun w hw => ?_, fun w hw => (inS _ (hk w (hsub hw))).2⟩
      have hwr := Metric.ball_subset_ball hδr (hsub hw)
      have hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (Gm hEU hn t C (b k)) w :=
        (Gm_hol hEU hn P t C (hVU hk'.1)).contMDiffAt (Metric.isOpen_ball.mem_nhds hwr)
      exact (diff_chart (g 0) hF (inS _ (hk w (hsub hw))).1).differentiableWithinAt
    · intro w hw
      have hwr := Metric.ball_subset_ball hδr (hsub hw)
      exact ((chartAt ℂ (g 0)).continuousAt (inS _ (farg w (hsub hw))).1).tendsto.comp
        (hgl w hwr)
  -- the chart coordinate is holomorphic in the coordinate of the normalization
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PartialHomeomorph (P.obj b₀).val.curve.N ℂ, ψ = chartAt ℂ x₀ :=
    ⟨_, rfl⟩
  have hx₀ψ : x₀ ∈ ψ.source := by rw [hψ]; exact mem_chart_source ℂ x₀
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ, c = fun u => C.coord (pt P b₀ (ψ.symm u)) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ → ℂ, lam = fun w => ψ (C.lift b₀ w) := ⟨_, rfl⟩
  have hO₁ : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (pt P b₀ ⁻¹' C.W)) :=
    ψ.isOpen_inter_preimage_symm hΩ
  have hlc : ContinuousOn (C.lift b₀) (Metric.ball 0 C.r) := (C.lift_hol b₀ C.mem_U).continuousOn
  have hO₂ : IsOpen (Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source) :=
    hlc.isOpen_inter_preimage Metric.isOpen_ball ψ.open_source
  have h0O₂ : (0:ℂ) ∈ Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source :=
    ⟨h0r, by rw [mem_preimage, hl0]; exact hx₀ψ⟩
  have hlamd : DifferentiableOn ℂ lam (Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source) := by
    intro w hw
    have hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (C.lift b₀) w :=
      (C.lift_hol b₀ C.mem_U).contMDiffAt (Metric.isOpen_ball.mem_nhds hw.1)
    have hm : C.lift b₀ w ∈ (chartAt ℂ x₀).source := hψ ▸ hw.2
    rw [hlam, hψ]
    exact (diff_chart x₀ hF hm).differentiableWithinAt
  have hlam0 : lam 0 = ψ x₀ := by
    rw [hlam]
    exact congrArg ψ hl0
  have hcc : ∀ u ∈ ψ.target ∩ ψ.symm ⁻¹' (pt P b₀ ⁻¹' C.W), ContinuousAt c u := by
    intro u hu
    rw [hc]
    have h2 : ContinuousAt C.coord (pt P b₀ (ψ.symm u)) :=
      C.continuousOn_coord.continuousAt (C.isOpen_W.mem_nhds hu.2)
    have h1 : ContinuousAt (fun x => C.coord (pt P b₀ x)) (ψ.symm u) :=
      h2.comp (pt_cont P b₀).continuousAt
    exact h1.comp (ψ.continuousAt_symm hu.1)
  have hlc' : ∀ u ∈ ψ.target ∩ ψ.symm ⁻¹' (pt P b₀ ⁻¹' C.W), lam (c u) = u := by
    intro u hu
    rw [hlam, hc]
    show ψ (C.lift b₀ (C.coord (pt P b₀ (ψ.symm u)))) = u
    rw [(back _ hu.2).2.2, ψ.right_inv hu.1]
  have hu₀ : ψ x₀ ∈ ψ.target ∩ ψ.symm ⁻¹' (pt P b₀ ⁻¹' C.W) := by
    refine ⟨ψ.map_source hx₀ψ, ?_⟩
    rw [mem_preimage, ψ.left_inv hx₀ψ]
    exact hmem
  have hcu0 : c (ψ x₀) = 0 := by
    rw [hc]
    show C.coord (pt P b₀ (ψ.symm (ψ x₀))) = 0
    rw [ψ.left_inv hx₀ψ]
    exact hc0
  have hlama : AnalyticOnNhd ℂ lam (Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source) :=
    hlamd.analyticOnNhd hO₂
  have hne : ∀ᶠ w in 𝓝[≠] (0:ℂ), deriv lam w ≠ 0 := by
    rcases (hlama.deriv 0 h0O₂).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (h0.and (hO₂.eventually_mem h0O₂))
      have hsubO : Metric.ball (0:ℂ) τ ⊆ Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source :=
        fun w hw => (hball w hw).2
      have hτ2 : (0:ℝ) < τ/2 := by positivity
      have hw1 : ((τ/2 : ℝ) : ℂ) ∈ Metric.ball (0:ℂ) τ := by
        rw [mem_ball_zero_iff, Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_pos hτ2]
        linarith
      have hconst : lam ((τ/2 : ℝ) : ℂ) = lam 0 := by
        refine (convex_ball (0:ℂ) τ).is_const_of_fderivWithin_eq_zero (hlamd.mono hsubO)
          (fun w hw => ?_) hw1 (Metric.mem_ball_self hτ)
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, ← deriv_fderiv, (hball w hw).1]
        exact ContinuousLinearMap.ext fun v => by
          rw [ContinuousLinearMap.smulRight_apply, smul_zero, ContinuousLinearMap.zero_apply]
      have h3 : C.lift b₀ ((τ/2 : ℝ) : ℂ) = C.lift b₀ 0 := by
        rw [hlam] at hconst
        exact ψ.injOn (hsubO hw1).2 h0O₂.2 hconst
      have h4 := C.lift_inj b₀ C.mem_U (hsubO hw1).1 h0r h3
      rw [Complex.ofReal_eq_zero] at h4
      linarith
    · exact h0
  have hct : Tendsto c (𝓝 (ψ x₀)) (𝓝 0) := by
    have := (hcc _ hu₀).tendsto
    rwa [hcu0] at this
  have hev : ∀ᶠ u in 𝓝 (ψ x₀), u ∈ ψ.target ∩ ψ.symm ⁻¹' (pt P b₀ ⁻¹' C.W) ∧
      c u ∈ Metric.ball (0:ℂ) C.r ∩ C.lift b₀ ⁻¹' ψ.source ∧ c u ∈ Metric.ball (0:ℂ) R ∧
      (c u ≠ 0 → deriv lam (c u) ≠ 0) :=
    (hO₁.eventually_mem hu₀).and ((hct.eventually (hO₂.eventually_mem h0O₂)).and
      ((hct.eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hRpos))).and
        (hct.eventually (eventually_nhdsWithin_iff.mp hne))))
  obtain ⟨s, hs, hso, hu₀s⟩ := eventually_nhds_iff.mp hev
  have hcd : DifferentiableOn ℂ c s := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := ψ x₀)
      (hso.mem_nhds hu₀s)).mp ⟨fun u hu => ?_, hcc _ hu₀⟩
    obtain ⟨hus, hune⟩ := hu
    have h := hs u hus
    have hcu : c u ≠ 0 := by
      intro h0
      apply hune
      have := hlc' u h.1
      rw [h0, hlam0] at this
      exact this.symm
    have hd : HasDerivAt lam (deriv lam (c u)) (c u) :=
      (hlamd.differentiableAt (hO₂.mem_nhds h.2.1)).hasDerivAt
    exact (HasDerivAt.of_local_left_inverse (hcc u h.1) hd (h.2.2.2 hcu)
      ((hso.eventually_mem hus).mono fun y hy =>
        hlc' y (hs y hy).1)).differentiableAt.differentiableWithinAt
  have hQ : DifferentiableOn ℂ (fun u => chartAt ℂ (g 0) (g (c u))) s :=
    hH.comp hcd (fun u hu => (hs u hu).2.2.1)
  have hE : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun x => (chartAt ℂ (g 0)).symm (chartAt ℂ (g 0) (g (c (ψ x))))) x₀ := by
    have h1 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω ψ x₀ := by
      rw [hψ]
      exact (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ω) (x := x₀)).contMDiffAt
        ((chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀))
    have h2 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun u => chartAt ℂ (g 0) (g (c u))) (ψ x₀) :=
      contMDiffAt_iff_contDiffAt.mpr (hQ.analyticAt (hso.mem_nhds hu₀s)).contDiffAt
    have h3 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (chartAt ℂ (g 0)).symm
        (chartAt ℂ (g 0) (g (c (ψ x₀)))) := by
      refine (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := g 0)).contMDiffAt
        ((chartAt ℂ (g 0)).open_target.mem_nhds ?_)
      rw [hcu0]
      exact mem_chart_target ℂ (g 0)
    exact (h3.comp (ψ x₀) h2).comp x₀ h1
  refine hE.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx₀ψ, hΩ.mem_nhds hmem,
    (ψ.continuousAt hx₀ψ).preimage_mem_nhds (hso.mem_nhds hu₀s)] with x h1 h2 h3
  show f (P.realise b₀ ((P.obj b₀).val.curve.ν x))
      = (chartAt ℂ (g 0)).symm (chartAt ℂ (g 0) (g (c (ψ x))))
  have hcx : c (ψ x) = C.coord (pt P b₀ x) := by
    rw [hc]
    show C.coord (pt P b₀ (ψ.symm (ψ x))) = _
    rw [ψ.left_inv h1]
  have hb3 := back x h2
  have hwR : C.coord (pt P b₀ x) ∈ Metric.ball (0:ℂ) R := by
    rw [← hcx]
    exact (hs _ h3).2.2.1
  have hwδ : C.coord (pt P b₀ x) ∈ Metric.ball (0:ℂ) δ :=
    hsub (Metric.ball_subset_closedBall hwR)
  have hgx : g (C.coord (pt P b₀ x)) = f (P.realise b₀ ((P.obj b₀).val.curve.ν x)) :=
    (gval _ hb3.1).trans (congrArg f (Subtype.ext hb3.2.1))
  rw [hcx, (chartAt ℂ (g 0)).left_inv (inS _ (farg _ hwδ)).1, hgx]

end Fibre

/-! ## The theorem -/

theorem proved : ImplicitAtlas.Full.HF.TrajDMUniqueContSplit.SmoothLocusLimitStep := by
  intro hcharts hEU n hn P t b₀ b hb
  classical
  have hpt : ∀ x, P.F.proj (pt P b₀ x) = b₀ := fun x => (P.realise b₀ _).property
  have hch : ∀ z : P.T, P.F.proj z = b₀ → z ∈ Sm P → Nonempty (IsothermalFibreChart P b₀ z) :=
    fun z hz hs => hcharts n hn P b₀ z hz hs
  haveI : SecondCountableTopology (P.obj b₀).val.curve.N :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    {x : (P.obj b₀).val.curve.N | pt P b₀ x ∈ Sm P}
  haveI : Countable D := hDc.to_subtype
  have hC : ∀ j : D, Nonempty (IsothermalFibreChart P b₀ (pt P b₀ j.1.1)) :=
    fun j => hch _ (hpt _) j.1.2
  let C : ∀ j : D, IsothermalFibreChart P b₀ (pt P b₀ j.1.1) := fun j => Classical.choice (hC j)
  have hv : ∀ k, (fun j : D => sst (cr hEU hn P t ((C j).Φ (b k) 0)))
      ∈ Set.pi univ (fun _ : D => range sst) := fun k j _ => mem_range_self _
  haveI := fc_pi D
  obtain ⟨l, -, φ, hφ, hl⟩ :=
    (isCompact_univ_pi fun _ : D => isCompact_range continuous_sst).tendsto_subseq hv
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 b₀) := hb.comp hφ.tendsto_atTop
  have hdense : ∀ O : Set P.T, IsOpen O → ∀ z ∈ O, P.F.proj z = b₀ → z ∈ Sm P →
      ∃ s : ℕ → P.T, (∀ᶠ k in atTop, s k ∈ O) ∧
        (∀ᶠ k in atTop, P.F.proj (s k) = (b ∘ φ) k) ∧
        ∃ L, Tendsto (fun k => sst (cr hEU hn P t (s k))) atTop (𝓝 L) := by
    intro O hO z hzO hz hsm
    obtain ⟨x, hx⟩ := (P.obj b₀).val.curve.isQuotientMap.surjective ((P.realise b₀).symm ⟨z, hz⟩)
    have hxz : pt P b₀ x = z := by
      unfold pt
      rw [hx, Homeomorph.apply_symm_apply]
    have hxS : pt P b₀ x ∈ Sm P := by rw [hxz]; exact hsm
    have hne : (Subtype.val ⁻¹' (pt P b₀ ⁻¹' O) :
        Set {x : (P.obj b₀).val.curve.N | pt P b₀ x ∈ Sm P}).Nonempty := by
      refine ⟨⟨x, hxS⟩, ?_⟩
      show pt P b₀ x ∈ O
      rw [hxz]
      exact hzO
    obtain ⟨j, hjO, hjD⟩ := hDd.inter_open_nonempty _
      (hO.preimage ((pt_cont P b₀).comp continuous_subtype_val)) hne
    have hU : ∀ᶠ k in atTop, (b ∘ φ) k ∈ (C ⟨j, hjD⟩).U :=
      hb' ((C ⟨j, hjD⟩).isOpen_U.mem_nhds (C ⟨j, hjD⟩).mem_U)
    have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) (C ⟨j, hjD⟩).r := Metric.mem_ball_self (C ⟨j, hjD⟩).hr
    refine ⟨fun k => (C ⟨j, hjD⟩).Φ ((b ∘ φ) k) 0, ?_,
      hU.mono fun k hk => (C ⟨j, hjD⟩).proj_eq _ hk 0 h0, l ⟨j, hjD⟩,
      tendsto_pi_nhds.mp hl ⟨j, hjD⟩⟩
    have h1 := tendsto_chart P (C ⟨j, hjD⟩) h0 hb'
    rw [(C ⟨j, hjD⟩).center] at h1
    exact h1 (hO.mem_nhds hjO)
  have hlim : ∀ z : P.F.fibre b₀, z.val ∈ Sm P → ∃ a : S2, ∀ zs : ℕ → P.T,
      (∀ᶠ k in atTop, P.F.proj (zs k) = (b ∘ φ) k) → Tendsto zs atTop (𝓝 z.val) →
      Tendsto (fun k => cr hEU hn P t (zs k)) atTop (𝓝 a) := by
    intro z hz
    obtain ⟨Cz⟩ := hch z.val z.property hz
    exact limit_at hEU hn P t hb' hdense z.property hz Cz
  obtain ⟨f, hfdef⟩ : ∃ f : P.F.fibre b₀ → S2, f = fun z =>
      if h : z.val ∈ Sm P then Classical.choose (hlim z h) else OnePoint.some 0 := ⟨_, rfl⟩
  have hf : ∀ z : P.F.fibre b₀, z.val ∈ Sm P → ∀ zs : ℕ → P.T,
      (∀ᶠ k in atTop, P.F.proj (zs k) = (b ∘ φ) k) → Tendsto zs atTop (𝓝 z.val) →
      Tendsto (fun k => cr hEU hn P t (zs k)) atTop (𝓝 (f z)) := by
    intro z hz
    have e : f z = Classical.choose (hlim z hz) := by
      rw [hfdef]
      exact dif_pos hz
    rw [e]
    exact Classical.choose_spec (hlim z hz)
  have hmark : ∀ (i : Fin 3) (h : P.F.proj (P.F.mark (mk3 t i) b₀) = b₀),
      f ⟨P.F.mark (mk3 t i) b₀, h⟩ = val3 i := by
    intro i h
    have h1 := hf ⟨P.F.mark (mk3 t i) b₀, h⟩ (P.geom.marked_smooth _ _)
      (fun k => P.F.mark (mk3 t i) ((b ∘ φ) k))
      (Eventually.of_forall fun k => P.F.mark_section _ _)
      (((P.F.mark_continuous _).tendsto b₀).comp hb')
    have h2 := (continuous_sst.tendsto _).comp h1
    have h3 : Tendsto (sst ∘ fun k => cr hEU hn P t (P.F.mark (mk3 t i) ((b ∘ φ) k))) atTop
        (𝓝 (sst (val3 i))) := by
      simp only [Function.comp_def, cr_mark]
      exact tendsto_const_nhds
    exact sst_injective (tendsto_nhds_unique h2 h3)
  refine ⟨φ, f, hφ, ?_, ?_, hmark 0 (P.F.mark_section _ _), hmark 1 (P.F.mark_section _ _),
    hmark 2 (P.F.mark_section _ _)⟩
  · intro z z₀ hz₀ hsm hzk hz
    exact hf ⟨z₀, hz₀⟩ hsm z (Eventually.of_forall hzk) hz
  · intro x₀ hx₀
    have hsm := smooth_of_not_branch P b₀ hx₀
    obtain ⟨C₀⟩ := hch _ (hpt x₀) hsm
    exact (holo_at hEU hn P t hb' f hf x₀ C₀).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Smooth.Basic
