import Mathlib

/-!
# Near-identity maps on the neck annulus `x y = t`

Deligne–Mumford 1969, §1.  On the annulus `‖t‖ / r < ‖x‖ < r` let `X`, `Y` be holomorphic with
`X Y = s`, close to `x` on the outer part and close to `t / x` on the inner part.  Comparing the
circle averages of `X / x` on the two ends (Cauchy's theorem on the annulus) gives
`s = t + O(‖t‖ ε)`, and the maximum principle then gives multiplicative bounds everywhere.
-/

noncomputable section
open scoped Topology Real
open Set Filter Metric Complex

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NeckQuotient

/-- The estimate on a single neck annulus. -/
theorem neck_single (r C ε : ℝ) (t s : ℂ) (X Y : ℂ → ℂ) (hr : 0 < r) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (ht : t ≠ 0) (htr : ‖t‖ < r ^ 2 / 4) (hδ20 : 2 * C * ε / r ≤ 1 / 20)
    (hX : DifferentiableOn ℂ X {x | ‖t‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (hY : DifferentiableOn ℂ Y {x | ‖t‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (hXY : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → X x * Y x = s)
    (hXo : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖x‖ → ‖X x - x‖ ≤ C * ε)
    (hYi : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖t / x‖ → ‖Y x - t / x‖ ≤ C * ε) :
    ‖s - t‖ ≤ 64 * C / r * ‖t‖ * ε ∧
      ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r →
        ‖X x - x‖ ≤ 64 * C / r * ε * ‖x‖ ∧ ‖Y x - t / x‖ ≤ 64 * C / r * ε * ‖t / x‖ := by
  set A : Set ℂ := {x | ‖t‖ / r < ‖x‖ ∧ ‖x‖ < r} with hA
  set δ : ℝ := 2 * C * ε / r with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht
  have htr0 : 0 < ‖t‖ / r := div_pos htpos hr
  set ρ : ℝ := ‖t‖ / r * 2 with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ‖t‖ / r < ρ := by rw [hρdef]; linarith
  have hρr : ρ < r / 2 := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_div_iff₀ hr two_pos]
    nlinarith
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : ∀ x : ℂ, ρ ≤ ‖x‖ → ‖x‖ ≤ r / 2 → x ∈ A := fun x h1 h2 =>
    ⟨lt_of_lt_of_le hρ1 h1, by linarith⟩
  have hx0 : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have h1 := hx.1
    rw [h0, norm_zero] at h1
    exact absurd h1 (not_lt.2 htr0.le)
  set h : ℂ → ℂ := fun x => X x / x with hhdef
  have hh : DifferentiableOn ℂ h A := hX.div differentiableOn_id hx0
  have hout : ∀ x ∈ A, r / 2 ≤ ‖x‖ → ‖h x - 1‖ ≤ δ := by
    intro x hx hx2
    have hxne := hx0 x hx
    have e : h x - 1 = (X x - x) / x := by
      rw [sub_div, div_self hxne]
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hxne)]
    calc ‖X x - x‖ ≤ C * ε := hXo x hx.1 hx.2 hx2
      _ = δ * (r / 2) := by rw [hδdef]; field_simp; ring
      _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_left hx2 hδ0
  set q : ℂ → ℂ := fun x => Y x * x / t with hqdef
  have hin : ∀ x ∈ A, ‖x‖ ≤ ρ → ‖q x - 1‖ ≤ δ ∧ h x = s / t * (q x)⁻¹ ∧
      ‖(q x)⁻¹ - 1‖ ≤ 2 * δ := by
    intro x hx hx2
    have hxne := hx0 x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hxne
    have htx : r / 2 ≤ ‖t / x‖ := by
      rw [norm_div, le_div_iff₀ hxn]
      calc r / 2 * ‖x‖ ≤ r / 2 * ρ := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = ‖t‖ := by rw [hρdef]; field_simp; ring
    have hq1 : ‖q x - 1‖ ≤ δ := by
      have e : q x - 1 = (Y x - t / x) * (x / t) := by
        simp only [hqdef]
        field_simp
      rw [e, norm_mul, norm_div]
      have h1 := hYi x hx.1 hx.2 htx
      have h2 : ‖x‖ / ‖t‖ ≤ 2 / r := by
        rw [div_le_div_iff₀ htpos hr]
        calc ‖x‖ * r ≤ ρ * r := mul_le_mul_of_nonneg_right hx2 hr.le
          _ = 2 * ‖t‖ := by rw [hρdef]; field_simp; ring
      calc ‖Y x - t / x‖ * (‖x‖ / ‖t‖) ≤ (C * ε) * (2 / r) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = δ := by rw [hδdef]; ring
    have hqn : 1 - δ ≤ ‖q x‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (q x)
      rw [norm_one, norm_sub_rev] at h1
      linarith
    have hq0 : q x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hqn
      linarith
    have hY0 : Y x ≠ 0 := by
      intro h0
      apply hq0
      simp only [hqdef, h0, zero_mul, zero_div]
    refine ⟨hq1, ?_, ?_⟩
    · have hXx : X x = s / Y x := by
        rw [eq_div_iff hY0]
        exact hXY x hx.1 hx.2
      simp only [hhdef, hqdef, hXx]
      field_simp
    · have e : (q x)⁻¹ - 1 = (1 - q x) / q x := by
        rw [sub_div, div_self hq0, one_div]
      rw [e, norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.2 hq0)]
      calc ‖q x - 1‖ ≤ δ := hq1
        _ ≤ 2 * δ * (1 - δ) := by nlinarith
        _ ≤ 2 * δ * ‖q x‖ := mul_le_mul_of_nonneg_left hqn (by positivity)
  -- circle averages at the two ends
  have hsph : ∀ R : ℝ, ρ ≤ R → R ≤ r / 2 → sphere (0:ℂ) R ⊆ A := by
    intro R h1 h2 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact hsub z (by rw [hz]; exact h1) (by rw [hz]; exact h2)
  have hinv : ∀ R : ℝ, 0 < R → ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0:ℂ) R) := by
    intro R hR
    refine continuousOn_inv₀.mono fun z hz h0 => ?_
    rw [mem_sphere_zero_iff_norm, show z = 0 from h0, norm_zero] at hz
    exact hR.ne hz
  have havg : ∀ (R : ℝ), 0 < R → ∀ (f : ℂ → ℂ), ContinuousOn f (sphere (0:ℂ) R) →
      ∀ M : ℝ, (∀ z ∈ sphere (0:ℂ) R, ‖f z - 1‖ ≤ M) →
      ∃ E : ℂ, ‖E‖ ≤ 2 * π * M ∧ (∮ z in C(0, R), z⁻¹ * f z) = 2 * π * I + E := by
    intro R hR f hf M hM
    refine ⟨∮ z in C(0, R), z⁻¹ * (f z - 1), ?_, ?_⟩
    · have h1 : ∀ z ∈ sphere (0:ℂ) R, ‖z⁻¹ * (f z - 1)‖ ≤ R⁻¹ * M := by
        intro z hz
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
        rw [norm_mul, norm_inv, hzn]
        exact mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
      have h2 := circleIntegral.norm_integral_le_of_norm_le_const hR.le h1
      have e : 2 * π * R * (R⁻¹ * M) = 2 * π * M := by
        field_simp
        ring
      rwa [e] at h2
    · have h1 : CircleIntegrable (fun z : ℂ => z⁻¹) 0 R := (hinv R hR).circleIntegrable hR.le
      have h2 : CircleIntegrable (fun z : ℂ => z⁻¹ * (f z - 1)) 0 R :=
        ((hinv R hR).mul (hf.sub continuousOn_const)).circleIntegrable hR.le
      have h5 : CircleIntegrable (fun z : ℂ => z⁻¹ * f z) 0 R :=
        ((hinv R hR).mul hf).circleIntegrable hR.le
      have e : (∮ z in C(0, R), z⁻¹ * (f z - 1)) =
          (∮ z in C(0, R), z⁻¹ * f z) - ∮ z in C(0, R), z⁻¹ := by
        rw [← circleIntegral.integral_sub h5 h1]
        exact circleIntegral.integral_congr hR.le fun z _ => by ring
      have h3 : (∮ z in C(0, R), z⁻¹) = 2 * π * I := by
        have h4 := circleIntegral.integral_sub_center_inv (0:ℂ) hR.ne'
        simpa only [sub_zero] using h4
      rw [e, h3]
      ring
  have hcauchy : (∮ z in C(0, r / 2), z⁻¹ * h z) = ∮ z in C(0, ρ), z⁻¹ * h z := by
    have hmem : ∀ z ∈ closedBall (0:ℂ) (r/2) \ ball 0 ρ, z ∈ A := by
      intro z hz
      rw [mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact hsub z hz.2 hz.1
    have hh' : DifferentiableOn ℂ (fun z => z⁻¹ * h z) A := (differentiableOn_inv.mono hx0).mul hh
    exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (c := (0:ℂ)) (f := fun z => z⁻¹ * h z) (s := ∅) hρ0 hρr.le countable_empty
      (hh'.continuousOn.mono hmem) (fun z hz => hh'.differentiableAt (hAopen.mem_nhds (hmem z
        ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)))
  have hst : ‖s / t - 1‖ ≤ 6 * δ := by
    have hS2 := hsph (r/2) hρr.le le_rfl
    have hS1 := hsph ρ le_rfl hρr.le
    obtain ⟨E2, hE2, e2⟩ := havg (r/2) (by positivity) h (hh.continuousOn.mono hS2) δ
      (fun z hz => hout z (hS2 hz) (mem_sphere_zero_iff_norm.1 hz).ge)
    have hqc : ContinuousOn (fun z => (q z)⁻¹) (sphere (0:ℂ) ρ) := by
      refine ContinuousOn.inv₀ (((hY.continuousOn.mono hS1).mul continuousOn_id).div_const t) ?_
      intro z hz h0
      have h1 := (hin z (hS1 hz) (mem_sphere_zero_iff_norm.1 hz).le).1
      rw [h0, zero_sub, norm_neg, norm_one] at h1
      linarith
    obtain ⟨E1, hE1, e1⟩ := havg ρ hρ0 (fun z => (q z)⁻¹) hqc (2 * δ)
      (fun z hz => (hin z (hS1 hz) (mem_sphere_zero_iff_norm.1 hz).le).2.2)
    have e3 : (∮ z in C(0, ρ), z⁻¹ * h z) = s / t * ∮ z in C(0, ρ), z⁻¹ * (q z)⁻¹ := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
      dsimp only
      rw [(hin z (hS1 hz) (mem_sphere_zero_iff_norm.1 hz).le).2.1]
      ring
    have e4 : 2 * π * I + E2 = s / t * (2 * π * I + E1) := by
      rw [← e2, ← e1, ← e3]
      exact hcauchy
    have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, show ‖(2:ℂ)‖ = 2 by norm_num]
    have hden : π ≤ ‖2 * π * I + E1‖ := by
      have h1 := norm_sub_norm_le (2 * π * I : ℂ) (-E1)
      rw [norm_neg, sub_neg_eq_add, h2π] at h1
      have h2 : 2 * π * (2 * δ) ≤ π := by nlinarith [Real.pi_pos]
      linarith
    have e5 : (s / t - 1) * (2 * π * I + E1) = E2 - E1 := by
      linear_combination -e4
    have h6 : ‖s / t - 1‖ * π ≤ 6 * δ * π :=
      calc ‖s / t - 1‖ * π ≤ ‖s / t - 1‖ * ‖2 * π * I + E1‖ :=
            mul_le_mul_of_nonneg_left hden (norm_nonneg _)
        _ = ‖E2 - E1‖ := by rw [← norm_mul, e5]
        _ ≤ ‖E2‖ + ‖E1‖ := norm_sub_le _ _
        _ ≤ 2 * π * δ + 2 * π * (2 * δ) := add_le_add hE2 hE1
        _ = 6 * δ * π := by ring
    exact le_of_mul_le_mul_right h6 Real.pi_pos
  have hstn : ‖s / t‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (s / t) 1
    rw [norm_one] at h1
    linarith
  have hinner : ∀ x ∈ A, ‖x‖ ≤ ρ → ‖h x - 1‖ ≤ 10 * δ := by
    intro x hx hx2
    obtain ⟨_, he, hq2⟩ := hin x hx hx2
    have e : h x - 1 = s / t * ((q x)⁻¹ - 1) + (s / t - 1) := by rw [he]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 : ‖s / t‖ * ‖(q x)⁻¹ - 1‖ ≤ 2 * (2 * δ) :=
      mul_le_mul hstn hq2 (norm_nonneg _) (by norm_num)
    linarith
  have hall : ∀ x ∈ A, ‖h x - 1‖ ≤ 10 * δ := by
    intro x hx
    by_cases h1 : r / 2 ≤ ‖x‖
    · exact (hout x hx h1).trans (by linarith)
    by_cases h2 : ‖x‖ ≤ ρ
    · exact hinner x hx h2
    push_neg at h1 h2
    set U : Set ℂ := {z | ρ < ‖z‖ ∧ ‖z‖ < r / 2} with hU
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hcl : closure U ⊆ {z | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ r / 2} :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hbdd : Bornology.IsBounded U :=
      (isBounded_ball (x := (0:ℂ)) (r := r/2)).subset fun z hz => mem_ball_zero_iff.2 hz.2
    have hd : DiffContOnCl ℂ (fun z => h z - 1) U :=
      ((hh.sub_const 1).mono fun z hz => hsub z (hcl hz).1 (hcl hz).2).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hd (fun z hz => ?_)
      (subset_closure ⟨h2, h1⟩)
    rw [hUo.frontier_eq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨h3, h4⟩ := hcl hz1
    have hzA := hsub z h3 h4
    rcases h3.lt_or_eq with h5 | h5
    · rcases h4.lt_or_eq with h6 | h6
      · exact absurd ⟨h5, h6⟩ hz2
      · exact (hout z hzA h6.ge).trans (by linarith)
    · exact hinner z hzA h5.ge
  have h64 : ∀ a : ℝ, 0 ≤ a → a ≤ 32 → a * δ ≤ 64 * C / r * ε := by
    intro a _ ha
    have e : 64 * C / r * ε = 32 * δ := by rw [hδdef]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ha hδ0
  refine ⟨?_, fun x hx1 hx2 => ?_⟩
  · have e : s - t = t * (s / t - 1) := by field_simp
    rw [e, norm_mul]
    calc ‖t‖ * ‖s / t - 1‖ ≤ ‖t‖ * (6 * δ) := mul_le_mul_of_nonneg_left hst htpos.le
      _ ≤ ‖t‖ * (64 * C / r * ε) :=
          mul_le_mul_of_nonneg_left (h64 6 (by norm_num) (by norm_num)) htpos.le
      _ = 64 * C / r * ‖t‖ * ε := by ring
  · have hx : x ∈ A := ⟨hx1, hx2⟩
    have hxne := hx0 x hx
    have h1 := hall x hx
    have eX : X x - x = x * (h x - 1) := by
      simp only [hhdef]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [eX, norm_mul, mul_comm ‖x‖]
      exact mul_le_mul_of_nonneg_right (h1.trans (h64 10 (by norm_num) (by norm_num)))
        (norm_nonneg _)
    · have hhn : (1:ℝ) / 2 ≤ ‖h x‖ := by
        have h2 := norm_sub_norm_le (1 : ℂ) (h x)
        rw [norm_one, norm_sub_rev] at h2
        linarith
      have hh0 : h x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hhn
        linarith
      have hX0 : X x ≠ 0 := by
        intro h0
        apply hh0
        simp only [hhdef, h0, zero_div]
      have hYx : Y x = s / X x := by
        rw [eq_div_iff hX0, mul_comm]
        exact hXY x hx1 hx2
      have eY : Y x - t / x = t / x * ((s / t - h x) / h x) := by
        rw [hYx]
        simp only [hhdef]
        field_simp
        ring
      have h3 : ‖(s / t - h x) / h x‖ ≤ 32 * δ := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hh0)]
        have h4 : ‖s / t - h x‖ ≤ 16 * δ := by
          have e : s / t - h x = (s / t - 1) - (h x - 1) := by ring
          rw [e]
          exact (norm_sub_le _ _).trans (by linarith)
        calc ‖s / t - h x‖ ≤ 16 * δ := h4
          _ = 32 * δ * (1 / 2) := by ring
          _ ≤ 32 * δ * ‖h x‖ := mul_le_mul_of_nonneg_left hhn (by positivity)
      rw [eY, norm_mul, mul_comm ‖t / x‖]
      exact mul_le_mul_of_nonneg_right (h3.trans (h64 32 (by norm_num) le_rfl)) (norm_nonneg _)

theorem neck_isom_bounds : ∀ (r C : ℝ), 0 < r → ∀ (t s : ℕ → ℂ) (ε : ℕ → ℝ), (∀ k, t k ≠ 0) →
    Tendsto t atTop (𝓝 0) → (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
    ∀ (X Y : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (X k) {x : ℂ | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (Y k) {x : ℂ | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → X k x * Y k x = s k) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖x‖ → ‖X k x - x‖ ≤ C * ε k) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖t k / x‖ →
        ‖Y k x - t k / x‖ ≤ C * ε k) →
      ∃ C' : ℝ, ∀ᶠ k in atTop, ‖s k - t k‖ ≤ C' * ‖t k‖ * ε k ∧
        ∀ x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r →
          ‖X k x - x‖ ≤ C' * ε k * ‖x‖ ∧ ‖Y k x - t k / x‖ ≤ C' * ε k * ‖t k / x‖ := by
  intro r C hr t s ε ht htlim hε hεlim X Y hX hY hXY hXo hYi
  set C0 : ℝ := max C 0 with hC0
  refine ⟨64 * C0 / r, ?_⟩
  have h1 : ∀ᶠ k in atTop, ‖t k‖ < r ^ 2 / 4 := by
    have h := tendsto_norm_zero.comp htlim
    exact h.eventually_lt_const (by positivity)
  have h2 : ∀ᶠ k in atTop, 2 * C0 * ε k / r ≤ 1 / 20 := by
    have h : Tendsto (fun k => 2 * C0 * ε k / r) atTop (𝓝 0) := by
      have h := (hεlim.const_mul (2 * C0)).div_const r
      rwa [mul_zero, zero_div] at h
    exact h.eventually_le_const (by norm_num)
  filter_upwards [h1, h2] with k hk1 hk2
  have hle : C * ε k ≤ C0 * ε k := mul_le_mul_of_nonneg_right (le_max_left _ _) (hε k).le
  exact neck_single r C0 (ε k) (t k) (s k) (X k) (Y k) hr (le_max_right _ _) (hε k).le (ht k) hk1
    hk2 (hX k) (hY k) (hXY k) (fun x a b c => (hXo k x a b c).trans hle)
    (fun x a b c => (hYi k x a b c).trans hle)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NeckQuotient
