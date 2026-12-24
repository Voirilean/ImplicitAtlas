import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Local.Basic
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.FiniteDivisorRegression

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The actual order-bound formula includes the chart centre. -/
theorem value_zero_of_neg_one {k : ℕ} {d : M → ℤ} {q : M → ℂ}
    (hq : q ∈ diffSpace M k d) (x : M) (hd : d x = -1) : q x = 0 := by
  obtain ⟨h, hh, heq⟩ := hq x
  have H := mem_of_mem_nhds heq
  change q ((chartAt ℂ x).symm (chartAt ℂ x x)) *
    chartFactor M x (chartAt ℂ x x) ^ k =
      (chartAt ℂ x x - chartAt ℂ x x) ^ (-d x) * h (chartAt ℂ x x) at H
  rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), chartFactor_center, hd] at H
  simpa using H

/-- If the divisor enforces a zero at all points on one side of a chart,
its analytic germ has zero leading coefficient at the centre.
This uses only local continuity, not a global uniqueness theorem. -/
theorem leading_factor_on_side (p : M) (right : Bool) (k : ℕ) (d : M → ℤ)
    (q : M → ℂ) (hq : q ∈ diffSpace M k d)
    (hs : ∀ z ∈ (chartAt ℂ p).target,
      (if right then (chartAt ℂ p p).re < z.re else z.re < (chartAt ℂ p p).re) →
        d ((chartAt ℂ p).symm z) = -1) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k =
          (z - chartAt ℂ p p) ^ (-d p + 1) * h z := by
  let c := chartAt ℂ p p
  obtain ⟨g, hg, hqg⟩ := hq p
  have hzero : g c = 0 := by
    by_contra h0
    have hg' : ∀ᶠ z in 𝓝 c, g z ≠ 0 := hg.continuousAt.eventually_ne h0
    have ht : ∀ᶠ z in 𝓝 c, z ∈ (chartAt ℂ p).target :=
      (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
    have hall := hqg.and (hg'.and ht)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
    let w : ℂ := c + (if right then (r / 2 : ℝ) else -(r / 2) : ℝ)
    have hw : w ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [w]
      rw [add_sub_cancel_left]
      cases right <;> simp [abs_of_pos hr] <;> linarith
    have hside : if right then c.re < w.re else w.re < c.re := by
      cases right <;> simp [w] <;> linarith
    have hwne : w - c ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      rw [he] at hside
      cases right <;> simp at hside
    obtain ⟨ha, hnonzero, hwt⟩ := hball hw
    have hqw : q ((chartAt ℂ p).symm w) = 0 :=
      value_zero_of_neg_one hq _ (hs w hwt hside)
    rw [hqw, zero_mul] at ha
    exact hnonzero ((mul_eq_zero.mp ha.symm).resolve_left (zpow_ne_zero _ hwne))
  obtain ⟨h, hh, hfac⟩ := analyticAt_factor hg hzero
  refine ⟨h, hh, ?_⟩
  filter_upwards [hqg.filter_mono nhdsWithin_le_nhds, eventually_symm_ne p] with z hz hz'
  rw [hz, hfac z, zpow_add_one₀ hz'.2]
  ring

/-- A two-sided coefficient function on a single chart is not a divisor. -/
def badD (p : M) (x : M) : ℤ :=
  if (chartAt ℂ p x).re < (chartAt ℂ p p).re then -1
  else if (chartAt ℂ p p).re < (chartAt ℂ p x).re then 1 else 0

/-- Increase only the centre by one, as in the original leaf hypotheses. -/
def badE (p : M) (x : M) : ℤ := by
  classical
  exact if x = p then badD p x + 1 else badD p x

theorem bad_step (p : M) : badE p p = badD p p + 1 ∧
    ∀ x, x ≠ p → badE p x = badD p x := by
  constructor
  · simp [badE]
  · intro x hx
    simp [badE, hx]

theorem left_neg (p : M) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target)
    (h : z.re < (chartAt ℂ p p).re) : badE p ((chartAt ℂ p).symm z) = -1 := by
  have he := (chartAt ℂ p).right_inv hz
  have hn : (chartAt ℂ p).symm z ≠ p := by
    intro hh
    rw [hh] at he
    rw [← he] at h
    exact lt_irrefl _ h
  simp [badE, hn, badD, he, h]

theorem right_neg (p : M) (z : ℂ) (hz : z ∈ (chartAt ℂ p).target)
    (h : (chartAt ℂ p p).re < z.re) : -badD p ((chartAt ℂ p).symm z) = -1 := by
  have he := (chartAt ℂ p).right_inv hz
  simp [badD, he, h, not_lt_of_ge h.le]

/-- Exact original disjunction is false for these two-sided coefficients. -/
theorem old_disjunction_false (p : M) :
    ¬ ((∃ q ∈ diffSpace M 0 (badE p), ¬ ∃ h : ℂ → ℂ,
          AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
              (z - chartAt ℂ p p) ^ (-badD p p) * h z) ∨
      (∃ q ∈ diffSpace M 1 (fun x => -badD p x), ¬ ∃ h : ℂ → ℂ,
          AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
              (z - chartAt ℂ p p) ^ (badE p p) * h z)) := by
  rintro (⟨q, hq, hcontra⟩ | ⟨q, hq, hcontra⟩)
  · obtain ⟨h, hh, hfac⟩ := leading_factor_on_side p false 0 (badE p) q hq
      (fun z hz hs => left_neg p z hz hs)
    apply hcontra
    refine ⟨h, hh, ?_⟩
    have hx : -badE p p + 1 = -badD p p := by rw [(bad_step p).1]; ring
    simpa [hx] using hfac
  · obtain ⟨h, hh, hfac⟩ := leading_factor_on_side p true 1 (fun x => -badD p x) q hq
      (fun z hz hs => right_neg p z hz hs)
    apply hcontra
    refine ⟨h, hh, ?_⟩
    have hx : -(-badD p p) + 1 = badE p p := by rw [(bad_step p).1]; ring
    rw [← hx]
    exact hfac

/-- The actual project Riemann sphere is a compact connected Riemann manifold. -/
example : let M := ImplicitAtlas.Full.AN.RiemannSphere
    CompactSpace M ∧ ConnectedSpace M ∧ T2Space M ∧
      IsManifold 𝓘(ℂ, ℂ) ω M := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The excluded coefficient function has genuinely infinite support. -/
theorem badD_not_finite [T1Space M] (p : M) : ¬ (Function.support (badD p)).Finite := by
  intro hf
  let c := chartAt ℂ p p
  have hp : p ∈ (Function.support (badD p))ᶜ := by simp [Function.support, badD]
  have hnh : ∀ᶠ x in 𝓝 p, x ∈ (Function.support (badD p))ᶜ :=
    hf.isClosed.isOpen_compl.mem_nhds hp
  have hc : ContinuousAt (chartAt ℂ p).symm c :=
    (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
  have hc' : Tendsto (chartAt ℂ p).symm (𝓝 c) (𝓝 p) := by
    have H := hc.tendsto
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at H
    exact H
  have ht : ∀ᶠ z in 𝓝 c, z ∈ (chartAt ℂ p).target :=
    (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht.and (hc'.eventually hnh))
  let w : ℂ := c + (r / 2 : ℝ)
  have hw : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [w, abs_of_pos hr]
    linarith
  obtain ⟨hwt, hws⟩ := hball hw
  have he := (chartAt ℂ p).right_inv hwt
  have hs : c.re < w.re := by simp [w]; linarith
  have hn := right_neg p w hwt hs
  have hzero : badD p ((chartAt ℂ p).symm w) = 0 := by
    simpa [Function.support] using hws
  rw [hzero] at hn
  norm_num at hn

theorem finite_of_step {D E : M → ℤ} (p : M) (hD : (Function.support D).Finite)
    (hne : ∀ x, x ≠ p → E x = D x) : (Function.support E).Finite := by
  apply (hD.union (Set.finite_singleton p)).subset
  intro x hx
  by_cases h : x = p
  · exact Or.inr h
  · left
    simpa [Function.support, hne x h] using hx

theorem finite_parent (D : M →₀ ℤ) : (Function.support (D : M → ℤ)).Finite :=
  D.finite_support

/-- Positive regression: D = -[p], E = 0. The constant one witnesses the first jump. -/
theorem finite_positive (p : M) :
    ∃ D : M →₀ ℤ, (0 : M → ℤ) p = D p + 1 ∧
      (∀ x, x ≠ p → (0 : M → ℤ) x = D x) ∧
      (∃ q ∈ diffSpace M 0 (0 : M → ℤ), ¬ ∃ h : ℂ → ℂ,
        AnalyticAt ℂ h (chartAt ℂ p p) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
          q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
            (z - chartAt ℂ p p) ^ (-D p) * h z) := by
  classical
  refine ⟨Finsupp.single p (-1), ?_, ?_, fun _ => 1, ?_, ?_⟩
  · simp
  · intro x hx
    simp [Finsupp.single_apply, hx, Ne.symm hx]
  · intro x
    exact ⟨fun _ => 1, analyticAt_const, by simp⟩
  · rintro ⟨h, hh, hq⟩
    let c := chartAt ℂ p p
    have hEq : (fun _ : ℂ => (1 : ℂ)) =ᶠ[𝓝[≠] c] (fun z => (z - c) * h z) := by
      simpa using hq
    have hlim : Tendsto (fun z : ℂ => (z - c) * h z) (𝓝[≠] c) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => (z - c) * h z) c :=
        (continuousAt_id.sub continuousAt_const).mul hh.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have H := tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] c) (𝓝 1)) hlim hEq
    norm_num at H

/-- Contradiction to the literally quantified old target, instantiated on the actual compact sphere. -/
theorem no_unrestricted_jump
    (hjump : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
      (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
      (hne : ∀ x, x ≠ p → E x = D x),
      (∃ q ∈ diffSpace M 0 E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
              q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
                (z - chartAt ℂ p p) ^ (-D p) * h z) ∨
        (∃ q ∈ diffSpace M 1 (fun x => -D x), ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
              q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
                (z - chartAt ℂ p p) ^ (E p) * h z)) : False := by
  let p : ImplicitAtlas.Full.AN.RiemannSphere := OnePoint.some 0
  exact old_disjunction_false p
    (hjump _ (badD p) (badE p) p (bad_step p).1 (bad_step p).2)

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.FiniteDivisorRegression
