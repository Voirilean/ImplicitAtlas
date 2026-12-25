import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Openness.Neck
import Mathlib

/-!
# Bounds and limits across the neck `x * y = t`

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.  A pair of
holomorphic functions on the two branches of a plumbing collar which is bounded away from the
node and satisfies the neck relation is bounded on the whole collar, by the maximum principle on
an annulus whose inner circle is carried by `y = t / x` to the outer region of the other branch.
The limit statement then follows from the compactness theorem across the neck.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

/-- The maximum principle bound for one branch of the collar. -/
private lemma neck_bound_one {r ρ M T : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ < r) {t τ : ℂ}
    {α β : ℂ → ℂ} (hα : DifferentiableOn ℂ α {x | ‖t‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (hαM : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖α x‖ ≤ M)
    (hβM : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖β x‖ ≤ M)
    (hrel : ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → t ≠ 0 → α x * (t / x) + x * β (t / x) = τ)
    (hτ : ‖τ‖ ≤ T) (hext : t = 0 → DifferentiableOn ℂ α (ball 0 r)) :
    ∀ x, ‖t‖ / r < ‖x‖ → ‖x‖ < r → ‖α x‖ ≤ max M (2 * (T + ρ * M) / r) := by
  intro x hx1 hx2
  by_cases hxρ : ρ ≤ ‖x‖
  · exact (hαM x hx1 hx2 hxρ).trans (le_max_left _ _)
  rw [not_le] at hxρ
  by_cases ht : t = 0
  · have hcl : closure (ball (0 : ℂ) ρ) ⊆ ball 0 r := by
      rw [closure_ball _ hρ.ne']
      exact closedBall_subset_ball hρr
    refine (Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
      ((hext ht).mono hcl).diffContOnCl (C := M) (fun z hz => ?_) (subset_closure ?_)).trans
      (le_max_left _ _)
    · rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
      refine hαM z ?_ (hz ▸ hρr) hz.ge
      rw [hz, ht, norm_zero, zero_div]
      exact hρ
    · rwa [mem_ball_zero_iff]
  have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht
  set s := min ‖x‖ (min (‖t‖ / ρ) (2 * ‖t‖ / r)) with hs
  have hs1 : ‖t‖ / r < s := by
    refine lt_min hx1 (lt_min (div_lt_div_of_pos_left htpos hρ hρr) ?_)
    exact (div_lt_div_iff_of_pos_right hr).2 (by linarith)
  have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg htpos.le hr.le) hs1
  have hsx : s ≤ ‖x‖ := min_le_left _ _
  have hsρ : s ≤ ‖t‖ / ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hsr : s ≤ 2 * ‖t‖ / r := (min_le_right _ _).trans (min_le_right _ _)
  -- the bound on the inner circle
  have inner : ∀ z : ℂ, ‖z‖ = s → ‖α z‖ ≤ 2 * (T + ρ * M) / r := by
    intro z hz
    have hz1 : ‖t‖ / r < ‖z‖ := hz ▸ hs1
    have hz2 : ‖z‖ < r := hz ▸ lt_of_le_of_lt hsx hx2
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hs0)
    have hy : ‖t / z‖ = ‖t‖ / s := by rw [norm_div, hz]
    have hyρ : ρ ≤ ‖t / z‖ := by
      rw [hy, le_div_iff₀ hs0, mul_comm]
      exact (le_div_iff₀ hρ).1 hsρ
    have hy1 : ‖t‖ / r < ‖t / z‖ := by
      rw [hy]
      exact div_lt_div_of_pos_left htpos hs0 (lt_of_le_of_lt hsx hx2)
    have hy2 : ‖t / z‖ < r := by
      rw [hy, div_lt_iff₀ hs0, mul_comm]
      exact (div_lt_iff₀ hr).1 hs1
    have hβ := hβM _ hy1 hy2 hyρ
    have hM : 0 ≤ M := (norm_nonneg _).trans hβ
    have hT : 0 ≤ T := (norm_nonneg _).trans hτ
    have h := hrel z hz1 hz2 ht
    have h' : α z * (t / z) = τ - z * β (t / z) := by rw [← h]; ring
    have h1 : ‖α z‖ * (‖t‖ / s) ≤ T + ρ * M := by
      rw [← hy, ← norm_mul, h']
      refine (norm_sub_le _ _).trans (add_le_add hτ ?_)
      rw [norm_mul, hz]
      exact mul_le_mul (hsx.trans hxρ.le) hβ (norm_nonneg _) hρ.le
    have h2 : ‖α z‖ ≤ (T + ρ * M) * (s / ‖t‖) := by
      have := mul_le_mul_of_nonneg_right h1 (div_nonneg hs0.le htpos.le)
      have e : ‖α z‖ * (‖t‖ / s) * (s / ‖t‖) = ‖α z‖ := by
        field_simp
        exact mul_div_cancel_right₀ _ htpos.ne'
      rwa [e] at this
    refine h2.trans ?_
    have h3 : s / ‖t‖ ≤ 2 / r := by
      rw [div_le_iff₀ htpos]
      calc s ≤ 2 * ‖t‖ / r := hsr
        _ = 2 / r * ‖t‖ := by ring
    calc (T + ρ * M) * (s / ‖t‖) ≤ (T + ρ * M) * (2 / r) :=
          mul_le_mul_of_nonneg_left h3 (add_nonneg hT (mul_nonneg hρ.le hM))
      _ = 2 * (T + ρ * M) / r := by ring
  rcases hsx.eq_or_lt with hxs | hxs
  · exact (inner x hxs.symm).trans (le_max_right _ _)
  set U : Set ℂ := {z | s < ‖z‖ ∧ ‖z‖ < ρ} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hcl : closure U ⊆ {z | s ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hsub : closure U ⊆ {z | ‖t‖ / r < ‖z‖ ∧ ‖z‖ < r} := fun z hz =>
    ⟨lt_of_lt_of_le hs1 (hcl hz).1, lt_of_le_of_lt (hcl hz).2 hρr⟩
  have hbd : Bornology.IsBounded U :=
    (isBounded_ball (x := (0 : ℂ)) (r := ρ)).subset fun z hz => by
      rw [mem_ball_zero_iff]
      exact hz.2
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := U) hbd
    (hα.mono hsub).diffContOnCl (fun z hz => ?_) (subset_closure ⟨hxs, hxρ⟩)
  rw [hUo.frontier_eq] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have h := hcl hz1
  rcases h.1.eq_or_lt with h1 | h1
  · exact (inner z h1.symm).trans (le_max_right _ _)
  have h2 : ‖z‖ = ρ := le_antisymm h.2 (not_lt.1 fun h2 => hz2 ⟨h1, h2⟩)
  exact (hαM z (hsub hz1).1 (hsub hz1).2 h2.ge).trans (le_max_left _ _)

/-- A collar pair bounded away from the node is bounded on the whole collar. -/
theorem neck_inner_bound :
    ∀ (r ρ M T : ℝ), 0 < r → 0 < ρ → ρ < r → ∀ (t τ : ℕ → ℂ) (α β : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (α k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (β k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖α k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖β k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → t k ≠ 0 → α k x * (t k / x) + x * β k (t k / x) = τ k) →
      (∀ k, ‖τ k‖ ≤ T) →
      (∀ k, t k = 0 → DifferentiableOn ℂ (α k) (ball 0 r) ∧ DifferentiableOn ℂ (β k) (ball 0 r)) →
      ∃ M' : ℝ, ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖α k x‖ ≤ M' ∧ ‖β k x‖ ≤ M' := by
  intro r ρ M T hr hρ hρr t τ α β hα hβ hαM hβM hrel hτ hext
  refine ⟨max M (2 * (T + ρ * M) / r), fun k x hx1 hx2 => ⟨?_, ?_⟩⟩
  · exact neck_bound_one hr hρ hρr (hα k) (hαM k) (hβM k) (hrel k) (hτ k)
      (fun h => (hext k h).1) x hx1 hx2
  · refine neck_bound_one (β := α k) (τ := τ k) hr hρ hρr (hβ k) (hβM k) (hαM k)
      (fun y hy1 hy2 ht => ?_) (hτ k) (fun h => (hext k h).2) x hx1 hx2
    have htpos : 0 < ‖t k‖ := norm_pos_iff.2 ht
    have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (div_nonneg htpos.le hr.le) hy1
    have h1 : ‖t k‖ / r < ‖t k / y‖ := by
      rw [norm_div]
      exact div_lt_div_of_pos_left htpos hy0 hy2
    have h2 : ‖t k / y‖ < r := by
      rw [norm_div, div_lt_iff₀ hy0, mul_comm]
      exact (div_lt_iff₀ hr).1 hy1
    have h := hrel k _ h1 h2 ht
    rw [div_div_cancel₀ ht] at h
    rw [← h]
    ring

/-- **Limits across the neck.** -/
theorem neck_limit :
    ∀ (r ρ M T : ℝ), 0 < r → 0 < ρ → ρ < r → ∀ (t τ : ℕ → ℂ) (τ₀ : ℂ),
      Tendsto t atTop (𝓝 0) → Tendsto τ atTop (𝓝 τ₀) → ∀ (α β : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (α k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (β k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖α k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖β k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → t k ≠ 0 → α k x * (t k / x) + x * β k (t k / x) = τ k) →
      (∀ k, ‖τ k‖ ≤ T) →
      (∀ k, t k = 0 → DifferentiableOn ℂ (α k) (ball 0 r) ∧ α k 0 = 0 ∧
        DifferentiableOn ℂ (β k) (ball 0 r) ∧ β k 0 = 0 ∧ τ k = 0) →
      τ₀ = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℂ → ℂ,
        DifferentiableOn ℂ A (ball 0 r) ∧ DifferentiableOn ℂ B (ball 0 r) ∧ A 0 = 0 ∧ B 0 = 0 ∧
        TendstoLocallyUniformlyOn (fun k => α (φ k)) A atTop (ball 0 r \ {0}) ∧
        TendstoLocallyUniformlyOn (fun k => β (φ k)) B atTop (ball 0 r \ {0}) := by
  intro r ρ M T hr hρ hρr t τ τ₀ ht hτ α β hα hβ hαM hβM hrel hτT hext
  obtain ⟨M', hM'⟩ := neck_inner_bound r ρ M T hr hρ hρr t τ α β hα hβ hαM hβM hrel hτT
    (fun k hk => ⟨(hext k hk).1, (hext k hk).2.2.1⟩)
  have hsmall : ∀ᶠ k in atTop, ‖t k‖ < r ^ 2 := by
    have h := ht.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (pow_pos hr 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hzero : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 r) → f 0 = 0 →
      Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    intro f hf h0
    have hc : ContinuousAt f 0 :=
      hf.continuousOn.continuousAt (ball_mem_nhds _ hr)
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨h0, φ, hφ, A, B, hA, hB, hA0, hB0, hAu, hBu⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.neck_compactness r M' hr
      (fun k => t (k + N)) (fun k => τ (k + N)) τ₀ (ht.comp (tendsto_add_atTop_nat N))
      (hτ.comp (tendsto_add_atTop_nat N)) (fun k => hN _ (Nat.le_add_left N k))
      (fun k => α (k + N)) (fun k => β (k + N)) (fun k => hα _) (fun k => hβ _)
      (fun k x h1 h2 => (hM' _ x h1 h2).1) (fun k x h1 h2 => (hM' _ x h1 h2).2)
      (fun k h x h1 h2 => hrel _ x h1 h2 h)
      (fun k h => ⟨(hext _ h).2.2.2.2, hzero _ (hext _ h).1 (hext _ h).2.1,
        hzero _ (hext _ h).2.2.1 (hext _ h).2.2.2.1⟩)
  exact ⟨h0, fun k => φ k + N, hφ.add_const N, A, B, hA, hB, hA0, hB0, hAu, hBu⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
