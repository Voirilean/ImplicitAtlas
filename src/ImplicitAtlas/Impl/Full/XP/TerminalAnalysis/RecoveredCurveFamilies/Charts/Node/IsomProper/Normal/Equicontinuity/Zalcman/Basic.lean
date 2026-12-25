import Mathlib

/-!
Zalcman–Brody reparametrization for holomorphic discs with values in a compact subset of a complex
manifold.

The size of a derivative is measured through a continuous map of the manifold into a finite product
of copies of `ℝ × E`, built from cut-offs of finitely many charts. It is injective on the compact set
and takes holomorphic maps to `C¹` maps.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman

open scoped Manifold ContDiff Topology
open Set Filter Metric

section Embedding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- A cut-off of the chart at `p`. -/
theorem exists_cutoff (p : M) :
    ∃ β : M → ℝ, Continuous β ∧ Continuous (fun q => β q • chartAt E p q) ∧ β p = 1 ∧
      (∀ q, β q ≠ 0 → q ∈ (chartAt E p).source) ∧
      ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] (V : Set G) (g : G → M), IsOpen V →
        ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, E) ω g V →
          ContDiffOn ℝ 1 (fun v => (β (g v), β (g v) • chartAt E p (g v))) V := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1
    ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hp))
  let b : ContDiffBump (chartAt E p p) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let β : M → ℝ := fun q => if q ∈ (chartAt E p).source then b (chartAt E p q) else 0
  have hC : IsCompact ((chartAt E p).symm '' closedBall (chartAt E p p) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((chartAt E p).continuousOn_symm.mono hrt)
  have hsupp : ∀ q, β q ≠ 0 →
      q ∈ (chartAt E p).source ∧ q ∈ (chartAt E p).symm '' closedBall (chartAt E p p) r := by
    intro q hq
    by_cases hs : q ∈ (chartAt E p).source
    · have h1 : chartAt E p q ∈ Function.support b := by
        have h2 : β q = b (chartAt E p q) := if_pos hs
        rwa [h2] at hq
      rw [b.support_eq] at h1
      exact ⟨hs, chartAt E p q, ball_subset_closedBall h1, (chartAt E p).left_inv hs⟩
    · exact absurd (if_neg hs : β q = 0) hq
  have hloc : ∀ q, q ∈ (chartAt E p).source ∨ β =ᶠ[𝓝 q] 0 := by
    intro q
    by_cases hq : q ∈ (chartAt E p).symm '' closedBall (chartAt E p p) r
    · obtain ⟨v, hv, rfl⟩ := hq
      exact Or.inl ((chartAt E p).map_target (hrt hv))
    · refine Or.inr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with y hy
      by_contra h
      exact hy (hsupp y h).2
  have hβe : ∀ q ∈ (chartAt E p).source, β =ᶠ[𝓝 q] fun y => b (chartAt E p y) := by
    intro q hq
    filter_upwards [(chartAt E p).open_source.mem_nhds hq] with y hy
    exact if_pos hy
  have hβc : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro q
    rcases hloc q with hq | hq
    · exact (b.continuous.continuousAt.comp ((chartAt E p).continuousAt hq)).congr (hβe q hq).symm
    · exact (continuousAt_const (y := (0 : ℝ))).congr hq.symm
  have hβc2 : Continuous (fun q => β q • chartAt E p q) := by
    rw [continuous_iff_continuousAt]
    intro q
    rcases hloc q with hq | hq
    · have h1 : ContinuousAt (fun y => b (chartAt E p y) • chartAt E p y) q :=
        (b.continuous.continuousAt.comp ((chartAt E p).continuousAt hq)).smul
          ((chartAt E p).continuousAt hq)
      refine h1.congr ?_
      filter_upwards [hβe q hq] with y hy
      rw [hy]
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [hq] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
  refine ⟨β, hβc, hβc2, ?_, fun q hq => (hsupp q hq).1, ?_⟩
  · have h1 : β p = b (chartAt E p p) := if_pos hp
    rw [h1]
    exact b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)
  · intro G _ _ V g hV hg v hv
    refine ContDiffAt.contDiffWithinAt ?_
    have hgv : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, E) ω g v := hg.contMDiffAt (hV.mem_nhds hv)
    rcases hloc (g v) with hq | hq
    · have h1 : ContMDiffAt 𝓘(ℂ, G) 𝓘(ℂ, E) ω (fun u => chartAt E p (g u)) v :=
        ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (n := ω) (x := p)).contMDiffAt
          ((chartAt E p).open_source.mem_nhds hq)).comp v hgv
      have h2 : ContDiffAt ℝ 1 (fun u => chartAt E p (g u)) v :=
        (h1.contDiffAt.restrict_scalars ℝ).of_le le_top
      have h3 : ContDiffAt ℝ 1 (fun u => b (chartAt E p (g u))) v :=
        (b.contDiff (n := 1)).contDiffAt.comp v h2
      refine (h3.prod (h3.smul h2)).congr_of_eventuallyEq ?_
      filter_upwards [hgv.continuousAt.eventually (hβe (g v) hq)] with u hu
      rw [hu]
    · refine (contDiffAt_const (c := (0 : ℝ × E))).congr_of_eventuallyEq ?_
      filter_upwards [hgv.continuousAt.eventually hq] with u hu
      simp only [hu, Pi.zero_apply, zero_smul, Prod.mk_zero_zero]

/-- A compact subset of a complex manifold has a continuous map to a finite dimensional space which
is injective on it and takes holomorphic maps to `C¹` maps. -/
theorem exists_embedding {K : Set M} (hK : IsCompact K) :
    ∃ (t : Finset M) (F : M → t → ℝ × E), Continuous F ∧ InjOn F K ∧
      ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] (V : Set G) (g : G → M), IsOpen V →
        ContMDiffOn 𝓘(ℂ, G) 𝓘(ℂ, E) ω g V → ContDiffOn ℝ 1 (fun v => F (g v)) V := by
  choose β hβ hβs hβp hβsrc hsm using exists_cutoff (E := E) (M := M)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun p => {q | 0 < β p q}) fun p _ =>
    (isOpen_lt continuous_const (hβ p)).mem_nhds (by simp [hβp])
  refine ⟨t, fun q i => (β i q, β i q • chartAt E (i : M) q), ?_, ?_, ?_⟩
  · exact continuous_pi fun i => (hβ _).prod_mk (hβs _)
  · intro p hp q _ h
    obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 (ht hp)
    have h' := congrFun h ⟨i, hit⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    have hip : β i p ≠ 0 := ne_of_gt hi
    rw [← h1] at h2
    exact (chartAt E i).injOn (hβsrc i p hip) (hβsrc i q (h1 ▸ hip))
      (smul_right_injective E hip h2)
  · intro G _ _ V g hV hg
    exact contDiffOn_pi.2 fun i => hsm i G V g hV hg

end Embedding

set_option maxHeartbeats 1600000 in
-- one long argument: the reparametrization, the compactness and the limit
/-- Zalcman–Brody reparametrization. -/
theorem zalcman_reparametrization :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (f : ℕ → ℂ → M) (K : Set M), IsCompact K →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f k) (ball (0 : ℂ) 4)) →
    (∀ k, ∀ w ∈ ball (0 : ℂ) 4, f k w ∈ K) →
    ∀ (x y : ℕ → ℂ) (z z' : M), (∀ k, ‖x k‖ ≤ 2) → Tendsto (fun k => y k - x k) atTop (𝓝 0) →
      z ≠ z' → Tendsto (fun k => f k (x k)) atTop (𝓝 z) →
      Tendsto (fun k => f k (y k)) atTop (𝓝 z') →
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℂ) (w₀ : ℂ) (ρ : ℕ → ℝ) (h : ℂ → M),
      StrictMono φ ∧ ‖w₀‖ ≤ 2 ∧ Tendsto w atTop (𝓝 w₀) ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h ∧ (∃ ζ₁ ζ₂, h ζ₁ ≠ h ζ₂) ∧
      ∀ (ζ : ℂ) (ζs : ℕ → ℂ), Tendsto ζs atTop (𝓝 ζ) →
        Tendsto (fun k => f (φ k) (w k + (ρ k : ℂ) * ζs k)) atTop (𝓝 (h ζ)) := by
  intro E _ _ _ M _ _ _ _ f K hK hf hfK x y z z' hx hxy hzz htz htz'
  classical
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨t, F, hFc, hFinj, hFsm⟩ := exists_embedding (E := E) hK
  have hxb : ∀ k, x k ∈ ball (0 : ℂ) 4 := fun k =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt (hx k) (by norm_num))
  have hzK : z ∈ K := hK.isClosed.mem_of_tendsto htz (.of_forall fun k => hfK k _ (hxb k))
  have hδ : Tendsto (fun k => ‖y k - x k‖) atTop (𝓝 0) := by simpa using hxy.norm
  have hyb : ∀ᶠ k in atTop, y k ∈ ball (0 : ℂ) 4 := by
    filter_upwards [hδ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with k hk
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' (y k) (x k)
    linarith [hx k]
  have hz'K : z' ∈ K := hK.isClosed.mem_of_tendsto htz' (hyb.mono fun k hk => hfK k _ hk)
  have hFz : 0 < ‖F z' - F z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hzz (hFinj hzK hz'K h.symm))
  obtain ⟨c, hc⟩ : ∃ c, c = ‖F z' - F z‖ / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact half_pos hFz
  have hbig : ∀ᶠ k in atTop, c < ‖F (f k (y k)) - F (f k (x k))‖ := by
    have : Tendsto (fun k => ‖F (f k (y k)) - F (f k (x k))‖) atTop (𝓝 ‖F z' - F z‖) :=
      (((hFc.tendsto z').comp htz').sub ((hFc.tendsto z).comp htz)).norm
    exact this.eventually_const_lt (by rw [hc]; exact half_lt_self hFz)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hbig.and (hδ.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)))
  let g : ℕ → ℂ → t → ℝ × E := fun k w => F (f (k + N) w)
  have hg : ∀ k, ContDiffOn ℝ 1 (g k) (ball 0 4) := fun k => hFsm ℂ _ _ isOpen_ball (hf _)
  have hgd : ∀ k, ∀ w ∈ ball (0 : ℂ) 4, DifferentiableAt ℝ (g k) w := fun k w hw =>
    ((hg k).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt le_rfl
  let σ : ℕ → ℂ → ℝ := fun k w => ‖fderiv ℝ (g k) w‖
  have hσ : ∀ k, ContinuousOn (σ k) (ball 0 4) := fun k =>
    ((hg k).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm
  have hN' : ∀ k, c < ‖g k (y (k + N)) - g k (x (k + N))‖ ∧ ‖y (k + N) - x (k + N)‖ < 1 / 4 :=
    fun k => hN (k + N) (Nat.le_add_left _ _)
  have hδ0 : ∀ k, 0 < ‖y (k + N) - x (k + N)‖ := by
    intro k
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have := (hN' k).1
    rw [h, sub_self, norm_zero] at this
    exact absurd this (not_lt.2 hc0.le)
  let r : ℕ → ℝ := fun k => √‖y (k + N) - x (k + N)‖
  have hr0 : ∀ k, 0 < r k := fun k => Real.sqrt_pos.2 (hδ0 k)
  have hr2 : ∀ k, r k ^ 2 = ‖y (k + N) - x (k + N)‖ := fun k => Real.sq_sqrt (norm_nonneg _)
  have hr12 : ∀ k, r k ≤ 1 / 2 := by
    intro k
    have := (hN' k).2
    nlinarith [hr0 k, hr2 k]
  have hsub : ∀ k, closedBall (x (k + N)) (r k) ⊆ ball 0 4 := by
    intro k w hw
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' w (x (k + N))
    linarith [hx (k + N), hr12 k]
  have hmax : ∀ k, ∃ w ∈ closedBall (x (k + N)) (r k), ∀ u ∈ closedBall (x (k + N)) (r k),
      (r k - ‖u - x (k + N)‖) * σ k u ≤ (r k - ‖w - x (k + N)‖) * σ k w := by
    intro k
    have hcont : ContinuousOn (fun u => (r k - ‖u - x (k + N)‖) * σ k u)
        (closedBall (x (k + N)) (r k)) :=
      (Continuous.continuousOn (by fun_prop)).mul ((hσ k).mono (hsub k))
    obtain ⟨w, hw, hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn
      (nonempty_closedBall.2 (hr0 k).le) hcont
    exact ⟨w, hw, fun u hu => hm hu⟩
  choose w hw hwmax using hmax
  let d : ℕ → ℝ := fun k => r k - ‖w k - x (k + N)‖
  let Mx : ℕ → ℝ := fun k => d k * σ k (w k)
  have hM : ∀ k, c / (2 * r k) < Mx k := by
    intro k
    have hδr : ‖y (k + N) - x (k + N)‖ ≤ r k / 2 := by
      have := (hN' k).2
      nlinarith [hr0 k, hr2 k, hr12 k]
    have hsub' : closedBall (x (k + N)) ‖y (k + N) - x (k + N)‖ ⊆ closedBall (x (k + N)) (r k) :=
      closedBall_subset_closedBall (hδr.trans (by linarith [hr0 k]))
    have hbd : ∀ u ∈ closedBall (x (k + N)) ‖y (k + N) - x (k + N)‖,
        ‖fderiv ℝ (g k) u‖ ≤ 2 * Mx k / r k := by
      intro u hu
      have h1 := hwmax k u (hsub' hu)
      rw [mem_closedBall_iff_norm] at hu
      rw [le_div_iff₀ (hr0 k)]
      have h2 : r k / 2 * σ k u ≤ Mx k :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h1
      change σ k u * r k ≤ 2 * Mx k
      linarith
    have h3 := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => hgd k u (hsub k (hsub' hu))) hbd
      (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl :
        y (k + N) ∈ closedBall (x (k + N)) ‖y (k + N) - x (k + N)‖)
    have h4 := (hN' k).1.trans_le h3
    rw [← hr2 k] at h4
    have h5 : 2 * Mx k / r k * r k ^ 2 = Mx k * (2 * r k) := by
      have := (hr0 k).ne'
      field_simp
      ring
    rw [h5] at h4
    rwa [div_lt_iff₀ (by linarith [hr0 k])]
  have hMpos : ∀ k, 0 < Mx k := fun k => (div_pos hc0 (by linarith [hr0 k])).trans (hM k)
  have hdnn : ∀ k, 0 ≤ d k := fun k => by
    have := mem_closedBall_iff_norm.1 (hw k)
    exact sub_nonneg.2 this
  have hσpos : ∀ k, 0 < σ k (w k) := fun k =>
    lt_of_not_ge fun h => absurd (hMpos k) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hdnn k) h))
  have hd0 : ∀ k, 0 < d k := fun k =>
    lt_of_not_ge fun h => absurd (hMpos k)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
  let ρ : ℕ → ℝ := fun k => 1 / σ k (w k)
  have hρ0 : ∀ k, 0 < ρ k := fun k => one_div_pos.2 (hσpos k)
  have hρle : ∀ k, ρ k ≤ 2 / c * ‖y (k + N) - x (k + N)‖ := by
    intro k
    rw [← hr2 k]
    have h1 : c < Mx k * (2 * r k) := (div_lt_iff₀ (by linarith [hr0 k])).1 (hM k)
    have h2 : Mx k ≤ r k * σ k (w k) := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      change r k - ‖w k - x (k + N)‖ ≤ r k
      linarith [norm_nonneg (w k - x (k + N))]
    have h3 : c < σ k (w k) * (2 * r k ^ 2) :=
      calc c < Mx k * (2 * r k) := h1
        _ ≤ r k * σ k (w k) * (2 * r k) := mul_le_mul_of_nonneg_right h2 (by linarith [hr0 k])
        _ = σ k (w k) * (2 * r k ^ 2) := by ring
    change 1 / σ k (w k) ≤ 2 / c * r k ^ 2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hσpos k) hc0, one_mul]
    linarith
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (hρ0 k).le) hρle ?_
    simpa using (hδ.comp (tendsto_add_atTop_nat N)).const_mul (2 / c)
  have hr : Tendsto r atTop (𝓝 0) := by
    have := (hδ.comp (tendsto_add_atTop_nat N)).sqrt
    rwa [Real.sqrt_zero] at this
  have hMbig : ∀ R : ℝ, ∀ᶠ k in atTop, 2 * R ≤ Mx k := by
    intro R
    have h1 : Tendsto (fun k => 2 * R * (2 * r k)) atTop (𝓝 0) := by
      simpa using (hr.const_mul 2).const_mul (2 * R)
    filter_upwards [h1.eventually_lt_const hc0] with k hk
    refine le_of_lt ((?_ : 2 * R < c / (2 * r k)).trans (hM k))
    rwa [lt_div_iff₀ (by linarith [hr0 k])]
  have hlip : ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
      (∀ ζ : ℂ, ‖ζ‖ ≤ R → w k + (ρ k : ℂ) * ζ ∈ ball (0 : ℂ) 4) ∧
      ∀ ζ ζ' : ℂ, ‖ζ‖ ≤ R → ‖ζ'‖ ≤ R →
        ‖g k (w k + (ρ k : ℂ) * ζ') - g k (w k + (ρ k : ℂ) * ζ)‖ ≤ 2 * ‖ζ' - ζ‖ := by
    intro R _
    filter_upwards [hMbig R] with k hk
    have hρR : ρ k * R ≤ d k / 2 := by
      have h1 : ρ k * Mx k = d k := by
        change 1 / σ k (w k) * (d k * σ k (w k)) = d k
        calc 1 / σ k (w k) * (d k * σ k (w k)) = d k * (σ k (w k) * (1 / σ k (w k))) := by ring
          _ = d k := by rw [mul_one_div_cancel (hσpos k).ne', mul_one]
      have h2 := mul_le_mul_of_nonneg_left hk (hρ0 k).le
      rw [h1] at h2
      refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (le_trans (le_of_eq ?_) h2)
      ring
    have hdk : d k = r k - ‖w k - x (k + N)‖ := rfl
    have hmem : ∀ u ∈ closedBall (w k) (ρ k * R),
        u ∈ closedBall (x (k + N)) (r k) ∧ ‖fderiv ℝ (g k) u‖ ≤ 2 / ρ k := by
      intro u hu
      rw [mem_closedBall_iff_norm] at hu
      have h1 : ‖u - x (k + N)‖ ≤ ‖w k - x (k + N)‖ + d k / 2 := by
        have := norm_sub_le_norm_sub_add_norm_sub u (w k) (x (k + N))
        linarith
      have hum : u ∈ closedBall (x (k + N)) (r k) := by
        rw [mem_closedBall_iff_norm]; linarith [hd0 k]
      refine ⟨hum, ?_⟩
      have h2 : d k / 2 * σ k u ≤ Mx k :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hwmax k u hum)
      change σ k u ≤ 2 / ρ k
      have h4 : 2 / ρ k = 2 * σ k (w k) := by
        change 2 / (1 / σ k (w k)) = 2 * σ k (w k)
        rw [div_div_eq_mul_div, div_one]
      rw [h4]
      have h5 : d k / 2 * σ k u ≤ d k / 2 * (2 * σ k (w k)) := by
        have : Mx k = d k / 2 * (2 * σ k (w k)) := by
          change d k * σ k (w k) = _
          ring
        rw [← this]; exact h2
      exact le_of_mul_le_mul_left h5 (half_pos (hd0 k))
    have haff : ∀ ζ : ℂ, ‖ζ‖ ≤ R → w k + (ρ k : ℂ) * ζ ∈ closedBall (w k) (ρ k * R) := by
      intro ζ hζ
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hρ0 k).le]
      exact mul_le_mul_of_nonneg_left hζ (hρ0 k).le
    refine ⟨fun ζ hζ => hsub k (hmem _ (haff ζ hζ)).1, fun ζ ζ' hζ hζ' => ?_⟩
    have h := (convex_closedBall (w k) (ρ k * R)).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => hgd k u (hsub k (hmem u hu).1)) (fun u hu => (hmem u hu).2)
      (haff ζ hζ) (haff ζ' hζ')
    refine h.trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ0 k).le, ← mul_assoc, div_mul_cancel₀ _ (hρ0 k).ne']
  have hwx : Tendsto (fun k => w k - x (k + N)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => mem_closedBall_iff_norm.1 (hw k)) hr
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℂ, DenseRange q :=
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  let V : ℕ → ℕ → t → ℝ × E := fun k n =>
    if w k + (ρ k : ℂ) * q n ∈ ball (0 : ℂ) 4 then g k (w k + (ρ k : ℂ) * q n) else F z
  have hV : ∀ k, (x (k + N), V k) ∈ closedBall (0 : ℂ) 2 ×ˢ Set.pi univ (fun _ : ℕ => F '' K) := by
    intro k
    refine ⟨mem_closedBall_zero_iff.2 (hx _), fun n _ => ?_⟩
    by_cases h : w k + (ρ k : ℂ) * q n ∈ ball (0 : ℂ) 4
    · have h1 : V k n = g k (w k + (ρ k : ℂ) * q n) := if_pos h
      change V k n ∈ F '' K
      rw [h1]
      exact mem_image_of_mem F (hfK _ _ h)
    · have h1 : V k n = F z := if_neg h
      change V k n ∈ F '' K
      rw [h1]
      exact mem_image_of_mem F hzK
  obtain ⟨⟨w₀, V₀⟩, ⟨hw₀, -⟩, ψ, hψ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℂ) 2).prod
      (isCompact_univ_pi fun _ : ℕ => hK.image hFc)).tendsto_subseq hV
  have hxlim : Tendsto (fun k => x (ψ k + N)) atTop (𝓝 w₀) := (continuous_fst.tendsto _).comp hlim
  have hVlim : ∀ n, Tendsto (fun k => V (ψ k) n) atTop (𝓝 (V₀ n)) := fun n =>
    tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim) n
  have hcauchy : ∀ ζ : ℂ, ∃ L,
      Tendsto (fun k => g (ψ k) (w (ψ k) + (ρ (ψ k) : ℂ) * ζ)) atTop (𝓝 L) := by
    intro ζ
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hq.exists_dist_lt ζ
      (show 0 < min 1 (ε / 8) from lt_min one_pos (by linarith))
    have hn1 : ‖ζ - q n‖ < 1 := by
      rw [← dist_eq_norm]; exact hn.trans_le (min_le_left _ _)
    have hn2 : ‖ζ - q n‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact hn.trans_le (min_le_right _ _)
    have hqR : ‖q n‖ ≤ ‖ζ‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (q n) ζ
      rw [norm_sub_rev] at this
      linarith
    have hclose : ∀ᶠ k in atTop,
        dist (g (ψ k) (w (ψ k) + (ρ (ψ k) : ℂ) * ζ)) (V (ψ k) n) ≤ ε / 4 := by
      filter_upwards [hψ.tendsto_atTop.eventually (hlip (‖ζ‖ + 1) (by positivity))] with k hk
      have h1 := hk.2 (q n) ζ hqR (by linarith)
      have h2 : V (ψ k) n = g (ψ k) (w (ψ k) + (ρ (ψ k) : ℂ) * q n) := if_pos (hk.1 _ hqR)
      rw [h2, dist_eq_norm]
      exact h1.trans (by linarith)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 (hVlim n).cauchySeq (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hclose
    refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
    have h1 := hN₂ i (le_trans (le_max_right _ _) hi)
    have h2 := hN₂ j (le_trans (le_max_right _ _) hj)
    have h3 := hN₁ i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
    rw [dist_comm] at h2
    exact (dist_triangle4 _ (V (ψ i) n) (V (ψ j) n) _).trans_lt (by linarith)
  choose H hH using hcauchy
  have hnear : ∀ ζ : ℂ, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 ζ, ‖p.2‖ ≤ ‖ζ‖ + 1 ∧
      ((∀ u : ℂ, ‖u‖ ≤ ‖ζ‖ + 1 → w (ψ p.1) + (ρ (ψ p.1) : ℂ) * u ∈ ball (0 : ℂ) 4) ∧
      ∀ u u' : ℂ, ‖u‖ ≤ ‖ζ‖ + 1 → ‖u'‖ ≤ ‖ζ‖ + 1 →
        ‖g (ψ p.1) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * u') -
          g (ψ p.1) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * u)‖ ≤ 2 * ‖u' - u‖) := by
    intro ζ
    have h2 : ∀ᶠ u in 𝓝 ζ, ‖u‖ ≤ ‖ζ‖ + 1 :=
      (continuous_norm.tendsto ζ).eventually_le_const (lt_add_one _)
    exact (tendsto_snd.eventually h2).and
      (tendsto_fst.eventually (hψ.tendsto_atTop.eventually (hlip (‖ζ‖ + 1) (by positivity))))
  have hjoint : ∀ ζ, Tendsto (fun p : ℕ × ℂ => g (ψ p.1) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * p.2))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (H ζ)) := by
    intro ζ
    have h1 : Tendsto (fun p : ℕ × ℂ => g (ψ p.1) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * ζ))
        (atTop ×ˢ 𝓝 ζ) (𝓝 (H ζ)) := (hH ζ).comp tendsto_fst
    refine h1.congr_dist ?_
    refine squeeze_zero' (g := fun p : ℕ × ℂ => 2 * ‖p.2 - ζ‖)
      (.of_forall fun _ => dist_nonneg) ?_ ?_
    · filter_upwards [hnear ζ] with p hp
      rw [dist_eq_norm, norm_sub_rev]
      exact hp.2.2 ζ p.2 (by linarith) hp.1
    · have : Tendsto (fun p : ℕ × ℂ => 2 * ‖p.2 - ζ‖) (atTop ×ˢ 𝓝 ζ) (𝓝 (2 * ‖ζ - ζ‖)) :=
        ((tendsto_snd.sub_const ζ).norm).const_mul 2
      simpa using this
  have hHmem : ∀ ζ, H ζ ∈ F '' K := by
    intro ζ
    refine (hK.image hFc).isClosed.mem_of_tendsto (hH ζ) ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hlip ‖ζ‖ (norm_nonneg _))] with k hk
    exact mem_image_of_mem F (hfK _ _ (hk.1 ζ le_rfl))
  choose h hhK hhF using hHmem
  have htoM : ∀ {α : Type} (l : Filter α) (p : α → M) (a : M), a ∈ K → (∀ᶠ i in l, p i ∈ K) →
      Tendsto (fun i => F (p i)) l (𝓝 (F a)) → Tendsto p l (𝓝 a) := by
    intro α l p a ha hp hF
    refine hK.le_nhds_of_unique_clusterPt (mem_map.2 hp) fun b hb hcl => hFinj hb ha ?_
    have h1 : ClusterPt (F b) (𝓝 (F a)) := hcl.map hFc.continuousAt (tendsto_map'_iff.2 hF)
    exact eq_of_nhds_neBot h1
  have hconv : ∀ ζ, Tendsto
      (fun p : ℕ × ℂ => f (ψ p.1 + N) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * p.2))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (h ζ)) := by
    intro ζ
    refine htoM _ _ _ (hhK ζ) ?_ ?_
    · filter_upwards [hnear ζ] with p hp
      exact hfK _ _ (hp.2.1 p.2 hp.1)
    · rw [hhF]; exact hjoint ζ
  have hHlip : ∀ ζ ζ', ‖H ζ' - H ζ‖ ≤ 2 * ‖ζ' - ζ‖ := by
    intro ζ ζ'
    refine le_of_tendsto ((hH ζ').sub (hH ζ)).norm ?_
    filter_upwards [hψ.tendsto_atTop.eventually
      (hlip (max ‖ζ‖ ‖ζ'‖) (le_max_of_le_left (norm_nonneg _)))] with k hk
    exact hk.2 ζ ζ' (le_max_left _ _) (le_max_right _ _)
  have hhc : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro ζ
    refine htoM _ _ _ (hhK ζ) (.of_forall hhK) ?_
    simp only [hhF]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ζ' => hHlip ζ ζ') ?_
    have : Tendsto (fun ζ' => 2 * ‖ζ' - ζ‖) (𝓝 ζ) (𝓝 (2 * ‖ζ - ζ‖)) :=
      ((tendsto_id.sub_const ζ).norm).const_mul 2
    simpa using this
  have hchart : ∀ ζ₀ : ℂ, ∃ s > 0, (∀ u ∈ ball ζ₀ s, h u ∈ (chartAt E (h ζ₀)).source) ∧
      (∀ᶠ k in atTop, DifferentiableOn ℂ
          (fun u => chartAt E (h ζ₀) (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u))) (ball ζ₀ s) ∧
        ∀ u ∈ ball ζ₀ s,
          f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u) ∈ (chartAt E (h ζ₀)).source) ∧
      TendstoLocallyUniformlyOn
        (fun k u => chartAt E (h ζ₀) (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u)))
        (fun u => chartAt E (h ζ₀) (h u)) atTop (ball ζ₀ s) := by
    intro ζ₀
    have hsrc : h ⁻¹' (chartAt E (h ζ₀)).source ∈ 𝓝 ζ₀ :=
      hhc.continuousAt ((chartAt E (h ζ₀)).open_source.mem_nhds (mem_chart_source E _))
    obtain ⟨s, hs, hss⟩ := nhds_basis_closedBall.mem_iff.1 hsrc
    refine ⟨s, hs, fun u hu => hss (ball_subset_closedBall hu), ?_, ?_⟩
    · have hU : {p : ℕ × ℂ | f (ψ p.1 + N) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * p.2) ∈
          (chartAt E (h ζ₀)).source} ∈ atTop ×ˢ 𝓝ˢ (closedBall ζ₀ s) :=
        (isCompact_closedBall ζ₀ s).mem_prod_nhdsSet_of_forall fun u hu =>
          (hconv u) ((chartAt E (h ζ₀)).open_source.mem_nhds (hss hu))
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hU
      filter_upwards [hA, hψ.tendsto_atTop.eventually (hlip (‖ζ₀‖ + s) (by positivity))]
        with k hkA hk
      have hmem : ∀ u ∈ ball ζ₀ s,
          f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u) ∈ (chartAt E (h ζ₀)).source := fun u hu =>
        hAB (mk_mem_prod hkA (subset_of_mem_nhdsSet hB (ball_subset_closedBall hu)))
      refine ⟨?_, hmem⟩
      have haff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun u : ℂ => w (ψ k) + (ρ (ψ k) : ℂ) * u) (ball ζ₀ s) :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
      have hin : MapsTo (fun u : ℂ => w (ψ k) + (ρ (ψ k) : ℂ) * u) (ball ζ₀ s) (ball 0 4) := by
        intro u hu
        refine hk.1 u ?_
        have h1 := norm_le_norm_add_norm_sub' u ζ₀
        rw [mem_ball_iff_norm] at hu
        linarith
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
          (fun u => chartAt E (h ζ₀) (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u))) (ball ζ₀ s) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, E)) (n := ω) (x := h ζ₀)).comp ((hf _).comp haff hin) hmem
      exact h1.contDiffOn.differentiableOn le_top
    · rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro u hu
      rw [isOpen_ball.nhdsWithin_eq hu]
      have huU : h u ∈ (chartAt E (h ζ₀)).source := hss (ball_subset_closedBall hu)
      have h1 : Tendsto (fun p : ℕ × ℂ => chartAt E (h ζ₀) (h p.2)) (atTop ×ˢ 𝓝 u)
          (𝓝 (chartAt E (h ζ₀) (h u))) :=
        (((chartAt E (h ζ₀)).continuousAt huU).tendsto.comp (hhc.tendsto u)).comp tendsto_snd
      have h2 : Tendsto (fun p : ℕ × ℂ => chartAt E (h ζ₀)
          (f (ψ p.1 + N) (w (ψ p.1) + (ρ (ψ p.1) : ℂ) * p.2))) (atTop ×ˢ 𝓝 u)
          (𝓝 (chartAt E (h ζ₀) (h u))) :=
        ((chartAt E (h ζ₀)).continuousAt huU).tendsto.comp (hconv u)
      exact (h1.prod_mk_nhds h2).mono_right (nhds_le_uniformity _)
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h := by
    intro ζ₀
    obtain ⟨s, hs, hsrc, hev, hlu⟩ := hchart ζ₀
    have hd : DifferentiableOn ℂ (fun u => chartAt E (h ζ₀) (h u)) (ball ζ₀ s) :=
      hlu.differentiableOn (hev.mono fun k hk => hk.1) isOpen_ball
    have hcd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (fun u => chartAt E (h ζ₀) (h u)) ζ₀ :=
      ((hd.analyticOnNhd isOpen_ball) ζ₀ (mem_ball_self hs)).contDiffAt.contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E (h ζ₀)).symm (chartAt E (h ζ₀) (h ζ₀)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ω) (x := h ζ₀)).contMDiffAt
        ((chartAt E (h ζ₀)).open_target.mem_nhds
          ((chartAt E (h ζ₀)).map_source (mem_chart_source E _)))
    refine (h1.comp ζ₀ hcd).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds ζ₀ hs] with u hu
    exact ((chartAt E (h ζ₀)).left_inv (hsrc u hu)).symm
  have hnc : ∃ ζ₁ ζ₂, h ζ₁ ≠ h ζ₂ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨s, hs, _, hev, hlu⟩ := hchart 0
    obtain ⟨e, he⟩ : ∃ e, e = chartAt E (h 0) := ⟨_, rfl⟩
    rw [← he] at hev hlu
    have h0s : h 0 ∈ e.source := by rw [he]; exact mem_chart_source E _
    have hderiv0 : deriv (fun u => e (h u)) 0 = 0 := by
      have : (fun u => e (h u)) = fun _ => e (h 0) := funext fun u => by rw [hcon u 0]
      rw [this, deriv_const]
    have hderiv := (hlu.deriv (hev.mono fun k hk => hk.1) isOpen_ball).tendsto_at (mem_ball_self hs)
    rw [hderiv0] at hderiv
    have hΦ : ContDiffOn ℝ 1 (fun v => F (e.symm v)) e.target := by
      refine hFsm E _ _ e.open_target ?_
      rw [he]
      exact contMDiffOn_chart_symm
    have hG0 : Tendsto (fun k => e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * 0))) atTop
        (𝓝 (e (h 0))) := hlu.tendsto_at (mem_ball_self hs)
    have h0t : e (h 0) ∈ e.target := e.map_source h0s
    obtain ⟨C, hC⟩ : ∃ C, C = ‖fderiv ℝ (fun v => F (e.symm v)) (e (h 0))‖ + 1 := ⟨_, rfl⟩
    have hCb : ∀ᶠ k in atTop, ‖fderiv ℝ (fun v => F (e.symm v))
        (e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * 0)))‖ ≤ C := by
      have h1 : ContinuousAt (fderiv ℝ (fun v => F (e.symm v))) (e (h 0)) :=
        (hΦ.continuousOn_fderiv_of_isOpen e.open_target le_rfl).continuousAt
          (e.open_target.mem_nhds h0t)
      refine (h1.norm.tendsto.comp hG0).eventually_le_const ?_
      rw [hC]; exact lt_add_one _
    have hlow : ∀ᶠ k in atTop,
        1 ≤ C * ‖deriv (fun u => e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u))) 0‖ := by
      filter_upwards [hCb, hev] with k hk1 hk2
      obtain ⟨Gk, hGk⟩ : ∃ Gk : ℂ → E,
          Gk = fun u => e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u)) := ⟨_, rfl⟩
      have hGk0 : Gk 0 = e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * 0)) := by rw [hGk]
      rw [← hGk] at hk2 ⊢
      rw [← hGk0] at hk1
      have hGd : DifferentiableAt ℂ Gk 0 := hk2.1.differentiableAt (ball_mem_nhds _ hs)
      have hGR : HasFDerivAt Gk ((fderiv ℂ Gk 0).restrictScalars ℝ) 0 :=
        hGd.hasFDerivAt.restrictScalars ℝ
      have hGt : Gk 0 ∈ e.target := by
        rw [hGk0]; exact e.map_source (hk2.2 0 (mem_ball_self hs))
      have hΦd : DifferentiableAt ℝ (fun v => F (e.symm v)) (Gk 0) :=
        (hΦ.contDiffAt (e.open_target.mem_nhds hGt)).differentiableAt le_rfl
      have hcomp := hΦd.hasFDerivAt.comp (0 : ℂ) hGR
      have heq : (fun u => g (ψ k) (w (ψ k) + (ρ (ψ k) : ℂ) * u)) =ᶠ[𝓝 0]
          (fun v => F (e.symm v)) ∘ Gk := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hs] with u hu
        rw [Function.comp_apply, hGk]
        change F _ = F (e.symm (e _))
        rw [e.left_inv (hk2.2 u hu)]
      have h1 := hcomp.congr_of_eventuallyEq heq
      have haff : HasFDerivAt (fun u : ℂ => w (ψ k) + (ρ (ψ k) : ℂ) * u)
          (ρ (ψ k) • ContinuousLinearMap.id ℝ ℂ) 0 := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul (ρ (ψ k))).const_add (w (ψ k))
        simpa only [id_eq, Complex.real_smul] using this
      have hw0 : w (ψ k) + (ρ (ψ k) : ℂ) * 0 = w (ψ k) := by rw [mul_zero, add_zero]
      have hout : HasFDerivAt (g (ψ k)) (fderiv ℝ (g (ψ k)) (w (ψ k)))
          (w (ψ k) + (ρ (ψ k) : ℂ) * 0) := by
        rw [hw0]
        exact (hgd _ _ (hsub _ (hw _))).hasFDerivAt
      have h2 := hout.comp (0 : ℂ) haff
      have h3 := h2.unique h1
      have h4 : ‖(fderiv ℝ (g (ψ k)) (w (ψ k))).comp
          (ρ (ψ k) • ContinuousLinearMap.id ℝ ℂ)‖ = 1 := by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
        refine (norm_smul (ρ (ψ k)) (fderiv ℝ (g (ψ k)) (w (ψ k)))).trans ?_
        rw [Real.norm_of_nonneg (hρ0 _).le]
        change 1 / σ (ψ k) (w (ψ k)) * σ (ψ k) (w (ψ k)) = 1
        exact one_div_mul_cancel (hσpos _).ne'
      rw [h3] at h4
      rw [← h4]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_restrictScalars, ← deriv_fderiv,
        ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul]
      exact mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
    have hlim0 : Tendsto
        (fun k => C * ‖deriv (fun u => e (f (ψ k + N) (w (ψ k) + (ρ (ψ k) : ℂ) * u))) 0‖)
        atTop (𝓝 (C * ‖(0 : E)‖)) := (hderiv.norm).const_mul C
    rw [norm_zero, mul_zero] at hlim0
    exact absurd (ge_of_tendsto hlim0 hlow) (by norm_num)
  refine ⟨fun k => ψ k + N, fun k => w (ψ k), w₀, fun k => ρ (ψ k), h, ?_,
    mem_closedBall_zero_iff.1 hw₀, ?_, fun k => hρ0 _, hρlim.comp hψ.tendsto_atTop, hhol, hnc, ?_⟩
  · exact fun a b hab => Nat.add_lt_add_right (hψ hab) N
  · have := (hwx.comp hψ.tendsto_atTop).add hxlim
    simpa [Function.comp] using this
  · intro ζ ζs hζs
    exact (hconv ζ).comp (tendsto_id.prod_mk hζs)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman
