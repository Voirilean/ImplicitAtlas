import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleSingle

/-!
# Single-Chart Bubbling Step for Floer Activity (Smooth Points and Smoothing Nodes)

Adapts `GW.GromovBubbling.NoLoss.Step.BubbleSingle` to `FloerMarkedSeq D x` and `floerActivityOn`
/ `chartActivityMeasure`:
1. `exists_bubble_single_chart`: unified single-chart bubbling theorem (handling both smooth discs
   `c_hole = 0` and smoothing-node annuli `c_hole k = ‖t_k‖ → 0`). Since genus-0 stable curves are
   automatically rigid (`Genus0DM.genus0_stable_rigid`), adding 3 marks directly produces a rigid
   `FloerMarkedSeq D x` with no auxiliary rigidification pass.
2. `exists_bubble_smooth`: instantiation when `y0 ∈ NodalSmooth P`.
3. `exists_bubble_smoothing_node`: instantiation when `y0 ∉ NodalSmooth P` and `∃ᶠ k, t_k ≠ 0`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleSingle

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore
  (node_chart_setup)
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleSingle
  (not_mem_smooth_of_node mark_mem_nodalSmooth exists_disjoint_orbit_nhds)
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

/-! ### Section 1: Unified single-chart bubbling theorem -/

set_option maxHeartbeats 800000 in
/-- **Unified single-chart bubbling theorem** for `FloerMarkedSeq`: given a rigid genus-0 patch `P`
around `y0` (over `q₀`) and injective holomorphic parametrizations
`Ψ k : D_k k → W ∩ NodalSmooth P ∩ fibre (b k)` (smooth discs `c_hole = 0` or smoothing-node
annuli `c_hole k = ‖t_k‖ → 0`), adding 3 well-separated marks at the minimal activity-capturing
scale produces `S'` with forgetful map `π` whose concentration over every `p` with `π p = q₀` is
at most `ENNReal.ofReal (m₀ / 2 + h / 8)` along every subsequence! -/
theorem exists_bubble_single_chart
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    {h : ℝ} (hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    {W : Set P.T} (hW : IsOpen W) (hy0W : y0 ∈ W)
    {τ : P.T → ℂ}
    (hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ) ω τ W)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    {c_hole : ℕ → ℝ} (hc_hole_nn : ∀ k, 0 ≤ c_hole k)
    {D_k : ℕ → Set ℂ} (hD_k_open : ∀ k, IsOpen (D_k k))
    (hD_k_ann : ∀ k, annulus (c_hole k) R₀ ⊆ D_k k)
    {Ψ : ℕ → ℂ → P.T}
    (hΨ_hol : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω (Ψ k) (D_k k))
    (hΨ_inj : ∀ k, Set.InjOn (Ψ k) (D_k k))
    (hΨ_prop : ∀ k, ∀ z ∈ D_k k,
      P.F.proj (Ψ k z) = b k ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ τ (Ψ k z) = z)
    (hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b k → y ∈ Ψ k '' D_k k)
    {σ_pre : ∀ k, ℂ → (S₀.rep (φ k)).1.2.tree.Preimage}
    (hσ_emb : ∀ k, Topology.IsOpenEmbedding (fun z : D_k k => σ_pre k z.1))
    (hσ_eq : ∀ k (V : Set ℂ), MeasurableSet V → V ⊆ D_k k →
      chartActivityMeasure (S₀.rep (φ k)).1.2 (D_k k) (σ_pre k) V =
        floerActivityOn σ (S₀.rep (φ k)).1.2.toData
          {p : (S₀.rep (φ k)).1.2.tree.Preimage | ∃ t ∈ V, (S₀.L (φ k)).point p = P.total (Ψ k t)})
    (h_tot : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ k)).1.2 (D_k k) (σ_pre k) Set.univ ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8))
    (h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) ≤
        chartActivityMeasure (S₀.rep (φ k)).1.2 (D_k k) (σ_pre k) (Metric.ball 0 ρ))
    (h_avoid_hole : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ k)).1.2 (D_k k) (σ_pre k)
        (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4)) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  set m₀ : ℝ := (concentration S₀ q₀).toReal with hm₀_def
  have hm₀_ge : h ≤ m₀ := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rwa [ENNReal.toReal_ofReal hh.le] at h1
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le hh hm₀_ge
  let μ : ℕ → Measure ℂ := fun k => chartActivityMeasure (S₀.rep (φ k)).1.2 (D_k k) (σ_pre k)
  -- Step 1: Extract minimal-radius activity-capturing discs for `k ≥ N₀`.
  have hbase_ev : ∀ᶠ k in atTop,
      μ k Set.univ ≤ ENNReal.ofReal (m₀ + h / 8) ∧
      ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 (R₀ / 4)) ∧
      μ k (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    filter_upwards [h_tot, h_near0 (R₀ / 4) (by positivity), h_avoid_hole] with k h1 h2 h3
    refine ⟨h1, (ENNReal.ofReal_le_ofReal (by linarith only [hm₀_ge, hh])).trans h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbase_ev
  have hdisc_ex : ∀ k : ℕ, ∃ (c_ctr : ℂ) (r_k : ℝ),
      k ≥ N₀ →
        c_ctr ∈ Metric.closedBall (0 : ℂ) (R₀ / 4) ∧
        0 < r_k ∧ r_k < R₀ / 2 ∧
        ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball c_ctr r_k) ∧
        (∀ c' ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
          μ k (Metric.ball c' ((7 / 8 : ℝ) * r_k)) < ENNReal.ofReal (m₀ / 2)) ∧
        (∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 ρ) →
          r_k < (9 / 8 : ℝ) * ρ) := by
    intro k
    by_cases hk : k ≥ N₀
    · obtain ⟨htot_k, hcap_k, _⟩ := hN₀ k hk
      have hfin_k : μ k Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_k
      obtain ⟨c_ctr, r_k, hc, hr1, hr2, hcap, hmin, hsmall⟩ :=
        exists_min_radius_disc hfin_k
          (chartActivityMeasure_singleton (S₀.rep (φ k)).1.2 (hD_k_open k) (hσ_emb k))
          hR₀_pos (by positivity) hcap_k
      exact ⟨c_ctr, r_k, fun _ => ⟨hc, hr1, hr2, hcap, hmin, hsmall⟩⟩
    · exact ⟨0, 1, fun h => absurd h hk⟩
  choose c_ctr r_k hdisc using hdisc_ex
  -- Step 2: `r_k ≤ R₀ / 40`, `‖c_ctr k‖ ≤ R₀ / 8`, and `20 * (c_hole k / R₀) < ‖c_ctr k‖ + r_k k`.
  have hr_small_ev : ∀ᶠ k in atTop, r_k k ≤ R₀ / 40 := by
    set ρ : ℝ := R₀ / 50 with hρ_def
    have hρ : 0 < ρ := by positivity
    filter_upwards [eventually_ge_atTop N₀, h_near0 ρ hρ] with k hk hcap_ρ
    have hcap_half : ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 ρ) :=
      (ENNReal.ofReal_le_ofReal (by linarith only [hm₀_ge, hh])).trans hcap_ρ
    have hlt := (hdisc k hk).2.2.2.2.2 ρ hρ hcap_half
    linarith only [hlt, hρ_def, hR₀_pos]
  have hc_small_ev : ∀ᶠ k in atTop, ‖c_ctr k‖ ≤ R₀ / 8 := by
    set ρ : ℝ := R₀ / 16 with hρ_def
    have hρ : 0 < ρ := by positivity
    filter_upwards [eventually_ge_atTop N₀, hr_small_ev, h_near0 ρ hρ] with k hk hr_le hcap_ρ
    obtain ⟨htot_k, _, _⟩ := hN₀ k hk
    have hcap_k := (hdisc k hk).2.2.2.1
    have hne_disj : ¬ Disjoint (Metric.ball (c_ctr k) (r_k k)) (Metric.ball (0 : ℂ) ρ) := by
      intro hdisj
      have hsum : μ k (Metric.ball (c_ctr k) (r_k k)) + μ k (Metric.ball (0 : ℂ) ρ) ≤
          ENNReal.ofReal (m₀ + h / 8) := by
        rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
        exact (measure_mono (Set.subset_univ _)).trans htot_k
      have hge : ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ - h / 8) ≤
          ENNReal.ofReal (m₀ + h / 8) :=
        (add_le_add hcap_k hcap_ρ).trans hsum
      rw [← ENNReal.ofReal_add (by positivity) (by linarith only [hm₀_ge, hh])] at hge
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hge
      linarith only [hreal, hm₀_ge, hh]
    rw [Set.not_disjoint_iff] at hne_disj
    obtain ⟨z, hz1, hz2⟩ := hne_disj
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
    rw [sub_zero] at hz2
    have htri : ‖c_ctr k‖ ≤ ‖z - c_ctr k‖ + ‖z‖ := by
      have h1 : c_ctr k = -(z - c_ctr k) + z := by ring
      calc ‖c_ctr k‖ = ‖-(z - c_ctr k) + z‖ := by conv_lhs => rw [h1]
        _ ≤ ‖-(z - c_ctr k)‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - c_ctr k‖ + ‖z‖ := by rw [norm_neg]
    linarith only [htri, hz1, hz2, hr_le, hρ_def, hR₀_pos]
  have hgap_ev : ∀ᶠ k in atTop, 20 * (c_hole k / R₀) < ‖c_ctr k‖ + r_k k := by
    filter_upwards [eventually_ge_atTop N₀] with k hk
    obtain ⟨_, _, havoid_k⟩ := hN₀ k hk
    have hcap_k := (hdisc k hk).2.2.2.1
    have hnot_sub : ¬ (Metric.ball (c_ctr k) (r_k k) ⊆
        Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))) := by
      intro hsub
      have hle : ENNReal.ofReal (m₀ / 2) ≤ ENNReal.ofReal (h / 4) :=
        hcap_k.trans ((measure_mono hsub).trans havoid_k)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      linarith only [hreal, hm₀_ge, hh]
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, hz1, hz2⟩ := hnot_sub
    rw [Metric.mem_ball, dist_eq_norm] at hz1
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz2
    have htri : ‖z‖ ≤ ‖z - c_ctr k‖ + ‖c_ctr k‖ := by
      simpa using norm_add_le (z - c_ctr k) (c_ctr k)
    have hnn : 0 ≤ c_hole k / R₀ := div_nonneg (hc_hole_nn k) hR₀_pos.le
    linarith only [htri, hz1, hz2, hnn]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Filter.inter_mem (eventually_ge_atTop N₀)
      (Filter.inter_mem hr_small_ev (Filter.inter_mem hc_small_ev hgap_ev)))
  -- Step 3: Shift by `N₁` and choose 3 well-separated marks avoiding existing marks and the hole.
  let sh : ℕ → ℕ := fun k => k + N₁
  have hsh_ge : ∀ k, N₁ ≤ sh k := fun k => Nat.le_add_left N₁ k
  let φ₁ : ℕ → ℕ := fun k => φ (sh k)
  have hφ₁ : StrictMono φ₁ := hφ.comp (strictMono_id.add_const N₁)
  have hα_ex : ∀ k, ∃ α : Fin 3 → ℂ,
      (∀ j, ‖α j‖ < 3 / 5) ∧
      (∀ j, c_hole (sh k) / R₀ < ‖c_ctr (sh k) + (r_k (sh k) : ℂ) * α j‖) ∧
      (∀ j, c_ctr (sh k) + (r_k (sh k) : ℂ) * α j ∉
        Finset.univ.image (fun i : Fin (2 + S₀.r) => τ (P.F.mark i (b (sh k))))) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (1 / 2 : ℝ) < ‖st (α j₁) - st (α j₂)‖) := by
    intro k
    have hk := hN₁ (sh k) (hsh_ge k)
    have hr_pos := (hdisc (sh k) hk.1).2.1
    exact exists_three_marks_avoiding (c_ctr (sh k)) hr_pos
      (div_nonneg (hc_hole_nn (sh k)) hR₀_pos.le) hk.2.2.2
      (Finset.univ.image (fun i : Fin (2 + S₀.r) => τ (P.F.mark i (b (sh k)))))
  choose α hα_norm hα_hole hα_notF hα_sep using hα_ex
  let z_m : ℕ → Fin 3 → ℂ := fun k j => c_ctr (sh k) + (r_k (sh k) : ℂ) * α k j
  have hz_m_mem : ∀ k j, z_m k j ∈ D_k (sh k) := by
    intro k j
    apply hD_k_ann (sh k)
    refine ⟨hα_hole k j, ?_⟩
    have hk := hN₁ (sh k) (hsh_ge k)
    have hr_pos := (hdisc (sh k) hk.1).2.1
    have htri : ‖z_m k j‖ ≤ ‖c_ctr (sh k)‖ + ‖(r_k (sh k) : ℂ) * α k j‖ := norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at htri
    have hr_le : r_k (sh k) ≤ R₀ / 40 := hk.2.1
    have hc_le : ‖c_ctr (sh k)‖ ≤ R₀ / 8 := hk.2.2.1
    nlinarith only [htri, hr_le, hc_le, hα_norm k j, hr_pos, hR₀_pos]
  let z_pt : ∀ k, Fin 3 → (S₀.L (φ₁ k)).presentation.marked.curve.C := fun k j =>
    (e (sh k)).hom ((P.realise (b (sh k))).symm
      ⟨Ψ (sh k) (z_m k j), (hΨ_prop (sh k) (z_m k j) (hz_m_mem k j)).1⟩)
  have hz_legal : ∀ k, GW.legalMarks (S₀.L (φ₁ k)).presentation.marked.curve.ν
      (Sum.elim (S₀.L (φ₁ k)).markedCurve.val.mark (z_pt k) ∘
        (finSumFinEquiv (m := 2 + S₀.r) (n := 3)).symm) := by
    intro k
    have hα_inj : Function.Injective (α k) := by
      intro j₁ j₂ heq
      by_contra hne
      have hsep := hα_sep k j₁ j₂ hne
      rw [heq, sub_self, norm_zero] at hsep
      linarith only [hsep]
    have hz_m_inj : Function.Injective (z_m k) := by
      intro j₁ j₂ heq
      have hk := hN₁ (sh k) (hsh_ge k)
      have hr_ne : (r_k (sh k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdisc (sh k) hk.1).2.1.ne'
      have h1 : (r_k (sh k) : ℂ) * α k j₁ = (r_k (sh k) : ℂ) * α k j₂ := add_left_cancel heq
      exact hα_inj (mul_left_cancel₀ hr_ne h1)
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ heq
      obtain ⟨u₁, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := 3)).surjective i₁
      obtain ⟨u₂, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := 3)).surjective i₂
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at heq
      rcases u₁ with p₁ | q₁ <;> rcases u₂ with p₂ | q₂
      · simp only [Sum.elim_inl] at heq
        exact congrArg (fun u => finSumFinEquiv (Sum.inl u))
          ((S₀.L (φ₁ k)).markedCurve.val.legal.1 heq)
      · simp only [Sum.elim_inl, Sum.elim_inr] at heq
        exfalso
        have hmark_eq : P.F.mark p₁ (b (sh k)) = Ψ (sh k) (z_m k q₂) := by
          have h1 : (P.obj (b (sh k))).val.mark p₁ =
              (P.realise (b (sh k))).symm ⟨Ψ (sh k) (z_m k q₂), (hΨ_prop (sh k) _ (hz_m_mem k q₂)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_mark p₁]
            exact heq
          have h2 := congrArg (fun u => (P.realise (b (sh k)) u).val) h1
          dsimp only at h2
          rw [(P.realise (b (sh k))).apply_symm_apply] at h2
          exact (P.mark (b (sh k)) p₁).symm.trans h2
        have hτ_eq : τ (P.F.mark p₁ (b (sh k))) = z_m k q₂ := by
          rw [hmark_eq]
          exact (hΨ_prop (sh k) (z_m k q₂) (hz_m_mem k q₂)).2.2.2
        exact hα_notF k q₂ (Finset.mem_image.mpr ⟨p₁, Finset.mem_univ p₁, hτ_eq⟩)
      · simp only [Sum.elim_inl, Sum.elim_inr] at heq
        exfalso
        have hmark_eq : P.F.mark p₂ (b (sh k)) = Ψ (sh k) (z_m k q₁) := by
          have h1 : (P.obj (b (sh k))).val.mark p₂ =
              (P.realise (b (sh k))).symm ⟨Ψ (sh k) (z_m k q₁), (hΨ_prop (sh k) _ (hz_m_mem k q₁)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_mark p₂]
            exact heq.symm
          have h2 := congrArg (fun u => (P.realise (b (sh k)) u).val) h1
          dsimp only at h2
          rw [(P.realise (b (sh k))).apply_symm_apply] at h2
          exact (P.mark (b (sh k)) p₂).symm.trans h2
        have hτ_eq : τ (P.F.mark p₂ (b (sh k))) = z_m k q₁ := by
          rw [hmark_eq]
          exact (hΨ_prop (sh k) (z_m k q₁) (hz_m_mem k q₁)).2.2.2
        exact hα_notF k q₁ (Finset.mem_image.mpr ⟨p₂, Finset.mem_univ p₂, hτ_eq⟩)
      · simp only [Sum.elim_inr] at heq
        have h1 := (P.realise (b (sh k))).symm.injective ((e (sh k)).hom.injective heq)
        have h2 := congrArg Subtype.val h1
        have h3 := hΨ_inj (sh k) (hz_m_mem k q₁) (hz_m_mem k q₂) h2
        exact congrArg (fun u => finSumFinEquiv (Sum.inr u)) (hz_m_inj h3)
    · intro i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2 + S₀.r) (n := 3)).surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases u with p | q
      · simpa using (S₀.L (φ₁ k)).markedCurve.val.legal.2 p
      · simp only [Sum.elim_inr]
        rintro ⟨w₁, w₂, hne, hw₁, hw₂⟩
        have hlift : ∀ w, (S₀.L (φ₁ k)).presentation.marked.curve.ν w = z_pt k q →
            (P.geom.norm (b (sh k))).ν (P.norm (b (sh k)) ((e (sh k)).lift.symm w)) =
              ⟨Ψ (sh k) (z_m k q), (hΨ_prop (sh k) _ (hz_m_mem k q)).1⟩ := by
          intro w hw
          rw [← P.descent]
          have h1 : (P.obj (b (sh k))).val.curve.ν ((e (sh k)).lift.symm w) =
              (P.realise (b (sh k))).symm
                ⟨Ψ (sh k) (z_m k q), (hΨ_prop (sh k) _ (hz_m_mem k q)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_ν, Diffeomorph.apply_symm_apply]
            exact hw
          rw [h1, (P.realise (b (sh k))).apply_symm_apply]
        have h1 := hlift w₁ hw₁
        have h2 := hlift w₂ hw₂
        have hsm : ((P.geom.norm (b (sh k))).ν (P.norm (b (sh k)) ((e (sh k)).lift.symm w₁))).val ∈
            NodalSmooth P := by
          rw [h1]; exact (hΨ_prop (sh k) (z_m k q) (hz_m_mem k q)).2.1
        have heq_n := (P.geom.norm (b (sh k))).unique_lift _ _ hsm (h1.trans h2.symm)
        exact hne ((e (sh k)).lift.symm.injective ((P.norm (b (sh k))).injective heq_n))
  -- Step 4: Extract convergent extended `FloerMarkedSeq` (automatically rigid in genus 0!).
  obtain ⟨θ, hθ, L', C_lim', hconv', π, hπ_cont, hL'_pres, hπ_u, hπ_p, hmark_new⟩ :=
    exists_extended_floerMarkedSeq hData S₀ 3 φ₁ z_pt hz_legal
  let φ_sub : ℕ → ℕ := fun k => φ₁ (θ k)
  have hφ_sub : StrictMono φ_sub := hφ₁.comp hθ
  let S' : FloerMarkedSeq D x :=
    { idx := fun k => S₀.idx (φ_sub k)
      mono := S₀.mono.comp hφ_sub
      rep := fun k => S₀.rep (φ_sub k)
      rep_eq := fun k => S₀.rep_eq (φ_sub k)
      r := S₀.r + 3
      r_pos := by have := S₀.r_pos; omega
      L := L'
      C_lim := C_lim'
      rigid := genus0_stable_rigid C_lim'
      conv := hconv' }
  let idx_m : Fin 3 → Fin (2 + S'.r) := fun j => ⟨2 + S₀.r + j.val, by dsimp [S']; omega⟩
  refine ⟨S', π, φ_sub, hφ_sub, fun _ => rfl, hπ_cont, hπ_p, ?_⟩
  -- Step 5: Bound `concentration (subSeq S' ψ hψ) p` for every subsequence `ψ` and `p` with `π p = q₀`.
  intro ψ hψ p hp_π
  let S'' : FloerMarkedSeq D x := subSeq S' ψ hψ
  by_cases hp0 : concentration S'' p = 0
  · rw [hp0]; exact zero_le _
  have hp_pos : 0 < concentration S'' p := pos_iff_ne_zero.mpr hp0
  obtain ⟨P', hP', hP'_top, b'0, y'_0, φ', hφ', b', _, hy'_fib, hy'_tot, hstab'0, hb', hstab'_b, ⟨e'⟩⟩ :=
    exists_rigid_patch_lift hData S'' hp_pos
  let seq : ℕ → ℕ := fun k => θ (ψ (φ' k))
  have hseq : StrictMono seq := (hθ.comp hψ).comp hφ'
  have hb_seq : Tendsto (fun k => b (sh (seq k))) atTop (𝓝 b0) :=
    hb.comp ((strictMono_id.add_const N₁).comp hseq).tendsto_atTop
  have hπ_p0 : π (P'.total y'_0) = P.total y0 := by rw [hy'_tot, hy0_tot, hp_π]
  have hpres_k : ∀ k, (S''.L (φ' k)).presentation = (S₀.L (φ (sh (seq k)))).presentation :=
    fun k => hL'_pres (ψ (φ' k))
  obtain ⟨O'_W, N_W, hO'_W_open, hy'_OW, hO'_W_maps⟩ :=
    eventually_maps_into_source_open (D := D) (rep := fun k => S₀.rep (φ (sh (seq k))))
      (L := fun k => S₀.L (φ (sh (seq k))))
      (L' := fun k => S''.L (φ' k))
      hpres_k hP_top hP'_top hy0_fib hstab0 hb_seq
      (fun k => e (sh (seq k))) e' π hπ_cont
      (fun k u => by
        have h := hπ_u (ψ (φ' k)) (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k)) u)
        have hgen : ∀ {P₁ P₂ : FloerCurvePresentation (S₀.rep (φ (sh (seq k)))).1.2.tree}
            (hP : P₁ = P₂) (v : P₁.marked.curve.C),
            (cast (congrArg (fun q => q.marked.curve.C) hP.symm)
              (cast (congrArg (fun q => q.marked.curve.C) hP) v)) = v := by
          rintro P₁ _ rfl _; rfl
        -- `hL'_pres` is `rfl` inside `L'`; simplify cast directly!
        have hcast_eq : ∀ (P₁ P₂ : FloerCurvePresentation (S₀.rep (φ (sh (seq k)))).1.2.tree)
            (h1 : P₁ = P₂) (v : P₁.marked.curve.C)
            (A₁ : FloerAuxMarks (S₀.rep (φ (sh (seq k)))).1.2.tree S'.r)
            (hA₁ : A₁.presentation = P₁) (hA₂ : A₁.presentation = P₂),
            π (intoUniversal A₁.markedCurve (cast (congrArg (fun q => q.marked.curve.C) hA₁.symm) v)) =
              π (intoUniversal A₁.markedCurve
                (cast (congrArg (fun q => q.marked.curve.C) hA₂.symm)
                  (cast (congrArg (fun q => q.marked.curve.C) h1) v))) := by
          rintro _ _ rfl _ _ rfl _; rfl
        have h1 := hcast_eq _ _ (hpres_k k) u (S''.L (φ' k)) rfl (hpres_k k)
        simpa only [cast_eq] using h1.trans h)
      hπ_p0 hW hy0W
  have hmark_pos : ∀ k (j : Fin 3),
      (P.realise (b (sh (seq k)))
        ((e (sh (seq k))).symm.hom
          (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))
            ((S''.L (φ' k)).markedCurve.val.mark (idx_m j))))).val =
      Ψ (sh (seq k)) (z_m (seq k) j) := by
    intro k j
    have hm := hmark_new (ψ (φ' k)) j
    change (P.realise (b (sh (seq k)))
      ((e (sh (seq k))).symm.hom
        (cast (congrArg (fun q => q.marked.curve.C) (hpres_k k))
          ((L' (ψ (φ' k))).markedCurve.val.mark (idx_m j))))).val = _
    rw [hm]
    simp only [cast_cast, cast_eq, seq, z_pt, MarkedCurve.Iso.symm, Equiv.symm_apply_apply,
      (P.realise (b (sh (seq k)))).apply_symm_apply]
  obtain ⟨B'_disj, hB'_disj_open, hb'0_disj, hB'_disj⟩ :=
    exists_disjoint_orbit_nhds P' hstab'0
  -- Case split on whether `y'_0` is smooth or nodal in `P'`.
  by_cases hy'_sm : y'_0 ∈ NodalSmooth P'
  · -- Case A: `y'_0 ∈ NodalSmooth P'`.
    obtain ⟨Φ', τ', W', B'0, r', hr'_pos, hW'_open, hy'_W', hB'0_open, hb'0_B'0,
      hτ'_hol, hτ'_0, hΦ'_cont, hΦ'_0, hΦ'_inv, hΦ'_prop⟩ :=
      exists_smooth_coords_holo P' y'_0 hy'_sm
    have hex_two : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
        P'.F.mark (idx_m j₁) b'0 ≠ y'_0 ∧ P'.F.mark (idx_m j₂) b'0 ≠ y'_0 := by
      have hinj_m : Function.Injective (fun j : Fin 3 => P'.F.mark (idx_m j) b'0) := by
        intro j₁ j₂ heq
        have h1 := P'.F.distinct b'0 heq
        have h2 : 2 + S₀.r + j₁.val = 2 + S₀.r + j₂.val := congrArg Fin.val h1
        exact Fin.ext (by omega)
      by_cases h0 : P'.F.mark (idx_m 0) b'0 = y'_0
      · exact ⟨1, 2, by decide, fun heq => absurd (hinj_m (heq.trans h0.symm)) (by decide),
          fun heq => absurd (hinj_m (heq.trans h0.symm)) (by decide)⟩
      · by_cases h1 : P'.F.mark (idx_m 1) b'0 = y'_0
        · exact ⟨0, 2, by decide, h0, fun heq => absurd (hinj_m (heq.trans h1.symm)) (by decide)⟩
        · exact ⟨0, 1, by decide, h0, h1⟩
    obtain ⟨j₁, j₂, hj_ne, hj₁_ne, hj₂_ne⟩ := hex_two
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    obtain ⟨U₁, V₁, hU₁, hV₁, hy'_U₁, hm₁_V₁, hUV₁⟩ := t2_separation hj₁_ne.symm
    obtain ⟨U₂, V₂, hU₂, hV₂, hy'_U₂, hm₂_V₂, hUV₂⟩ := t2_separation hj₂_ne.symm
    let U_good : Set P'.T := O'_W ∩ W' ∩ U₁ ∩ U₂
    have hU_good_open : IsOpen U_good := ((hO'_W_open.inter hW'_open).inter hU₁).inter hU₂
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨⟨hy'_OW, hy'_W'⟩, hy'_U₁⟩, hy'_U₂⟩
    have hpre_nhds : (fun q : P'.B × ℂ => Φ' q.1 q.2) ⁻¹' U_good ∈ 𝓝 (b'0, (0 : ℂ)) := by
      have hΦ'_cont' : ContinuousAt (fun q : P'.B × ℂ => Φ' q.1 q.2) (b'0, 0) := by
        rwa [hy'_fib] at hΦ'_cont
      have hΦ'_0' : Φ' b'0 0 = y'_0 := by rwa [hy'_fib] at hΦ'_0
      exact hΦ'_cont' (hU_good_open.mem_nhds (by show Φ' b'0 0 ∈ U_good; rwa [hΦ'_0']))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
    obtain ⟨B_sub, hB_sub_nhds, D_sub, hD_sub_nhds, hBD_sub⟩ := hpre_nhds
    obtain ⟨B_open, hB_open_sub, hB_open, hb'0_B⟩ := mem_nhds_iff.mp hB_sub_nhds
    obtain ⟨r₁', hr₁'_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hD_sub_nhds
    let r₁ : ℝ := min r' r₁'
    have hr₁ : 0 < r₁ := lt_min hr'_pos hr₁'_pos
    let B₁ : Set P'.B := B'_disj ∩ B'0 ∩ B_open ∩
      (P'.F.mark (idx_m j₁) ⁻¹' V₁) ∩ (P'.F.mark (idx_m j₂) ⁻¹' V₂)
    have hB₁_open : IsOpen B₁ :=
      (((hB'_disj_open.inter hB'0_open).inter hB_open).inter
        (hV₁.preimage (P'.F.mark_continuous _))).inter
        (hV₂.preimage (P'.F.mark_continuous _))
    have hb'0_B₁ : b'0 ∈ B₁ := ⟨⟨⟨⟨hb'0_disj, hy'_fib ▸ hb'0_B'0⟩, hb'0_B⟩, hm₁_V₁⟩, hm₂_V₂⟩
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr₁
    let O'_small : Set P'.T := {y' ∈ W' | P'.F.proj y' ∈ B₁ ∧ τ' y' ∈ Metric.ball (0 : ℂ) δ}
    have hO'_small_open : IsOpen O'_small := by
      have h1 : IsOpen (W' ∩ τ' ⁻¹' Metric.ball (0 : ℂ) δ) :=
        hτ'_hol.continuousOn.isOpen_inter_preimage hW'_open Metric.isOpen_ball
      have h2 : IsOpen ((W' ∩ τ' ⁻¹' Metric.ball (0 : ℂ) δ) ∩ P'.F.proj ⁻¹' B₁) :=
        h1.inter (hB₁_open.preimage P'.F.proj_continuous)
      convert h2 using 1
      ext y'; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_W', hy'_fib ▸ hb'0_B₁, by
      rw [hτ'_0]; exact Metric.mem_ball_self hδ_pos⟩
    refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small
      hφ' ?_
    filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁)] with k hk_NW hk_B₁
    have hk_N₁ := hN₁ (sh (seq k)) (hsh_ge (seq k))
    obtain ⟨htot_k, _, _⟩ := hN₀ (sh (seq k)) hk_N₁.1
    have hdisc_k := hdisc (sh (seq k)) hk_N₁.1
    have hΦ'_k := hΦ'_prop (b' k) hk_B₁.1.1.1.2
    have hr₁_sub_r' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r' :=
      Metric.ball_subset_ball (min_le_left r' r₁')
    have hr₁_sub_r₁' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₁' :=
      Metric.ball_subset_ball (min_le_right r' r₁')
    have hmaps_U : ∀ w ∈ Metric.ball (0 : ℂ) r₁, Φ' (b' k) w ∈ U_good := fun w hw =>
      hBD_sub (Set.mk_mem_prod (hB_open_sub hk_B₁.1.1.2) (hball_sub (hr₁_sub_r₁' hw)))
    have hmaps_src : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) r₁),
        fibreTransfer (hpres_k k) (e (sh (seq k))) (e' k) (Φ' (b' k) w) (hΦ'_k.1 w (hr₁_sub_r' hw)).1 ∈
          Ψ (sh (seq k)) '' D_k (sh (seq k)) := fun w hw =>
      hΨ_surj (sh (seq k)) _
        (hO'_W_maps k hk_NW (Φ' (b' k) w) (hmaps_U w hw).1.1.1 (hΦ'_k.1 w (hr₁_sub_r' hw)).1)
        (fibreTransfer_proj (hpres_k k) (e (sh (seq k))) (e' k) (Φ' (b' k) w) (hΦ'_k.1 w (hr₁_sub_r' hw)).1)
    obtain ⟨f_k, hf_diff, hf_inj, _, _, hf_omit, hf_act⟩ :=
      transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (sh (seq k))) (hstab'_b k)
        (e (sh (seq k))) (e' k) (hD_k_open (sh (seq k))) hτ_hol
        (hΨ_hol (sh (seq k))) (hΨ_inj (sh (seq k))) (hΨ_prop (sh (seq k)))
        (hσ_eq (sh (seq k)))
        Metric.isOpen_ball (hΦ'_k.2.1.mono hr₁_sub_r') (hΦ'_k.2.2.mono hr₁_sub_r')
        (fun w hw => ⟨(hΦ'_k.1 w (hr₁_sub_r' hw)).1, (hΦ'_k.1 w (hr₁_sub_r' hw)).2.1⟩)
        hmaps_src
    have homit₁ : z_m (seq k) j₁ ∉ f_k '' Metric.ball (0 : ℂ) r₁ :=
      hf_omit (idx_m j₁) (z_m (seq k) j₁) (hz_m_mem (seq k) j₁)
        (by rintro ⟨w, hw, heq⟩
            exact Set.disjoint_left.mp hUV₁ (hmaps_U w hw).1.2 (heq ▸ hk_B₁.1.2))
        (hmark_pos k j₁)
    have homit₂ : z_m (seq k) j₂ ∉ f_k '' Metric.ball (0 : ℂ) r₁ :=
      hf_omit (idx_m j₂) (z_m (seq k) j₂) (hz_m_mem (seq k) j₂)
        (by rintro ⟨w, hw, heq⟩
            exact Set.disjoint_left.mp hUV₂ (hmaps_U w hw).2 (heq ▸ hk_B₁.2))
        (hmark_pos k j₂)
    have hmu_le : μ (sh (seq k)) (f_k '' Metric.ball (0 : ℂ) δ) ≤
        ENNReal.ofReal (m₀ / 2 + h / 8) := by
      have h1 := mu_image_le_of_min_radius_disc hR₀_pos (by positivity : (0 : ℝ) < m₀ / 2)
        (by linarith only [hm₀_pos, hh] : m₀ / 2 ≤ m₀ + h / 8) htot_k hk_N₁.2.2.1 hdisc_k.2.1 hk_N₁.2.1
        hdisc_k.2.2.2.1 hdisc_k.2.2.2.2.1 (hα_sep (seq k) j₁ j₂ hj_ne)
        hδ_pos hδ_lt hη_small hf_diff hf_inj homit₁ homit₂
      refine h1.trans (max_le (ENNReal.ofReal_le_ofReal (by linarith only [hh]))
        (ENNReal.ofReal_le_ofReal (by linarith only [hh])))
    have hsub_set :
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | (S''.L (φ' k)).point w ∈ P'.total '' O'_small} ⊆
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | ∃ t ∈ Metric.ball (0 : ℂ) δ,
          (S''.L (φ' k)).point w = P'.total (Φ' (b' k) t)} := by
      rintro w ⟨y', hy'_s, htot_eq⟩
      have hproj_eq : P'.F.proj y' = b' k :=
        proj_eq_of_total_eq_intoUniversal (S''.L (φ' k)).markedCurve P' hP'_top hB'_disj
          hk_B₁.1.1.1.1 (e' k) hy'_s.2.1.1.1.1.1 htot_eq
      refine ⟨τ' y', hy'_s.2.2, ?_⟩
      rw [← htot_eq, ← hproj_eq, hΦ'_inv y' hy'_s.1]
    exact (floerActivityOn_mono _ hsub_set).trans ((hf_act _ Metric.isOpen_ball
      (Metric.ball_subset_ball hδ_lt.le)).le.trans hmu_le)
  · -- Case B: `y'_0 ∉ NodalSmooth P'`.
    have hsr' : stableRange 0 (2 + S'.r) := by unfold stableRange; have := S'.r_pos; omega
    obtain ⟨md', A', B', R'₀, hR'₀_pos, hy'_A', hA'_0, hA'B', hA'_hol, hA's_hol,
      hB'_hol, hB's_hol, hA'id, hA'ball, hB'ball⟩ :=
      node_chart_setup hsr' P' hP' y'_0 hy'_sm
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    have hsep_m : ∀ j : Fin 3, ∃ (U V : Set P'.T), IsOpen U ∧ IsOpen V ∧
        y'_0 ∈ U ∧ P'.F.mark (idx_m j) b'0 ∈ V ∧ Disjoint U V := fun j =>
      t2_separation (fun h => hy'_sm (h ▸ mark_mem_nodalSmooth P' b'0 (idx_m j)))
    choose U_m V_m hUm hVm hy'_Um hm_Vm hUVm using hsep_m
    let U_good : Set P'.T := O'_W ∩ A'.source ∩ (⋂ j : Fin 3, U_m j)
    have hU_good_open : IsOpen U_good :=
      (hO'_W_open.inter A'.open_source).inter (isOpen_iInter_of_finite hUm)
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨hy'_OW, hy'_A'⟩, Set.mem_iInter.mpr hy'_Um⟩
    have hpre_A' : IsOpen (A'.target ∩ A'.symm ⁻¹' U_good) :=
      A'.continuousOn_symm.isOpen_inter_preimage A'.open_target hU_good_open
    have h0_mem : (0 : ℂ × ℂ × (Fin md' → ℂ)) ∈ A'.target ∩ A'.symm ⁻¹' U_good := by
      refine ⟨hA'_0 ▸ A'.map_source hy'_A', ?_⟩
      show A'.symm 0 ∈ U_good
      rw [← hA'_0, A'.left_inv hy'_A']
      exact hy'_U_good
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.isOpen_iff.mp hpre_A' 0 h0_mem
    let r' : ℝ := min R'₀ (r_u / 2)
    have hr' : 0 < r' := lt_min hR'₀_pos (half_pos hr_u_pos)
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr'
    have hb'0_B' : b'0 ∈ B'.source := hy'_fib ▸ hA'B' hy'_A'
    have hB'0_eq : B' b'0 = 0 := by
      have h1 := hA'id y'_0 hy'_A'
      rw [hy'_fib, hA'_0] at h1
      simpa using h1
    let B₁ : Set P'.B := B'_disj ∩ (B'.source ∩
      B' ⁻¹' {p : ℂ × (Fin md' → ℂ) | ‖p.1‖ < δ * δ ∧ ‖p.2‖ < r'}) ∩
      (⋂ j : Fin 3, P'.F.mark (idx_m j) ⁻¹' V_m j)
    have hB₁_open : IsOpen B₁ := by
      have hopen_p : IsOpen {p : ℂ × (Fin md' → ℂ) | ‖p.1‖ < δ * δ ∧ ‖p.2‖ < r'} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
      exact (hB'_disj_open.inter (B'.continuousOn.isOpen_inter_preimage B'.open_source hopen_p)).inter
        (isOpen_iInter_of_finite fun j => (hVm j).preimage (P'.F.mark_continuous _))
    have hb'0_B₁ : b'0 ∈ B₁ := ⟨⟨hb'0_disj, hb'0_B', by
      show ‖(B' b'0).1‖ < δ * δ ∧ ‖(B' b'0).2‖ < r'
      rw [hB'0_eq]; exact ⟨by simp [mul_pos hδ_pos hδ_pos], by simp [hr']⟩⟩,
      Set.mem_iInter.mpr hm_Vm⟩
    let O'_small : Set P'.T := {y' ∈ A'.source |
      ‖(A' y').1‖ < δ ∧ ‖(A' y').2.1‖ < δ ∧ P'.F.proj y' ∈ B₁}
    have hO'_small_open : IsOpen O'_small := by
      have hopen_a : IsOpen {v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.1‖ < δ ∧ ‖v.2.1‖ < δ} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const)
      have h1 : IsOpen (A'.source ∩ A' ⁻¹' {v | ‖v.1‖ < δ ∧ ‖v.2.1‖ < δ}) :=
        A'.continuousOn.isOpen_inter_preimage A'.open_source hopen_a
      convert h1.inter (hB₁_open.preimage P'.F.proj_continuous) using 1
      ext y'; simp [O'_small, and_assoc, and_comm, and_left_comm]
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_A', by rw [hA'_0]; simpa using hδ_pos,
      by rw [hA'_0]; simpa using hδ_pos, hy'_fib ▸ hb'0_B₁⟩
    refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small
      hφ' ?_
    filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁)] with k hk_NW hk_B₁
    have hk_N₁ := hN₁ (sh (seq k)) (hsh_ge (seq k))
    obtain ⟨htot_k, _, _⟩ := hN₀ (sh (seq k)) hk_N₁.1
    have hdisc_k := hdisc (sh (seq k)) hk_N₁.1
    set t'_k : ℂ := (B' (b' k)).1
    set s'_k : Fin md' → ℂ := (B' (b' k)).2
    have hs'_small : ‖s'_k‖ < r' := hk_B₁.1.2.2.2
    have hA'_in_good : ∀ v : ℂ × ℂ × (Fin md' → ℂ),
        ‖v.1‖ < r' → ‖v.2.1‖ < r' → ‖v.2.2‖ < r' → v ∈ A'.target ∧ A'.symm v ∈ U_good := by
      intro v hv1 hv2 hv3
      have hv_ru : v ∈ Metric.ball (0 : ℂ × ℂ × (Fin md' → ℂ)) r_u := by
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
        rw [hnorm]
        have hr_le : r' ≤ r_u / 2 := min_le_right _ _
        exact max_lt (hv1.trans_le (by linarith only [hr_le, hr_u_pos]))
          (max_lt (hv2.trans_le (by linarith only [hr_le, hr_u_pos]))
            (hv3.trans_le (by linarith only [hr_le, hr_u_pos])))
      exact hr_u_sub hv_ru
    have ht'_ne : t'_k ≠ 0 := by
      intro ht0
      have hv0 := hA'_in_good (0, 0, s'_k) (by simpa using hr') (by simpa using hr') hs'_small
      set y'_nd : P'.T := A'.symm (0, 0, s'_k)
      have hnd_not_sm : y'_nd ∉ NodalSmooth P' :=
        not_mem_smooth_of_node A' B' hA'B' hA'id hv0.1
      have hnd_proj : P'.F.proj y'_nd = b' k := by
        apply B'.injOn (hA'B' (A'.map_target hv0.1)) hk_B₁.1.2.1
        rw [hA'id y'_nd (A'.map_target hv0.1), A'.right_inv hv0.1]
        exact Prod.ext (by simp only [mul_zero]; exact ht0.symm) rfl
      have hft_W : fibreTransfer (hpres_k k) (e (sh (seq k))) (e' k) y'_nd hnd_proj ∈ W :=
        hO'_W_maps k hk_NW y'_nd hv0.2.1.1 hnd_proj
      obtain ⟨z, hz, hΨz⟩ := hΨ_surj (sh (seq k)) _ hft_W (fibreTransfer_proj _ _ _ _ _)
      have hft_sm : fibreTransfer (hpres_k k) (e (sh (seq k))) (e' k) y'_nd hnd_proj ∈ NodalSmooth P := by
        rw [← hΨz]; exact (hΨ_prop (sh (seq k)) z hz).2.1
      exact hnd_not_sm ((fibreTransfer_mem_nodalSmooth_iff _ _ _ y'_nd hnd_proj).mp hft_sm)
    let Φ'_k : ℂ → P'.T := fun w => A'.symm (w, t'_k / w, s'_k)
    have hΦ'_in_good : ∀ w ∈ annulus ‖t'_k‖ r',
        (w, t'_k / w, s'_k) ∈ A'.target ∧ Φ'_k w ∈ U_good := by
      intro w hw
      have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1
      have hdiv_lt : ‖t'_k / w‖ < r' := by
        rw [norm_div, div_lt_iff₀ hw_pos]
        have h1 := (div_lt_iff₀ hr').mp hw.1
        linarith only [h1]
      exact hA'_in_good (w, t'_k / w, s'_k) hw.2 hdiv_lt hs'_small
    have hΦ'_prop : ∀ w ∈ annulus ‖t'_k‖ r',
        P'.F.proj (Φ'_k w) = b' k ∧ Φ'_k w ∈ NodalSmooth P' := by
      intro w hw
      have hgood := hΦ'_in_good w hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1)
      refine ⟨?_, ?_⟩
      · apply B'.injOn (hA'B' (A'.map_target hgood.1)) hk_B₁.1.2.1
        rw [hA'id (Φ'_k w) (A'.map_target hgood.1), A'.right_inv hgood.1]
        exact Prod.ext (mul_div_cancel₀ t'_k hw_ne) rfl
      · exact mem_smooth_of_node P' A' B' hA'B' hA's_hol hB'_hol hB's_hol hA'id hgood.1 (Or.inl hw_ne)
    have hΦ'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S'.r)) ω Φ'_k (annulus ‖t'_k‖ r') := by
      intro w hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1)
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin md' → ℂ)) ω
          (fun z : ℂ => (z, t'_k / z, s'_k)) w :=
        (analyticAt_id.prod ((analyticAt_const.div analyticAt_id hw_ne).prod analyticAt_const)).contDiffAt.contMDiffAt
      have h2 := hA's_hol.contMDiffAt (A'.open_target.mem_nhds (hΦ'_in_good w hw).1)
      exact (h2.comp w h1).contMDiffWithinAt
    have hΦ'_inj : Set.InjOn Φ'_k (annulus ‖t'_k‖ r') := by
      intro w₁ hw₁ w₂ hw₂ heq
      exact congrArg Prod.fst (A'.symm.injOn (hΦ'_in_good w₁ hw₁).1 (hΦ'_in_good w₂ hw₂).1 heq)
    have hmaps_src : ∀ w (hw : w ∈ annulus ‖t'_k‖ r'),
        fibreTransfer (hpres_k k) (e (sh (seq k))) (e' k) (Φ'_k w) (hΦ'_prop w hw).1 ∈
          Ψ (sh (seq k)) '' D_k (sh (seq k)) := fun w hw =>
      hΨ_surj (sh (seq k)) _ (hO'_W_maps k hk_NW _ (hΦ'_in_good w hw).2.1.1 _)
        (fibreTransfer_proj _ _ _ _ _)
    obtain ⟨f_k, hf_diff, hf_inj, _, _, hf_omit, hf_act⟩ :=
      transfer_chart_to_source (hpres_k k) hP hP' (hstab_b (sh (seq k))) (hstab'_b k)
        (e (sh (seq k))) (e' k) (hD_k_open (sh (seq k))) hτ_hol
        (hΨ_hol (sh (seq k))) (hΨ_inj (sh (seq k))) (hΨ_prop (sh (seq k)))
        (hσ_eq (sh (seq k)))
        (isOpen_annulus ‖t'_k‖ r') hΦ'_hol hΦ'_inj hΦ'_prop hmaps_src
    have homit_all : ∀ j : Fin 3, z_m (seq k) j ∉ f_k '' annulus ‖t'_k‖ r' := fun j =>
      hf_omit (idx_m j) (z_m (seq k) j) (hz_m_mem (seq k) j)
        (by rintro ⟨w, hw, heq⟩
            have hU := Set.mem_iInter.mp (hΦ'_in_good w hw).2.2 j
            have hV := Set.mem_iInter.mp hk_B₁.2 j
            exact Set.disjoint_left.mp (hUVm j) hU (heq ▸ hV))
        (hmark_pos k j)
    have hmu_le : μ (sh (seq k)) (f_k '' annulus ‖t'_k‖ δ) ≤
        ENNReal.ofReal (m₀ / 2 + h / 8) := by
      have h1 := mu_image_le_of_min_radius hR₀_pos (by positivity : (0 : ℝ) < m₀ / 2)
        (by linarith only [hm₀_pos, hh] : m₀ / 2 ≤ m₀ + h / 8) htot_k hk_N₁.2.2.1 hdisc_k.2.1 hk_N₁.2.1
        hdisc_k.2.2.2.1 hdisc_k.2.2.2.2.1 (hα_sep (seq k))
        (norm_nonneg t'_k) hδ_pos hδ_lt hη_small hf_diff hf_inj homit_all
      refine h1.trans (max_le (ENNReal.ofReal_le_ofReal (by linarith only [hh]))
        (ENNReal.ofReal_le_ofReal (by linarith only [hh])))
    have hsub_set :
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | (S''.L (φ' k)).point w ∈ P'.total '' O'_small} ⊆
        {w : (S''.rep (φ' k)).1.2.tree.Preimage | ∃ t ∈ annulus ‖t'_k‖ δ,
          (S''.L (φ' k)).point w = P'.total (Φ'_k t)} := by
      rintro w ⟨y', hy'_s, htot_eq⟩
      have hproj_eq : P'.F.proj y' = b' k :=
        proj_eq_of_total_eq_intoUniversal (S''.L (φ' k)).markedCurve P' hP'_top hB'_disj
          hk_B₁.1.1 (e' k) hy'_s.2.2.2.1.1 htot_eq
      have hid_y' := hA'id y' hy'_s.1
      rw [hproj_eq] at hid_y'
      have hprod : (A' y').1 * (A' y').2.1 = t'_k := (congrArg Prod.fst hid_y').symm
      have hs_eq : (A' y').2.2 = s'_k := (congrArg Prod.snd hid_y').symm
      have ha_ne : (A' y').1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hprod; exact ht'_ne hprod.symm
      have ha_ann : (A' y').1 ∈ annulus ‖t'_k‖ δ := by
        refine ⟨?_, hy'_s.2.1⟩
        rw [div_lt_iff₀ hδ_pos]
        have hnorm_prod : ‖t'_k‖ = ‖(A' y').1‖ * ‖(A' y').2.1‖ := by rw [← hprod, norm_mul]
        rw [hnorm_prod]
        have ha_pos : 0 < ‖(A' y').1‖ := norm_pos_iff.mpr ha_ne
        nlinarith only [hy'_s.2.2.1, ha_pos]
      refine ⟨(A' y').1, ha_ann, ?_⟩
      have hb_eq : (A' y').2.1 = t'_k / (A' y').1 := by rw [← hprod, mul_div_cancel_left₀ _ ha_ne]
      have hΦ_eq : Φ'_k (A' y').1 = y' := by
        show A'.symm ((A' y').1, t'_k / (A' y').1, s'_k) = y'
        rw [← hb_eq, ← hs_eq]
        exact A'.left_inv hy'_s.1
      rw [hΦ_eq, htot_eq]
    exact (floerActivityOn_mono _ hsub_set).trans ((hf_act _ (isOpen_annulus ‖t'_k‖ δ)
      (annulus_mono (norm_nonneg t'_k) hδ_pos hδ_lt.le)).le.trans hmu_le)

/-! ### Section 2: Instantiations for smooth points and smoothing nodes -/

set_option maxHeartbeats 800000 in
/-- **Smooth-point bubbling** for `FloerMarkedSeq`: if `y0 ∈ NodalSmooth P`, then there exists `S'`
with forgetful map `π` such that every subsequence has concentration `≤ m₀ / 2 + h / 8` at every
`p` with `π p = q₀`. -/
theorem exists_bubble_smooth
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    {h : ℝ} (hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      concentration (subSeq S₀ ψ hψ) q₀ = concentration S₀ q₀)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    (hy0_sm : y0 ∈ NodalSmooth P) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  have hm₀_pos : 0 < (concentration S₀ q₀).toReal := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rw [ENNReal.toReal_ofReal hh.le] at h1
    exact lt_of_lt_of_le hh h1
  obtain ⟨δ_W, φ_u, hδ_W, hφ_u, hball_upper⟩ :=
    exists_ballActivity_upper_subseq (subSeq S₀ φ hφ) (by rwa [hstab_q₀ φ hφ]) (by positivity : (0 : ℝ) < h / 8)
  rw [hstab_q₀ φ hφ] at hball_upper
  obtain ⟨B_disj, hB_disj_open, hb0_disj, hB_disj⟩ := exists_disjoint_orbit_nhds P hstab0
  obtain ⟨Φ, τ, W₀, B0, r_sm, hr_sm, hW₀_open, hy0_W₀, hB0_open, hb0_B0,
    hτ_hol, hτ0, hΦ_cont, hΦ0, hΦ_inv, hΦ_prop⟩ := exists_smooth_coords_holo P y0 hy0_sm
  let U_δ : Set P.T := P.total ⁻¹' Metric.ball q₀ δ_W
  have hU_δ_open : IsOpen U_δ := Metric.isOpen_ball.preimage hP_top.2.2.1
  have hy0_U_δ : y0 ∈ U_δ := by show P.total y0 ∈ Metric.ball q₀ δ_W; rw [hy0_tot]; exact Metric.mem_ball_self hδ_W
  have hpre_nhds : (fun q : P.B × ℂ => Φ q.1 q.2) ⁻¹' U_δ ∈ 𝓝 (b0, (0 : ℂ)) := by
    have hΦ_cont' : ContinuousAt (fun q : P.B × ℂ => Φ q.1 q.2) (b0, 0) := by rwa [hy0_fib] at hΦ_cont
    have hΦ0' : Φ b0 0 = y0 := by rwa [hy0_fib] at hΦ0
    exact hΦ_cont' (hU_δ_open.mem_nhds (by show Φ b0 0 ∈ U_δ; rwa [hΦ0']))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
  obtain ⟨B_sub, hB_sub_nhds, D_sub, hD_sub_nhds, hBD_sub⟩ := hpre_nhds
  obtain ⟨B_open, hB_open_sub, hB_open, hb0_B⟩ := mem_nhds_iff.mp hB_sub_nhds
  obtain ⟨R_sub, hR_sub_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hD_sub_nhds
  let R₀ : ℝ := min r_sm R_sub
  have hR₀_pos : 0 < R₀ := lt_min hr_sm hR_sub_pos
  let B₁ : Set P.B := B_disj ∩ B0 ∩ B_open
  have hB₁_open : IsOpen B₁ := (hB_disj_open.inter hB0_open).inter hB_open
  have hb0_B₁ : b0 ∈ B₁ := ⟨⟨hb0_disj, hy0_fib ▸ hb0_B0⟩, hb0_B⟩
  let W : Set P.T := {y ∈ W₀ | P.F.proj y ∈ B₁ ∧ τ y ∈ Metric.ball (0 : ℂ) R₀}
  have hW_open : IsOpen W := by
    have h1 := hτ_hol.continuousOn.isOpen_inter_preimage hW₀_open
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R₀))
    convert h1.inter (hB₁_open.preimage P.F.proj_continuous) using 1
    ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
  have hy0_W : y0 ∈ W := ⟨hy0_W₀, hy0_fib ▸ hb0_B₁, by rw [hτ0]; exact Metric.mem_ball_self hR₀_pos⟩
  have hb_u : Tendsto (fun k => b (φ_u k)) atTop (𝓝 b0) := hb.comp hφ_u.tendsto_atTop
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp (hb_u (hB₁_open.mem_nhds hb0_B₁))
  let idx_k : ℕ → ℕ := fun k => φ_u (k + N_B)
  have hidx_k : StrictMono idx_k := hφ_u.comp (strictMono_id.add_const N_B)
  have hb_in_B₁ : ∀ k, b (idx_k k) ∈ B₁ := fun k => hN_B (k + N_B) (Nat.le_add_left N_B k)
  let Ψ : ℕ → ℂ → P.T := fun k z => Φ (b (idx_k k)) z
  have hΨ_hol : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω (Ψ k) (Metric.ball 0 R₀) :=
    fun k => (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.1.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hΨ_inj : ∀ k, Set.InjOn (Ψ k) (Metric.ball 0 R₀) :=
    fun k => (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.2.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hΨ_prop : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) R₀,
      P.F.proj (Ψ k z) = b (idx_k k) ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ τ (Ψ k z) = z := by
    intro k z hz
    have h1 := (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).1 z
      (Metric.ball_subset_ball (min_le_left _ _) hz)
    refine ⟨h1.1, h1.2.1, ⟨h1.2.2.1, h1.1.symm ▸ hb_in_B₁ k, h1.2.2.2.symm ▸ hz⟩, h1.2.2.2⟩
  have hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b (idx_k k) → y ∈ Ψ k '' Metric.ball (0 : ℂ) R₀ := by
    intro k y hyW hyproj
    refine ⟨τ y, hyW.2.2, ?_⟩
    show Φ (b (idx_k k)) (τ y) = y
    rw [← hyproj]
    exact hΦ_inv y hyW.1
  have hσ_ex : ∀ k, ∃ σ_pre : ℂ → (S₀.rep (φ (idx_k k))).1.2.tree.Preimage,
      Topology.IsOpenEmbedding (fun z : Metric.ball (0 : ℂ) R₀ => σ_pre z.1) ∧
      (∀ V : Set ℂ, MeasurableSet V → V ⊆ Metric.ball (0 : ℂ) R₀ →
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) σ_pre V =
          floerActivityOn σ (S₀.rep (φ (idx_k k))).1.2.toData
            {p | ∃ t ∈ V, (S₀.L (φ (idx_k k))).point p = P.total (Ψ k t)}) := by
    intro k
    obtain ⟨σ_pre, hemb, _, _, heq⟩ :=
      disc_activity_measure_eq (S₀.L (φ (idx_k k))) P hP (b (idx_k k)) (hstab_b (idx_k k))
        (e (idx_k k)) Metric.isOpen_ball (hΨ_hol k) (hΨ_inj k)
        (fun z hz => ⟨(hΨ_prop k z hz).1, (hΨ_prop k z hz).2.1⟩)
    exact ⟨σ_pre, hemb, heq⟩
  choose σ_pre hσ_emb hσ_eq using hσ_ex
  have h_tot : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k) Set.univ ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) := by
    refine Eventually.of_forall fun k => ?_
    calc chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k) Set.univ
        = chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k) (Metric.ball 0 R₀) := by
          rw [chartActivityMeasure_apply _ Metric.isOpen_ball (hσ_emb k) MeasurableSet.univ,
            chartActivityMeasure_apply _ Metric.isOpen_ball (hσ_emb k) Metric.isOpen_ball.measurableSet,
            Set.univ_inter, Set.inter_self]
      _ = floerActivityOn σ (S₀.rep (φ (idx_k k))).1.2.toData
            {p | ∃ t ∈ Metric.ball 0 R₀, (S₀.L (φ (idx_k k))).point p = P.total (Ψ k t)} :=
          hσ_eq k _ Metric.isOpen_ball.measurableSet Subset.rfl
      _ ≤ ballActivity (subSeq S₀ φ hφ) q₀ δ_W (φ_u (k + N_B)) := by
          refine floerActivityOn_mono _ ?_
          rintro p ⟨z, hz, hpt⟩
          have hmemU : P.total (Ψ k z) ∈ Metric.ball q₀ δ_W :=
            hBD_sub (Set.mk_mem_prod (hB_open_sub (hb_in_B₁ k).2)
              (hball_sub (Metric.ball_subset_ball (min_le_right r_sm R_sub) hz)))
          show dist ((S₀.L (φ (idx_k k))).point p) q₀ < δ_W
          rw [hpt]; exact hmemU
      _ ≤ ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) := hball_upper (k + N_B)
  have h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) ≤
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k) (Metric.ball 0 ρ) := by
    intro ρ hρ
    let U_ρ : Set P.T := {y ∈ W | τ y ∈ Metric.ball (0 : ℂ) ρ}
    have hU_ρ_open : IsOpen U_ρ :=
      (hτ_hol.mono (fun y hy => hy.1)).continuousOn.isOpen_inter_preimage hW_open Metric.isOpen_ball
    have hy0_U_ρ : y0 ∈ U_ρ := ⟨hy0_W, by rw [hτ0]; exact Metric.mem_ball_self hρ⟩
    have hev := eventually_activity_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_ρ_open hy0_U_ρ (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev] with k hk
    have hmeas_int : MeasurableSet (Metric.ball (0 : ℂ) ρ ∩ Metric.ball (0 : ℂ) R₀) :=
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet
    have heq_m : chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k) (Metric.ball 0 ρ) =
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k)
          (Metric.ball 0 ρ ∩ Metric.ball 0 R₀) := by
      rw [chartActivityMeasure_apply _ Metric.isOpen_ball (hσ_emb k) Metric.isOpen_ball.measurableSet,
        chartActivityMeasure_apply _ Metric.isOpen_ball (hσ_emb k) hmeas_int,
        Set.inter_assoc, Set.inter_self]
    rw [heq_m, hσ_eq k _ hmeas_int Set.inter_subset_right]
    refine hk.trans (floerActivityOn_mono _ ?_)
    rintro w ⟨y, hyU, htot_eq⟩
    have hproj_eq : P.F.proj y = b (idx_k k) :=
      proj_eq_of_total_eq_intoUniversal (S₀.L (φ (idx_k k))).markedCurve P hP_top hB_disj
        (hb_in_B₁ k).1.1 (e (idx_k k)) hyU.1.2.1.1.1 htot_eq
    refine ⟨τ y, ⟨hyU.2, hyU.1.2.2⟩, ?_⟩
    dsimp only [Function.comp_apply] at htot_eq
    rw [← htot_eq]
    show P.total y = P.total (Φ (b (idx_k k)) (τ y))
    rw [← hproj_eq, hΦ_inv y hyU.1.1]
  have h_avoid : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (Metric.ball 0 R₀) (σ_pre k)
        (Metric.closedBall 0 (40 * ((0 : ℝ) / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    refine Eventually.of_forall fun k => ?_
    have hcb : Metric.closedBall (0 : ℂ) (40 * ((0 : ℝ) / R₀)) = {0} := by simp [Metric.closedBall_zero]
    rw [hcb, chartActivityMeasure_singleton _ Metric.isOpen_ball (hσ_emb k) 0]
    exact zero_le _
  exact exists_bubble_single_chart hData hh S₀ hq₀ hq₀_lt_top P hP hP_top
    (hφ.comp hidx_k) hy0_fib hy0_tot hstab0 (hb.comp hidx_k.tendsto_atTop)
    (fun k => hstab_b (idx_k k)) (fun k => e (idx_k k))
    hW_open hy0_W (hτ_hol.mono fun y hy => hy.1) hR₀_pos (fun _ => le_rfl)
    (fun _ => Metric.isOpen_ball)
    (fun _ z hz => Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz.2))
    hΨ_hol hΨ_inj hΨ_prop hΨ_surj hσ_emb hσ_eq h_tot h_near0 h_avoid

set_option maxHeartbeats 800000 in
/-- **Smoothing-node bubbling** for `FloerMarkedSeq`: if `y0 ∉ NodalSmooth P` and
`∃ᶠ k, (B (b k)).1 ≠ 0` in a node chart `(md, A_nd, B_nd, R₀_init)`, then there exists `S'` with
forgetful map `π` such that every subsequence has concentration `≤ m₀ / 2 + h / 8` at every `p`
with `π p = q₀`. -/
theorem exists_bubble_smoothing_node
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    {h : ℝ} (hh : 0 < h)
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hq₀ : ENNReal.ofReal h ≤ concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      concentration (subSeq S₀ ψ hψ) q₀ = concentration S₀ q₀)
    (P : CurvePatch 0 (2 + S₀.r)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).markedCurve.val)
    {md : ℕ}
    (A_nd : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B_nd : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    {R₀_init : ℝ} (hR₀_init : 0 < R₀_init)
    (hy0_A : y0 ∈ A_nd.source) (hA0 : A_nd y0 = 0)
    (hAB : Set.MapsTo P.F.proj A_nd.source B_nd.source)
    (hA_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A_nd A_nd.source)
    (hAs_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω A_nd.symm A_nd.target)
    (hB_hol : ContMDiffOn 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B_nd B_nd.source)
    (hBs_hol : ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel 0 (2 + S₀.r)) ω B_nd.symm B_nd.target)
    (hAid : ∀ y ∈ A_nd.source, B_nd (P.F.proj y) = ((A_nd y).1 * (A_nd y).2.1, (A_nd y).2.2))
    (hfreq_nz : ∃ᶠ k in atTop, (B_nd (b k)).1 ≠ 0) :
    ∃ (S' : FloerMarkedSeq D x)
      (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
      (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
      (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
        Continuous π) ∧
      (∀ m (p : (S'.rep m).1.2.tree.Preimage),
        π ((S'.L m).point p) =
          (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
        π p = q₀ →
        concentration (subSeq S' ψ hψ) p ≤
          ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  have hm₀_pos : 0 < (concentration S₀ q₀).toReal := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rw [ENNReal.toReal_ofReal hh.le] at h1
    exact lt_of_lt_of_le hh h1
  obtain ⟨φ_nz, hφ_nz, hnz⟩ := Filter.extraction_of_frequently_atTop hfreq_nz
  obtain ⟨δ_W, φ_u, hδ_W, hφ_u, hball_upper⟩ :=
    exists_ballActivity_upper_subseq (subSeq S₀ (φ ∘ φ_nz) (hφ.comp hφ_nz))
      (by rwa [hstab_q₀ (φ ∘ φ_nz) (hφ.comp hφ_nz)]) (by positivity : (0 : ℝ) < h / 8)
  rw [hstab_q₀ (φ ∘ φ_nz) (hφ.comp hφ_nz)] at hball_upper
  obtain ⟨B_disj, hB_disj_open, hb0_disj, hB_disj⟩ := exists_disjoint_orbit_nhds P hstab0
  let U_δ : Set P.T := P.total ⁻¹' Metric.ball q₀ δ_W
  have hU_δ_open : IsOpen U_δ := Metric.isOpen_ball.preimage hP_top.2.2.1
  have hy0_U_δ : y0 ∈ U_δ := by show P.total y0 ∈ Metric.ball q₀ δ_W; rw [hy0_tot]; exact Metric.mem_ball_self hδ_W
  have hpre_A : IsOpen (A_nd.target ∩ A_nd.symm ⁻¹' U_δ) :=
    A_nd.continuousOn_symm.isOpen_inter_preimage A_nd.open_target hU_δ_open
  have h0_mem : (0 : ℂ × ℂ × (Fin md → ℂ)) ∈ A_nd.target ∩ A_nd.symm ⁻¹' U_δ := by
    refine ⟨hA0 ▸ A_nd.map_source hy0_A, ?_⟩
    show A_nd.symm 0 ∈ U_δ
    rw [← hA0, A_nd.left_inv hy0_A]
    exact hy0_U_δ
  obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.isOpen_iff.mp hpre_A 0 h0_mem
  let R₀ : ℝ := min R₀_init (r_u / 2)
  have hR₀_pos : 0 < R₀ := lt_min hR₀_init (half_pos hr_u_pos)
  have hb0_B : b0 ∈ B_nd.source := hy0_fib ▸ hAB hy0_A
  have hB0_eq : B_nd b0 = 0 := by
    have h1 := hAid y0 hy0_A
    rw [hy0_fib, hA0] at h1
    simpa using h1
  let B₁ : Set P.B := B_disj ∩ (B_nd.source ∩
    B_nd ⁻¹' {p : ℂ × (Fin md → ℂ) | ‖p.1‖ < R₀ * R₀ ∧ ‖p.2‖ < R₀})
  have hB₁_open : IsOpen B₁ := by
    have hopen_p : IsOpen {p : ℂ × (Fin md → ℂ) | ‖p.1‖ < R₀ * R₀ ∧ ‖p.2‖ < R₀} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    exact hB_disj_open.inter (B_nd.continuousOn.isOpen_inter_preimage B_nd.open_source hopen_p)
  have hb0_B₁ : b0 ∈ B₁ := ⟨hb0_disj, hb0_B, by
    show ‖(B_nd b0).1‖ < R₀ * R₀ ∧ ‖(B_nd b0).2‖ < R₀
    rw [hB0_eq]; exact ⟨by simp [mul_pos hR₀_pos hR₀_pos], by simp [hR₀_pos]⟩⟩
  let W : Set P.T := {y ∈ A_nd.source | ‖(A_nd y).1‖ < R₀ ∧ ‖(A_nd y).2.1‖ < R₀ ∧ P.F.proj y ∈ B₁}
  have hW_open : IsOpen W := by
    have hopen_a : IsOpen {v : ℂ × ℂ × (Fin md → ℂ) | ‖v.1‖ < R₀ ∧ ‖v.2.1‖ < R₀} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const)
    have h1 := A_nd.continuousOn.isOpen_inter_preimage A_nd.open_source hopen_a
    convert h1.inter (hB₁_open.preimage P.F.proj_continuous) using 1
    ext y; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hy0_W : y0 ∈ W := ⟨hy0_A, by rw [hA0]; simpa using hR₀_pos,
    by rw [hA0]; simpa using hR₀_pos, hy0_fib ▸ hb0_B₁⟩
  have hb_u : Tendsto (fun k => b (φ_nz (φ_u k))) atTop (𝓝 b0) :=
    hb.comp (hφ_nz.comp hφ_u).tendsto_atTop
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp (hb_u (hB₁_open.mem_nhds hb0_B₁))
  let idx_k : ℕ → ℕ := fun k => φ_nz (φ_u (k + N_B))
  have hidx_k : StrictMono idx_k := (hφ_nz.comp hφ_u).comp (strictMono_id.add_const N_B)
  have hb_in_B₁ : ∀ k, b (idx_k k) ∈ B₁ := fun k => hN_B (k + N_B) (Nat.le_add_left N_B k)
  have ht_ne : ∀ k, (B_nd (b (idx_k k))).1 ≠ 0 := fun k => hnz (φ_u (k + N_B))
  let c_hole : ℕ → ℝ := fun k => ‖(B_nd (b (idx_k k))).1‖
  let D_k : ℕ → Set ℂ := fun k => annulus (c_hole k) R₀
  let Ψ : ℕ → ℂ → P.T := fun k z =>
    A_nd.symm (z, (B_nd (b (idx_k k))).1 / z, (B_nd (b (idx_k k))).2)
  have hA_in_Uδ : ∀ v : ℂ × ℂ × (Fin md → ℂ),
      ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → ‖v.2.2‖ < R₀ → v ∈ A_nd.target ∧ A_nd.symm v ∈ U_δ := by
    intro v hv1 hv2 hv3
    have hv_ru : v ∈ Metric.ball (0 : ℂ × ℂ × (Fin md → ℂ)) r_u := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
      rw [hnorm]
      have hRle : R₀ ≤ r_u / 2 := min_le_right _ _
      exact max_lt (hv1.trans_le (by linarith only [hRle, hr_u_pos]))
        (max_lt (hv2.trans_le (by linarith only [hRle, hr_u_pos]))
          (hv3.trans_le (by linarith only [hRle, hr_u_pos])))
    exact hr_u_sub hv_ru
  have hΨ_targ : ∀ k, ∀ z ∈ D_k k,
      (z, (B_nd (b (idx_k k))).1 / z, (B_nd (b (idx_k k))).2) ∈ A_nd.target ∧ Ψ k z ∈ U_δ := by
    intro k z hz
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1
    have hdiv_lt : ‖(B_nd (b (idx_k k))).1 / z‖ < R₀ := by
      rw [norm_div, div_lt_iff₀ hz_pos]
      have h1 := (div_lt_iff₀ hR₀_pos).mp hz.1
      linarith only [h1]
    exact hA_in_Uδ _ hz.2 hdiv_lt (hb_in_B₁ k).2.2.2
  have hΨ_prop : ∀ k, ∀ z ∈ D_k k,
      P.F.proj (Ψ k z) = b (idx_k k) ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ (A_nd (Ψ k z)).1 = z := by
    intro k z hz
    have htg := hΨ_targ k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1)
    have hproj : P.F.proj (Ψ k z) = b (idx_k k) := by
      apply B_nd.injOn (hAB (A_nd.map_target htg.1)) (hb_in_B₁ k).2.1
      rw [hAid (Ψ k z) (A_nd.map_target htg.1), A_nd.right_inv htg.1]
      exact Prod.ext (mul_div_cancel₀ _ hz_ne) rfl
    have hsm : Ψ k z ∈ NodalSmooth P :=
      mem_smooth_of_node P A_nd B_nd hAB hAs_hol hB_hol hBs_hol hAid htg.1 (Or.inl hz_ne)
    have hdiv_lt : ‖(B_nd (b (idx_k k))).1 / z‖ < R₀ := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      rw [norm_div, div_lt_iff₀ hz_pos]
      have h1 := (div_lt_iff₀ hR₀_pos).mp hz.1
      linarith only [h1]
    have hmemW : Ψ k z ∈ W := by
      refine ⟨A_nd.map_target htg.1, ?_, ?_, hproj.symm ▸ hb_in_B₁ k⟩
      · rw [A_nd.right_inv htg.1]; exact hz.2
      · rw [A_nd.right_inv htg.1]; exact hdiv_lt
    exact ⟨hproj, hsm, hmemW, by rw [A_nd.right_inv htg.1]⟩
  have hΨ_hol : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) ω (Ψ k) (D_k k) := by
    intro k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1)
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω
        (fun w : ℂ => (w, (B_nd (b (idx_k k))).1 / w, (B_nd (b (idx_k k))).2)) z :=
      (analyticAt_id.prod ((analyticAt_const.div analyticAt_id hz_ne).prod analyticAt_const)).contDiffAt.contMDiffAt
    have h2 := hAs_hol.contMDiffAt (A_nd.open_target.mem_nhds (hΨ_targ k z hz).1)
    exact (h2.comp z h1).contMDiffWithinAt
  have hΨ_inj : ∀ k, Set.InjOn (Ψ k) (D_k k) := fun k z₁ hz₁ z₂ hz₂ heq =>
    congrArg Prod.fst (A_nd.symm.injOn (hΨ_targ k z₁ hz₁).1 (hΨ_targ k z₂ hz₂).1 heq)
  have hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b (idx_k k) → y ∈ Ψ k '' D_k k := by
    intro k y hyW hyproj
    have hid_y := hAid y hyW.1
    rw [hyproj] at hid_y
    have hprod : (A_nd y).1 * (A_nd y).2.1 = (B_nd (b (idx_k k))).1 := (congrArg Prod.fst hid_y).symm
    have hs_eq : (A_nd y).2.2 = (B_nd (b (idx_k k))).2 := (congrArg Prod.snd hid_y).symm
    have ha_ne : (A_nd y).1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact ht_ne k hprod.symm
    have ha_mem : (A_nd y).1 ∈ D_k k := by
      refine ⟨?_, hyW.2.1⟩
      rw [div_lt_iff₀ hR₀_pos]
      have hnp : c_hole k = ‖(A_nd y).1‖ * ‖(A_nd y).2.1‖ := by
        show ‖(B_nd (b (idx_k k))).1‖ = _; rw [← hprod, norm_mul]
      rw [hnp]
      have ha_pos : 0 < ‖(A_nd y).1‖ := norm_pos_iff.mpr ha_ne
      nlinarith only [hyW.2.2.1, ha_pos]
    refine ⟨(A_nd y).1, ha_mem, ?_⟩
    have hb_eq : (A_nd y).2.1 = (B_nd (b (idx_k k))).1 / (A_nd y).1 := by
      rw [← hprod, mul_div_cancel_left₀ _ ha_ne]
    show A_nd.symm ((A_nd y).1, (B_nd (b (idx_k k))).1 / (A_nd y).1, (B_nd (b (idx_k k))).2) = y
    rw [← hb_eq, ← hs_eq]
    exact A_nd.left_inv hyW.1
  have hσ_ex : ∀ k, ∃ σ_pre : ℂ → (S₀.rep (φ (idx_k k))).1.2.tree.Preimage,
      Topology.IsOpenEmbedding (fun z : D_k k => σ_pre z.1) ∧
      (∀ V : Set ℂ, MeasurableSet V → V ⊆ D_k k →
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) σ_pre V =
          floerActivityOn σ (S₀.rep (φ (idx_k k))).1.2.toData
            {p | ∃ t ∈ V, (S₀.L (φ (idx_k k))).point p = P.total (Ψ k t)}) := by
    intro k
    obtain ⟨σ_pre, hemb, _, _, heq⟩ :=
      disc_activity_measure_eq (S₀.L (φ (idx_k k))) P hP (b (idx_k k)) (hstab_b (idx_k k))
        (e (idx_k k)) (isOpen_annulus (c_hole k) R₀) (hΨ_hol k) (hΨ_inj k)
        (fun z hz => ⟨(hΨ_prop k z hz).1, (hΨ_prop k z hz).2.1⟩)
    exact ⟨σ_pre, hemb, heq⟩
  choose σ_pre hσ_emb hσ_eq using hσ_ex
  have h_tot : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) Set.univ ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) := by
    refine Eventually.of_forall fun k => ?_
    have hDk_open : IsOpen (D_k k) := isOpen_annulus (c_hole k) R₀
    calc chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) Set.univ
        = chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) (D_k k) := by
          rw [chartActivityMeasure_apply _ hDk_open (hσ_emb k) MeasurableSet.univ,
            chartActivityMeasure_apply _ hDk_open (hσ_emb k) hDk_open.measurableSet,
            Set.univ_inter, Set.inter_self]
      _ = floerActivityOn σ (S₀.rep (φ (idx_k k))).1.2.toData
            {p | ∃ t ∈ D_k k, (S₀.L (φ (idx_k k))).point p = P.total (Ψ k t)} :=
          hσ_eq k _ hDk_open.measurableSet Subset.rfl
      _ ≤ ballActivity (subSeq S₀ (φ ∘ φ_nz) (hφ.comp hφ_nz)) q₀ δ_W (φ_u (k + N_B)) := by
          refine floerActivityOn_mono _ ?_
          rintro p ⟨z, hz, hpt⟩
          show dist ((S₀.L (φ (idx_k k))).point p) q₀ < δ_W
          rw [hpt]; exact (hΨ_targ k z hz).2
      _ ≤ ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) := hball_upper (k + N_B)
  have h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) ≤
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) (Metric.ball 0 ρ) := by
    intro ρ hρ
    let U_ρ : Set P.T := {y ∈ W | ‖(A_nd y).1‖ < ρ}
    have hU_ρ_open : IsOpen U_ρ := by
      have h1 := A_nd.continuousOn.isOpen_inter_preimage A_nd.open_source
        (isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const (y := ρ)))
      convert hW_open.inter h1 using 1
      ext y; exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hy0_U_ρ : y0 ∈ U_ρ := ⟨hy0_W, by rw [hA0]; simpa using hρ⟩
    have hev := eventually_activity_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_ρ_open hy0_U_ρ (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev] with k hk
    have hDk_open : IsOpen (D_k k) := isOpen_annulus (c_hole k) R₀
    have hmeas_int : MeasurableSet (Metric.ball (0 : ℂ) ρ ∩ D_k k) :=
      (Metric.isOpen_ball.inter hDk_open).measurableSet
    have heq_m : chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) (Metric.ball 0 ρ) =
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) (Metric.ball 0 ρ ∩ D_k k) := by
      rw [chartActivityMeasure_apply _ hDk_open (hσ_emb k) Metric.isOpen_ball.measurableSet,
        chartActivityMeasure_apply _ hDk_open (hσ_emb k) hmeas_int,
        Set.inter_assoc, Set.inter_self]
    rw [heq_m, hσ_eq k _ hmeas_int Set.inter_subset_right]
    refine hk.trans (floerActivityOn_mono _ ?_)
    rintro w ⟨y, hyU, htot_eq⟩
    have hproj_eq : P.F.proj y = b (idx_k k) :=
      proj_eq_of_total_eq_intoUniversal (S₀.L (φ (idx_k k))).markedCurve P hP_top hB_disj
        (hb_in_B₁ k).1 (e (idx_k k)) hyU.1.2.2.2.1 htot_eq
    obtain ⟨z, hzD, hΨz⟩ := hΨ_surj k y hyU.1 hproj_eq
    have hz_eq : z = (A_nd y).1 := by rw [← hΨz, (hΨ_prop k z hzD).2.2.2]
    refine ⟨z, ⟨?_, hzD⟩, by rw [hΨz]; exact htot_eq.symm⟩
    rw [Metric.mem_ball, dist_zero_right, hz_eq]
    exact hyU.2
  have h_avoid : ∀ᶠ k in atTop,
      chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k)
        (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    have hm₀_ge : h ≤ (concentration S₀ q₀).toReal := by
      have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
      rwa [ENNReal.toReal_ofReal hh.le] at h1
    let U_in : Set P.T := {y ∈ W | ‖(A_nd y).2.1‖ < R₀ / 40}
    have hU_in_open : IsOpen U_in := by
      have h1 := A_nd.continuousOn.isOpen_inter_preimage A_nd.open_source
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
          (continuous_const (y := R₀ / 40)))
      convert hW_open.inter h1 using 1
      ext y; exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hy0_U_in : y0 ∈ U_in := ⟨hy0_W, by rw [hA0]; simpa using (by positivity : (0 : ℝ) < R₀ / 40)⟩
    have hev_in := eventually_activity_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_in_open hy0_U_in (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev_in, h_tot] with k hk_in hk_tot
    have hDk_open : IsOpen (D_k k) := isOpen_annulus (c_hole k) R₀
    set cb : Set ℂ := Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))
    have hcb_cl : IsClosed cb := isClosed_le (continuous_id.dist continuous_const) continuous_const
    have hmeas_compl : MeasurableSet (cbᶜ ∩ D_k k) :=
      (hcb_cl.isOpen_compl.inter hDk_open).measurableSet
    have hcompl_ge : ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) ≤
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) cbᶜ := by
      have heq_m : chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) cbᶜ =
          chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) (cbᶜ ∩ D_k k) := by
        rw [chartActivityMeasure_apply _ hDk_open (hσ_emb k) hcb_cl.isOpen_compl.measurableSet,
          chartActivityMeasure_apply _ hDk_open (hσ_emb k) hmeas_compl,
          Set.inter_assoc, Set.inter_self]
      rw [heq_m, hσ_eq k _ hmeas_compl Set.inter_subset_right]
      refine hk_in.trans (floerActivityOn_mono _ ?_)
      rintro w ⟨y, hyU, htot_eq⟩
      have hproj_eq : P.F.proj y = b (idx_k k) :=
        proj_eq_of_total_eq_intoUniversal (S₀.L (φ (idx_k k))).markedCurve P hP_top hB_disj
          (hb_in_B₁ k).1 (e (idx_k k)) hyU.1.2.2.2.1 htot_eq
      obtain ⟨z, hzD, hΨz⟩ := hΨ_surj k y hyU.1 hproj_eq
      refine ⟨z, ⟨?_, hzD⟩, by rw [hΨz]; exact htot_eq.symm⟩
      show z ∉ Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have hAy2 : (A_nd y).2.1 = (B_nd (b (idx_k k))).1 / z := by
        rw [← hΨz, A_nd.right_inv (hΨ_targ k z hzD).1]
      have hdiv_lt : c_hole k / ‖z‖ < R₀ / 40 := by
        have h1 : ‖(B_nd (b (idx_k k))).1 / z‖ < R₀ / 40 := hAy2 ▸ hyU.2
        rwa [norm_div] at h1
      have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hzD.1
      rw [div_lt_iff₀ hz_pos] at hdiv_lt
      have h40 : 40 * c_hole k < R₀ * ‖z‖ := by linarith only [hdiv_lt]
      rw [mul_div_assoc', div_lt_iff₀ hR₀_pos]
      linarith only [h40]
    have hsum : chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) cb +
        chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) cbᶜ ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) := by
      rw [← measure_union disjoint_compl_right hcb_cl.measurableSet.compl, Set.union_compl_self]
      exact hk_tot
    have hsum' : chartActivityMeasure (S₀.rep (φ (idx_k k))).1.2 (D_k k) (σ_pre k) cb +
        ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) :=
      (add_le_add_left hcompl_ge _).trans hsum
    have heq : ENNReal.ofReal ((concentration S₀ q₀).toReal + h / 8) =
        ENNReal.ofReal (h / 4) + ENNReal.ofReal ((concentration S₀ q₀).toReal - h / 8) := by
      rw [← ENNReal.ofReal_add (by positivity) (by linarith only [hm₀_ge, hh])]
      congr 1; ring
    rw [heq] at hsum'
    exact WithTop.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum'
  have hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + S₀.r)) 𝓘(ℂ, ℂ) ω (fun y => (A_nd y).1) W :=
    contDiff_fst.contMDiff.comp_contMDiffOn (hA_hol.mono fun y hy => hy.1)
  exact exists_bubble_single_chart hData hh S₀ hq₀ hq₀_lt_top P hP hP_top
    (hφ.comp hidx_k) hy0_fib hy0_tot hstab0 (hb.comp hidx_k.tendsto_atTop)
    (fun k => hstab_b (idx_k k)) (fun k => e (idx_k k))
    hW_open hy0_W hτ_hol hR₀_pos (fun k => norm_nonneg _)
    (fun k => isOpen_annulus (c_hole k) R₀) (fun _ => Subset.rfl)
    hΨ_hol hΨ_inj hΨ_prop hΨ_surj hσ_emb hσ_eq h_tot h_near0 h_avoid

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleSingle
end
