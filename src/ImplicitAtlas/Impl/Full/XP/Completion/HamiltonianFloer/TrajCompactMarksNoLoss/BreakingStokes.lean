import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes

/-!
# Breaking-Neck Floer Energy Bound on Long Cylinders Near a Vertex

Proves `breaking_neck_energy_small`: for every vertex `v : Fin (n + 1)` and `ε > 0`, there exist
`δ > 0`, an open neighborhood `W ∋ vertex v`, and `T > 0` such that any solved Floer cylinder `u`
on `(a, b)` with `ℓ ∈ W`, total Floer energy `≤ δ`, Morse variation on `[a + T, b - T]` at most
`δ`, and `a + T < b - T` satisfies
`∫_{[0, 2π) × (a + T, b - T)} floerEnergyDensity ≤ ENNReal.ofReal ε`.

Proof:
1. Build a uniform finite good atlas `g : Mesh.Good E X` (`Mesh.exists_good`) and finite
   `g.δ / 16`-net `S : Finset X`.
2. `uncappedOrbit_uniform_partition`: by the uniform `C_X` bound on `chartD X_H` (`chart_tame_and_ham_bounds`)
   and a first-exit-time argument, choose a single `K ≥ 1` such that EVERY `γ : UncappedOrbit σ v`
   moves distance `< g.δ / 16` on every subinterval `[t_j, t_{j+1}]` (`t_j = 2π j / K`).
3. On `[a + T, b - T] × [t_j, t_{j+1}]`, `hLF.breakingNeck v` keeps `u(t, s)` within `η` of `γ(t)`,
   so `u` stays inside a single chart ball `Bx g y_j` (`y_j ∈ S`, `dist (γ t_j) y_j < g.δ / 16`).
4. Apply `green_rect` on each rectangle `[a', b'] × [t_j, t_{j+1}]`, sum over `j : Fin K`:
   - Vertical edges telescope via `Target.transfer` applied to BOTH the vertical edge and the
     short straight segment between `u(t_{j+1}, a')` and `u(t_{j+1}, b')` (`H` cancels out!).
   - Horizontal edges are bounded by `pathInt_diff_homotopy_le` + uniform derivative bound from
     `hLF.meanValue` on unit balls around `(a', t)` and `(b', t)`.
   - The Hamiltonian term `(1/2π) d_X H(∂_s u)` is controlled by `ham_time_variation_bound` +
     uniform continuity of `σ.hamiltonian` on compact `Δⁿ × X × S¹`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal
open Set Filter Metric MeasureTheory intervalIntegral

private local instance instT2SpaceReal : T2Space ℝ :=
  ⟨fun {x y} hxy => by
    have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hxy))
    refine ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos, Metric.mem_ball_self hpos,
      Set.disjoint_left.2 fun z hzx hzy => ?_⟩
    have h1 := Metric.mem_ball.1 hzx
    have h2 := Metric.mem_ball.1 hzy
    have htri := dist_triangle x z y
    rw [dist_comm x z, Real.dist_eq x y] at htri
    linarith only [h1, h2, htri]⟩

private local instance instLocallyCompactSpaceReal : LocallyCompactSpace ℝ :=
  ⟨fun x s hs => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2), Icc_mem_nhds (by linarith only [hε]) (by linarith only [hε]),
      fun y hy => hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith only [hy.1, hε], by linarith only [hy.2, hε]⟩),
      isCompact_Icc⟩⟩

private local instance instIsLocallyFiniteMeasureVolumeReal : IsLocallyFiniteMeasure (volume : Measure ℝ) :=
  ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩⟩

private local instance instSigmaFiniteVolumeReal : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨{ set := fun n => Set.Icc (-(n : ℝ)) (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      spanning := Set.iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, by rw [abs_lt] at hn; exact ⟨by linarith only [hn.1], by linarith only [hn.2]⟩⟩ }⟩⟩

private local instance instSFiniteVolumeReal : SFinite (volume : Measure ℝ) :=
  inferInstance

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BreakingStokes

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
  (chartD chartDi)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (contMDiffAt_chart_symm)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
  (chartEquiv)
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Uniform finite `r`-net covering a compact metric space `X`. -/
lemma exists_finite_net [CompactSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset X, ∀ x : X, ∃ y ∈ S, dist x y < r := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun y : X => Metric.ball y r)
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨S, fun x => ?_⟩
  obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ x))
  exact ⟨y, hyS, Metric.mem_ball.1 hxy⟩

/-- Uniform partition of `[0, 2π]` into `K ≥ 1` equal steps such that EVERY uncapped orbit
`γ : UncappedOrbit σ v` moves distance `< r₀` on every subinterval `[2π j / K, 2π (j+1) / K]`. -/
theorem uncappedOrbit_uniform_partition (σ : AN.FloerHamiltonianSimplex M.symp n)
    (g : Mesh.Good E X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ K : ℕ, 0 < K ∧
      ∀ (v : Fin (n + 1)) (γ : UncappedOrbit σ v) (t₁ t₂ : ℝ),
        t₁ ≤ t₂ → t₂ - t₁ ≤ 2 * Real.pi / (K : ℝ) →
        dist (γ.angleLoop (t₂ : AN.AngleCircle)) (γ.angleLoop (t₁ : AN.AngleCircle)) < r₀ := by
  haveI : CompactSpace X := M.compact
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let d : ℝ := min r₀ (g.ℓ / 2)
  have hd : 0 < d := lt_min hr₀ (half_pos g.ℓpos)
  obtain ⟨S, hS⟩ := exists_finite_net (X := X) (half_pos hd)
  -- For each `y ∈ S`, bound `‖chartD X_H‖ ≤ C_X y` on `K_y := closedBall (chart p p) (3/4 r p)`,
  -- and find `ρ_y > 0` so `dist x y < d / 2` and `‖a - chart p x‖ < ρ_y` ⇒ `a ∈ K_y` and `dist (chart.symm a) x < d / 2`.
  have hloc : ∀ y : X, ∃ (C_y ρ_y : ℝ), 0 ≤ C_y ∧ 0 < ρ_y ∧
      (∀ (p_s : AN.FloerSimplex n) (a : E), a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
        ∀ τ : AN.FloerTime,
          ‖chartD 𝓘(ℝ, E) (g.idx y) ((chartAt E (g.idx y)).symm a)
            (AN.hamiltonianField M.symp (fun z => σ.hamiltonian p_s z τ) ((chartAt E (g.idx y)).symm a))‖ ≤ C_y) ∧
      (∀ (x : X), dist x y < d / 2 → ∀ a : E, ‖a - chartAt E (g.idx y) x‖ < ρ_y →
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) ∧
        dist ((chartAt E (g.idx y)).symm a) x < d / 2) := by
    intro y
    set p := g.idx y
    let K_y : Set E := Metric.closedBall (chartAt E p p) (3 * g.r p / 4)
    have hKy_sub : K_y ⊆ (chartAt E p).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)
    obtain ⟨_, _, C_y, _, _, _, hCy_nn, _, _, _, hCy⟩ :=
      chart_tame_and_ham_bounds σ p (isCompact_closedBall _ _) hKy_sub
    -- Uniform continuity of `(chartAt E p).symm` on compact `K_y`:
    have hcont_symm : ContinuousOn (chartAt E p).symm K_y :=
      (chartAt E p).continuousOn_symm.mono hKy_sub
    have huc := (isCompact_closedBall (chartAt E p p) (3 * g.r p / 4)).uniformContinuousOn_of_continuous hcont_symm
    obtain ⟨ρ₁, hρ₁, hρ₁_map⟩ := Metric.uniformContinuousOn_iff.1 huc (d / 2) (half_pos hd)
    let ρ_y : ℝ := min ρ₁ (g.r p / 4)
    have hρy_pos : 0 < ρ_y := lt_min hρ₁ (by linarith only [g.rpos p])
    refine ⟨C_y, ρ_y, hCy_nn, hρy_pos, hCy, fun x hx a ha => ?_⟩
    have hxl : dist x y < g.ℓ := lt_of_lt_of_le hx (by
      have : d ≤ g.ℓ / 2 := min_le_right _ _; linarith only [this, g.ℓpos])
    have hnear := g.near y x hxl
    have hcx_K : chartAt E p x ∈ K_y := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hnear
      linarith only [hnear.2, g.rpos p]
    have ha_K : a ∈ K_y := by
      rw [Metric.mem_closedBall]
      have htri := dist_triangle a (chartAt E p x) (chartAt E p p)
      have h1 : dist a (chartAt E p x) < g.r p / 4 := by
        rw [dist_eq_norm]; exact lt_of_lt_of_le ha (min_le_right _ _)
      have h2 : dist (chartAt E p x) (chartAt E p p) < g.r p / 2 := Metric.mem_ball.1 hnear.2
      linarith only [htri, h1, h2]
    refine ⟨ha_K, ?_⟩
    have hdist_a : dist a (chartAt E p x) < ρ₁ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le ha (min_le_left _ _)
    have hmap := hρ₁_map a ha_K (chartAt E p x) hcx_K hdist_a
    rwa [(chartAt E p).left_inv hnear.1] at hmap
  choose C_y ρ_y hCy_nn hρy_pos hCy hρy using hloc
  let C_max : ℝ := ∑ y ∈ S, C_y y
  have hCmax_nn : 0 ≤ C_max := Finset.sum_nonneg fun y _ => hCy_nn y
  -- Uniform `ρ_min > 0` across `S` (or `1` if `S` empty, i.e., `X = Empty`).
  obtain ⟨ρ_min, hρmin_pos, hρmin⟩ : ∃ ρ_min > 0, ∀ y ∈ S, ρ_min ≤ ρ_y y := by
    by_cases hSne : S.Nonempty
    · refine ⟨S.inf' hSne ρ_y, (Finset.lt_inf'_iff hSne).2 fun y _ => hρy_pos y,
        fun y hy => Finset.inf'_le ρ_y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (C_max / ρ_min + 1)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  refine ⟨K, hK_pos, fun v γ t₁ t₂ ht₁₂ hstep => ?_⟩
  -- Snap `γ.angleLoop t₁` to `y ∈ S` with `dist (γ.angleLoop t₁) y < d / 2`.
  let loopR : ℝ → X := fun t => γ.angleLoop (t : AN.AngleCircle)
  obtain ⟨y, hyS, hy_dist⟩ := hS (loopR t₁)
  have hCy_le : C_y y ≤ C_max := Finset.single_le_sum (fun z _ => hCy_nn z) hyS
  have hρ_le : ρ_min ≤ ρ_y y := hρmin y hyS
  -- Show `∀ t ∈ [t₁, t₂], dist (loopR t) (loopR t₁) < d / 2` (hence `< d ≤ r₀`) by first-exit-time!
  have hloop_cont : Continuous loopR := by
    have heq : loopR = fun t : ℝ => γ.loop ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
      funext t
      unfold loopR UncappedOrbit.angleLoop
      congr 1
      -- `AN.unitCircleToAngle.symm (t : AngleCircle) = ((t / 2π : ℝ) : FloerTime)`!
      apply AN.unitCircleToAngle.injective
      rw [AN.unitCircleToAngle.apply_symm_apply]
      unfold AN.unitCircleToAngle
      simp only [AddCircle.equivAddCircle, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        QuotientAddGroup.map_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      field_simp [Real.pi_ne_zero]
    rw [heq]
    exact γ.smooth.continuous.comp (continuous_id.div_const (2 * Real.pi))
  suffices hstay : ∀ t ∈ Set.Icc t₁ t₂, dist (loopR t) (loopR t₁) < d / 2 by
    have hlt := hstay t₂ ⟨ht₁₂, le_rfl⟩
    have hd_le : d ≤ r₀ := min_le_left _ _
    linarith only [hlt, hd_le, hd]
  by_contra hfail
  push_neg at hfail
  -- Let `A := {t ∈ [t₁, t₂] | d / 2 ≤ dist (loopR t) (loopR t₁)}`: nonempty compact, hence has minimum `t_*`!
  let A : Set ℝ := {t ∈ Set.Icc t₁ t₂ | d / 2 ≤ dist (loopR t) (loopR t₁)}
  have hA_ne : A.Nonempty := by
    obtain ⟨t, ht, hge⟩ := hfail; exact ⟨t, ht, hge⟩
  have hA_closed : IsClosed A :=
    isClosed_Icc.inter (isClosed_le continuous_const (hloop_cont.dist continuous_const))
  have hA_comp : IsCompact A := isCompact_Icc.of_isClosed_subset hA_closed fun _ h => h.1
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ := hA_comp.exists_isMinOn hA_ne continuousOn_id
  have ht1_lt : t₁ < t_star := by
    rcases ht_star_mem.1.1.eq_or_lt with rfl | hlt
    · have h0 : d / 2 ≤ dist (loopR t₁) (loopR t₁) := ht_star_mem.2
      rw [dist_self] at h0; linarith only [h0, hd]
    · exact hlt
  -- For EVERY `t ∈ [t₁, t_star]`, `dist (loopR t) (loopR t₁) ≤ d / 2` (by continuity at `t_star` and minimality on `[t₁, t_star)`),
  -- hence `dist (loopR t) y < d ≤ g.ℓ / 2 < g.ℓ`, so `chartAt E (g.idx y) (loopR t) ∈ K_y`!
  set p := g.idx y
  have hdist_y : ∀ t ∈ Set.Icc t₁ t_star, dist (loopR t) y < g.ℓ := by
    intro t ht
    have hle : dist (loopR t) (loopR t₁) ≤ d / 2 := by
      rcases ht.2.eq_or_lt with hteq | hlt
      · rw [hteq]
        -- By continuity of `t ↦ dist (loopR t) (loopR t₁)` from the left at `t_star`:
        have hlt_left : ∀ s ∈ Set.Ico t₁ t_star, dist (loopR s) (loopR t₁) < d / 2 := fun s hs => by
          by_contra hge; push_neg at hge
          have hsA : s ∈ A := ⟨⟨hs.1, hs.2.le.trans ht_star_mem.1.2⟩, hge⟩
          exact not_le.2 hs.2 (ht_star_min hsA)
        -- Take limit as `s → t_star⁻` along `s_m = t_star - (t_star - t₁) / (m + 1)`.
        have hseq_lim : Tendsto (fun m : ℕ => t_star - (t_star - t₁) / ((m : ℝ) + 1)) atTop (𝓝 t_star) := by
          have h0 : Tendsto (fun m : ℕ => (t_star - t₁) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
            have h00 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h01 := h00.const_mul (t_star - t₁)
            rw [mul_zero] at h01
            exact h01.congr fun m => by rw [mul_one_div]
          have h1 := (tendsto_const_nhds (x := t_star)).sub h0
          rwa [sub_zero] at h1
        have hdist_lim : Tendsto (fun m : ℕ => dist (loopR (t_star - (t_star - t₁) / ((m : ℝ) + 1))) (loopR t₁))
            atTop (𝓝 (dist (loopR t_star) (loopR t₁))) :=
          ((hloop_cont.dist continuous_const).continuousAt.tendsto).comp hseq_lim
        refine le_of_tendsto hdist_lim (Filter.Eventually.of_forall fun m => (hlt_left _ ⟨?_, ?_⟩).le)
        · have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have h2 : (t_star - t₁) / ((m : ℝ) + 1) ≤ t_star - t₁ := div_le_self (sub_pos.2 ht1_lt).le h1
          linarith only [h2]
        · have hpos : 0 < (t_star - t₁) / ((m : ℝ) + 1) := div_pos (sub_pos.2 ht1_lt) (by positivity)
          linarith only [hpos]
      · by_contra hgt; push_neg at hgt
        exact not_le.2 hlt (ht_star_min ⟨⟨ht.1, hlt.le.trans ht_star_mem.1.2⟩, hgt.le⟩)
    have htri := dist_triangle (loopR t) (loopR t₁) y
    have hd_le : d ≤ g.ℓ / 2 := min_le_right _ _
    linarith only [htri, hle, hy_dist, hd_le, g.ℓpos]
  -- Now bound `‖chartAt E p (loopR t_star) - chartAt E p (loopR t₁)‖ ≤ (C_y y / (2π)) * (t_star - t₁) < ρ_y y`!
  let c_loop : ℝ → E := fun t => chartAt E p (loopR t)
  have hderiv_le : ∀ t ∈ Set.Icc t₁ t_star, ∃ w : E, HasDerivAt c_loop w t ∧ ‖w‖ ≤ C_y y / (2 * Real.pi) := by
    intro t ht
    have hnear := g.near y (loopR t) (hdist_y t ht)
    have hK_mem : chartAt E p (loopR t) ∈ Metric.closedBall (chartAt E p p) (3 * g.r p / 4) := by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hnear
      linarith only [hnear.2, g.rpos p]
    -- Compute derivative of `c_loop t = chartAt E p (γ.loop ((t / 2π : ℝ) : FloerTime))`:
    have heq_fun : loopR = fun s : ℝ => γ.loop ((s / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
      funext s; unfold loopR UncappedOrbit.angleLoop; congr 1
      apply AN.unitCircleToAngle.injective; rw [AN.unitCircleToAngle.apply_symm_apply]
      unfold AN.unitCircleToAngle
      simp only [AddCircle.equivAddCircle, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        QuotientAddGroup.map_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1; field_simp [Real.pi_ne_zero]
    have hode := γ.ode (t / (2 * Real.pi))
    have hscale_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / (2 * Real.pi)) t :=
      (differentiableAt_id.div_const (2 * Real.pi)).mdifferentiableAt
    have hloop_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t := by
      rw [heq_fun]
      change MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((fun s : ℝ => γ.loop (s : AN.FloerTime)) ∘ (fun s : ℝ => s / (2 * Real.pi))) t
      exact hode.1.comp t hscale_md
    have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (loopR t) :=
      (contMDiffAt_extChartAt' (n := ∞) hnear.1).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c_loop t := hch_md.comp t hloop_md
    have hc_deriv : HasDerivAt c_loop (fderiv ℝ c_loop t (1 : ℝ)) t :=
      (mdifferentiableAt_iff_differentiableAt.1 hc_md).hasFDerivAt.hasDerivAt
    refine ⟨fderiv ℝ c_loop t (1 : ℝ), hc_deriv, ?_⟩
    have hchain1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c_loop t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (loopR t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t) :=
      mfderiv_comp t hch_md hloop_md
    have hchain2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t (1 : ℝ) =
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z (((t / (2 * Real.pi) : ℝ) : AN.FloerTime)))
          (loopR t) := by
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ.loop (s : AN.FloerTime)) (t / (2 * Real.pi))).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / (2 * Real.pi)) t) := by
        rw [heq_fun]
        exact mfderiv_comp t (g := fun s : ℝ => γ.loop (s : AN.FloerTime)) (f := fun s : ℝ => s / (2 * Real.pi)) hode.1 hscale_md
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / (2 * Real.pi)) t (1 : ℝ) = 1 / (2 * Real.pi) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun s : ℝ => s / (2 * Real.pi)) t (1 : ℝ) = 1 / (2 * Real.pi)
        rw [fderiv_deriv]
        exact ((hasDerivAt_id t).div_const (2 * Real.pi)).deriv
      have h1_ev := DFunLike.congr_fun h1 (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ.loop (s : AN.FloerTime)) (t / (2 * Real.pi))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s / (2 * Real.pi)) t (1 : ℝ)) at h1_ev
      have hsm_one : (1 / (2 * Real.pi) : ℝ) = (1 / (2 * Real.pi) : ℝ) • (1 : ℝ) := by simp
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ.loop (s : AN.FloerTime)) (t / (2 * Real.pi)) (1 / (2 * Real.pi)) =
          (1 / (2 * Real.pi)) • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ.loop (s : AN.FloerTime)) (t / (2 * Real.pi)) (1 : ℝ) := by
        conv_lhs => rw [hsm_one]
        exact _root_.map_smul _ _ _
      rw [h1_ev, h2, h3, hode.2]
      have hl : (fun s : ℝ => γ.loop (s : AN.FloerTime)) (t / (2 * Real.pi)) = loopR t := by rw [heq_fun]
      rw [hl]
    have hch1_ev := DFunLike.congr_fun hchain1 (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hch1_ev
    change fderiv ℝ c_loop t (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (loopR t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) loopR t (1 : ℝ)) at hch1_ev
    have hvec : fderiv ℝ c_loop t (1 : ℝ) =
        (1 / (2 * Real.pi)) • chartD 𝓘(ℝ, E) p (loopR t)
          (AN.hamiltonianField M.symp
            (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z (((t / (2 * Real.pi) : ℝ) : AN.FloerTime)))
            (loopR t)) := by
      rw [hch1_ev, hchain2, _root_.map_smul]; rfl
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    have hbd := hCy y (AN.FloerSimplex.vertex v) (chartAt E p (loopR t)) hK_mem ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
    rw [(chartAt E p).left_inv hnear.1] at hbd
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hbd hpi.le
  -- Apply MVT (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) on `[t₁, t_star]`:
  have hmvt : ‖c_loop t_star - c_loop t₁‖ ≤ (C_y y / (2 * Real.pi)) * ‖t_star - t₁‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := c_loop) (f' := deriv c_loop) (fun t ht => ?_) (fun t ht => ?_)
      (convex_Icc t₁ t_star) ⟨le_rfl, ht1_lt.le⟩ ⟨ht1_lt.le, le_rfl⟩
    · obtain ⟨w, hw, _⟩ := hderiv_le t ht
      rw [hw.deriv]; exact hw.hasDerivWithinAt
    · obtain ⟨w, hw, hbd⟩ := hderiv_le t ht
      rw [hw.deriv]; exact hbd
  have hnorm_lt : ‖c_loop t_star - c_loop t₁‖ < ρ_y y := by
    have hlen : ‖t_star - t₁‖ ≤ 2 * Real.pi / (K : ℝ) := by
      rw [Real.norm_of_nonneg (sub_nonneg.2 ht1_lt.le)]
      linarith only [ht_star_mem.1.2, hstep]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_pos
    have h1 : (C_y y / (2 * Real.pi)) * ‖t_star - t₁‖ ≤ C_max / (K : ℝ) := by
      calc (C_y y / (2 * Real.pi)) * ‖t_star - t₁‖
          ≤ (C_y y / (2 * Real.pi)) * (2 * Real.pi / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hlen (div_nonneg (hCy_nn y) hpi.le)
        _ = C_y y / (K : ℝ) := by field_simp [hpi.ne', hK_real.ne']
        _ ≤ C_max / (K : ℝ) := div_le_div_of_nonneg_right hCy_le hK_real.le
    have h2 : C_max / (K : ℝ) < ρ_min := by
      rw [div_lt_iff₀ hK_real]
      have h3 := (div_lt_iff₀ hρmin_pos).1 (show C_max / ρ_min < (K : ℝ) by linarith only [hK])
      linarith only [h3]
    linarith only [hmvt, h1, h2, hρ_le]
  have hclose := (hρy y (loopR t₁) hy_dist (c_loop t_star) hnorm_lt).2
  have hinv_star : (chartAt E p).symm (c_loop t_star) = loopR t_star :=
    (chartAt E p).left_inv (g.near y (loopR t_star) (hdist_y t_star ⟨ht1_lt.le, le_rfl⟩)).1
  rw [hinv_star] at hclose
  linarith only [hclose, ht_star_mem.2]

/-- Convert a `FloerLocalFacts.meanValue` energy-density bound on a cylinder strip into a uniform
chart-coordinate `t`-derivative bound `‖deriv (fun t => chartAt E p (u (t, s))) t‖ ≤ M_d`! -/
lemma chart_t_deriv_bound_of_meanValue {σ : AN.FloerHamiltonianSimplex M.symp n}
    {g : Mesh.Good E X} {y : X} {c_tame C_X : ℝ} (hc_pos : 0 < c_tame) (_hCX_nn : 0 ≤ C_X)
    (htame : ∀ (p_s : AN.FloerSimplex n) (a : E),
      a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
      ∀ (w : E), c_tame * ‖w‖ ^ 2 ≤
        M.symp.omega ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)
          ((σ.almostComplex p_s).endo ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)))
    (hCX : ∀ (p_s : AN.FloerSimplex n) (a : E),
      a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
      ∀ (τ : AN.FloerTime),
        ‖chartD 𝓘(ℝ, E) (g.idx y) ((chartAt E (g.idx y)).symm a)
          (AN.hamiltonianField M.symp (fun z => σ.hamiltonian p_s z τ) ((chartAt E (g.idx y)).symm a))‖ ≤ C_X)
    {ℓ : ℝ → AN.FloerSimplex n} {u : AN.Cylinder → X} {a b s t : ℝ}
    (hs : a < s ∧ s < b)
    (hu : IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re)) {w : ℂ | a < w.re ∧ w.re < b})
    (hdist : dist (u ((t : AN.AngleCircle), s)) y < g.ℓ)
    {B_dens : ℝ} (_hB_nn : 0 ≤ B_dens)
    (hdens : rescaledFloerDensity σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re)) ((s : ℂ) + (t : ℂ) * Complex.I) ≤ B_dens) :
    ‖deriv (fun t' : ℝ => chartAt E (g.idx y) (u ((t' : AN.AngleCircle), s))) t‖ ≤
      Real.sqrt (B_dens / c_tame) + C_X / (2 * Real.pi) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  set p := g.idx y
  set uC : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw₀_re : w₀.re = s := by simp [w₀]
  have hw₀_im : w₀.im = t := by simp [w₀]
  have hw₀_mem : w₀ ∈ {w : ℂ | a < w.re ∧ w.re < b} := by simp [hw₀_re, hs]
  have huC_w₀ : uC w₀ = u ((t : AN.AngleCircle), s) := by simp [uC, hw₀_re, hw₀_im]
  have hnear := g.near y (uC w₀) (huC_w₀ ▸ hdist)
  have hK_mem : chartAt E p (uC w₀) ∈ Metric.closedBall (chartAt E p p) (3 * g.r p / 4) := by
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hnear; linarith only [hnear.2, g.rpos p]
  -- Compute `deriv (fun t' => chartAt E p (u ((t' : AngleCircle), s))) t = chartD p (uC w₀) (mfderiv uC w₀ I)`.
  have hopen_strip : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
    (hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀_mem)).mdifferentiableAt (by simp)
  have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀) :=
    (contMDiffAt_extChartAt' (n := ∞) hnear.1).mdifferentiableAt (by simp)
  let ι : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
  have hι_deriv : HasDerivAt ι Complex.I t := by
    have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.const_add (s : ℂ)
  have hι_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t := hι_deriv.differentiableAt.mdifferentiableAt
  have hfun_eq : (fun t' : ℝ => chartAt E p (u ((t' : AN.AngleCircle), s))) = ((chartAt E p) ∘ uC) ∘ ι := by
    funext t'; simp [uC, ι]
  have hderiv_eq : deriv (fun t' : ℝ => chartAt E p (u ((t' : AN.AngleCircle), s))) t =
      chartD 𝓘(ℝ, E) p (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I) := by
    rw [hfun_eq]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((chartAt E p) ∘ uC) ∘ ι) t =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E p) ∘ uC) w₀).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t) :=
      mfderiv_comp t (hch_md.comp w₀ huC_md) hι_md
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E p) ∘ uC) w₀ =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀) :=
      mfderiv_comp w₀ hch_md huC_md
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t (1 : ℝ) = Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ ι t (1 : ℝ) = Complex.I
      rw [fderiv_deriv]; exact hι_deriv.deriv
    have h4 := DFunLike.congr_fun h1 (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h4
    change fderiv ℝ (((chartAt E p) ∘ uC) ∘ ι) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E p) ∘ uC) w₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι t (1 : ℝ)) at h4
    rw [fderiv_deriv, h3, h2] at h4
    exact h4
  rw [hderiv_eq]
  -- Split `∂_t u = vt + (1 / 2π) X_H`, where `ω(vt, J vt) = rescaledFloerDensity ≤ B_dens`!
  set H := fun z => σ.hamiltonian (ℓ s) z (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
  set XH := AN.hamiltonianField M.symp H (uC w₀)
  set vt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I - (1 / (2 * Real.pi)) • XH
  have hsplit : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I = vt + (1 / (2 * Real.pi)) • XH := by
    simp only [vt]; abel
  rw [hsplit, map_add, _root_.map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Bound `‖chartD p (uC w₀) vt‖ ≤ √(B_dens / c_tame)` using `htame` and `ω(vt, J vt) = rescaledFloerDensity`!
    have heq := hu.2 w₀ hw₀_mem
    simp only [hw₀_re, hw₀_im, zero_add, one_mul] at heq
    set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)
    set J := (σ.almostComplex (ℓ s)).endo (uC w₀)
    have hvt_eq : vt = J vs := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I - (1 / (2 * Real.pi)) • XH = J vs
      rw [← heq]; abel
    have hω_vt : M.symp.omega (uC w₀) vt (J vt) = rescaledFloerDensity σ ℓ 0 1 uC w₀ := by
      have h1 := (rescaledFloerDensity_eq_symp_add_ham hu hw₀_mem).1
      rw [h1, hvt_eq, (σ.almostComplex (ℓ s)).sq (uC w₀) vs, map_neg, M.symp.skew, neg_neg]
      simp [hw₀_re, J, vs]
    set w_vt := chartD 𝓘(ℝ, E) p (uC w₀) vt
    have has : uC w₀ ∈ (extChartAt 𝓘(ℝ, E) p).source := by rw [extChartAt_source]; exact hnear.1
    have hinv_vt : chartDi 𝓘(ℝ, E) p (chartAt E p (uC w₀)) w_vt = vt :=
      (chartEquiv 𝓘(ℝ, E) p has).symm_apply_apply vt
    have ht1 := htame (ℓ s) (chartAt E p (uC w₀)) hK_mem w_vt
    rw [(chartAt E p).left_inv hnear.1, hinv_vt, hω_vt] at ht1
    have hsq : ‖w_vt‖ ^ 2 ≤ B_dens / c_tame := (le_div_iff₀ hc_pos).2 (by linarith only [ht1, hdens])
    rw [← Real.sqrt_sq (norm_nonneg w_vt)]
    exact Real.sqrt_le_sqrt hsq
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)), one_div, inv_mul_eq_div]
    have h1 := hCX (ℓ s) (chartAt E p (uC w₀)) hK_mem ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
    rw [(chartAt E p).left_inv hnear.1] at h1
    exact div_le_div_of_nonneg_right h1 (by positivity)

set_option maxHeartbeats 800000 in
/-- Small breaking-neck Floer energy bound on a long cylinder near a vertex `v : Fin (n + 1)`:
there exists a **fixed** energy threshold `δ_E > 0` (independent of `ε`) such that for any
`ε > 0`, there exist `δ_m > 0`, an open `W ∋ vertex v`, and `T > 0` such that any solved
Floer cylinder on `(a, b)` with `ℓ ∈ W`, total Floer energy `≤ δ_E`, Morse variation on
`[a + T, b - T]` at most `δ_m`, and `a + T < b - T` has Floer energy on `(a + T, b - T)` at most `ε`! -/
theorem breaking_neck_energy_small (σ : AN.FloerHamiltonianSimplex M.symp n)
    (hLF : FloerLocalFacts σ) (v : Fin (n + 1)) :
    ∃ δ_E : ℝ, 0 < δ_E ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (δ_m : ℝ) (W : Set (AN.FloerSimplex n)) (T : ℝ),
          0 < δ_m ∧ IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧ 0 < T ∧
          ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
            (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
            IsRescaledMorsePath 1 ℓ →
            IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
              {w : ℂ | a < w.re ∧ w.re < b} →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ_E →
            ∫ s in (a + T)..(b - T), morseVelocityNorm ℓ s ≤ δ_m →
            a + T < b - T →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (a + T) (b - T),
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal ε := by
  haveI : CompactSpace X := M.compact
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  -- Step 1: Uniform cover, constants, and orbit partition.
  obtain ⟨g, _⟩ := Mesh.exists_good E X 1 zero_lt_one
  obtain ⟨δ_bn, W_bn, hδ_bn_pos, hW_bn_open, hv_W_bn, hbn_close, _, _⟩ := hLF.breakingNeck v
  obtain ⟨δ_mv, C_mv, hδ_mv_pos, hC_mv_nn, hmv⟩ := hLF.meanValue
  obtain ⟨C_Δ, hCΔ_nn, hΔ_var⟩ := ham_time_variation_bound σ
  let r_net0 : ℝ := min (g.δ / 8) (g.δ₁ / 4)
  have hr_net0_pos : 0 < r_net0 := lt_min (by linarith only [g.δpos]) (by linarith only [g.δ₁pos])
  -- For each `y : X`, choose `ρ_y' > 0` and `r_y > 0` so `ball y (2 * r_y)` maps into the convex ball
  -- `ball (chartAt E (g.idx y) y) ρ_y' ⊆ closedBall (chart p p) (3/4 r p) ∩ closedBall (chart p y) (g.ρ / 2)`
  -- whose `(chartAt E p).symm`-image lies inside `ball y g.δ₁`!
  have hgood_ball : ∀ y : X, ∃ (r_y ρ_y' : ℝ), 0 < r_y ∧ r_y ≤ r_net0 ∧ 0 < ρ_y' ∧
      (∀ a ∈ Metric.ball (chartAt E (g.idx y) y) ρ_y',
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) ∧
        a ∈ Metric.closedBall (chartAt E (g.idx y) y) (g.ρ / 2) ∧
        dist ((chartAt E (g.idx y)).symm a) y < g.δ₁) ∧
      (∀ x : X, dist x y < 2 * r_y → chartAt E (g.idx y) x ∈ Metric.ball (chartAt E (g.idx y) y) ρ_y') := by
    intro y
    set p := g.idx y
    have hy_near := g.near y y (by rw [dist_self]; exact g.ℓpos)
    have hy_tgt : chartAt E p y ∈ (chartAt E p).target := (chartAt E p).map_source hy_near.1
    have hcont_symm : ContinuousAt (chartAt E p).symm (chartAt E p y) :=
      (chartAt E p).continuousAt_symm hy_tgt
    have hsymm_y : (chartAt E p).symm (chartAt E p y) = y := (chartAt E p).left_inv hy_near.1
    obtain ⟨ρ₁, hρ₁, hρ₁_map⟩ := Metric.continuousAt_iff.1 hcont_symm g.δ₁ g.δ₁pos
    let ρ_y' : ℝ := min (min ρ₁ (g.ρ / 2)) (g.r p / 4)
    have hρy'_pos : 0 < ρ_y' := lt_min (lt_min hρ₁ (half_pos g.ρpos)) (by linarith only [g.rpos p])
    have hcont_ch : ContinuousAt (chartAt E p) y := (chartAt E p).continuousAt hy_near.1
    obtain ⟨r₁, hr₁, hr₁_map⟩ := Metric.continuousAt_iff.1 hcont_ch ρ_y' hρy'_pos
    let r_y : ℝ := min (r₁ / 2) r_net0
    have hry_pos : 0 < r_y := lt_min (half_pos hr₁) hr_net0_pos
    refine ⟨r_y, ρ_y', hry_pos, min_le_right _ _, hρy'_pos, fun a ha => ?_, fun x hx => ?_⟩
    · have ha1 : dist a (chartAt E p y) < ρ₁ := lt_of_lt_of_le (Metric.mem_ball.1 ha)
        ((min_le_left _ _).trans (min_le_left _ _))
      have ha2 : dist a (chartAt E p y) ≤ g.ρ / 2 := le_of_lt (lt_of_lt_of_le (Metric.mem_ball.1 ha)
        ((min_le_left _ _).trans (min_le_right _ _)))
      have ha3 : dist a (chartAt E p y) < g.r p / 4 := lt_of_lt_of_le (Metric.mem_ball.1 ha) (min_le_right _ _)
      refine ⟨?_, ha2, ?_⟩
      · rw [Metric.mem_closedBall]
        have htri := dist_triangle a (chartAt E p y) (chartAt E p p)
        have hny : dist (chartAt E p y) (chartAt E p p) < g.r p / 2 := Metric.mem_ball.1 hy_near.2
        linarith only [htri, ha3, hny]
      · have := hρ₁_map ha1; rwa [hsymm_y] at this
    · have hxr₁ : dist x y < r₁ := by
        have : r_y ≤ r₁ / 2 := min_le_left _ _
        linarith only [hx, this]
      exact Metric.mem_ball.2 (hr₁_map hxr₁)
  choose r_y ρ_y' hry_pos hry_le hρy'_pos hρy'_prop hry_map using hgood_ball
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun y : X => Metric.ball y (r_y y / 2))
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos (hry_pos x))⟩)
  obtain ⟨r_net, hr_net_pos, hr_net_le⟩ : ∃ r_net > 0, r_net ≤ r_net0 ∧ ∀ y ∈ S, r_net ≤ r_y y / 2 := by
    by_cases hSne : S.Nonempty
    · refine ⟨min r_net0 (S.inf' hSne fun y => r_y y / 2),
        lt_min hr_net0_pos ((Finset.lt_inf'_iff hSne).2 fun y _ => half_pos (hry_pos y)),
        min_le_left _ _, fun y hy => (min_le_right _ _).trans (Finset.inf'_le (fun y => r_y y / 2) hy)⟩
    · exact ⟨r_net0, hr_net0_pos, le_rfl, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  have hS : ∀ x : X, ∃ y ∈ S, dist x y < r_y y / 2 := fun x => by
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.1 (hS_cov (Set.mem_univ x))
    exact ⟨y, hyS, Metric.mem_ball.1 hxy⟩
  obtain ⟨K, hK_pos, hK_part⟩ := uncappedOrbit_uniform_partition σ g hr_net_pos
  -- Per-center uniform constants for `y ∈ S` (`p = g.idx y`, `K_y = closedBall (chart p p) (3/4 r p)`).
  have hchart_const : ∀ y : X, ∃ (c_t C_X B_ω B_lam : ℝ),
      0 < c_t ∧ 0 ≤ C_X ∧ 0 ≤ B_ω ∧ 0 ≤ B_lam ∧
      (∀ (p_s : AN.FloerSimplex n) (a : E),
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
        ∀ (w : E), c_t * ‖w‖ ^ 2 ≤
          M.symp.omega ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)
            ((σ.almostComplex p_s).endo ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w))) ∧
      (∀ (p_s : AN.FloerSimplex n) (a : E),
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
        ∀ (τ : AN.FloerTime),
          ‖chartD 𝓘(ℝ, E) (g.idx y) ((chartAt E (g.idx y)).symm a)
            (AN.hamiltonianField M.symp (fun z => σ.hamiltonian p_s z τ) ((chartAt E (g.idx y)).symm a))‖ ≤ C_X) ∧
      (∀ a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4),
        ‖Target.form M (g.idx y) a‖ ≤ B_ω ∧ ‖Target.one M (g.idx y) a‖ ≤ B_lam) := by
    intro y
    set p := g.idx y
    let K_y : Set E := Metric.closedBall (chartAt E p p) (3 * g.r p / 4)
    have hKy_sub : K_y ⊆ (chartAt E p).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)
    obtain ⟨c_t, _, C_X, _, hc_pos, _, hCX_nn, _, htame, _, hCX⟩ :=
      chart_tame_and_ham_bounds σ p (isCompact_closedBall _ _) hKy_sub
    obtain ⟨B_ω0, hBω0⟩ := (isCompact_closedBall (chartAt E p p) (3 * g.r p / 4)).exists_bound_of_continuousOn
      ((Target.form_smooth M p).continuousOn.mono hKy_sub)
    let B_ω := max B_ω0 0
    have hBω_nn : 0 ≤ B_ω := le_max_right _ _
    let B_lam := B_ω * (3 * g.r p / 4)
    have hBlam_nn : 0 ≤ B_lam := mul_nonneg hBω_nn (by linarith only [g.rpos p])
    refine ⟨c_t, C_X, B_ω, B_lam, hc_pos, hCX_nn, hBω_nn, hBlam_nn, htame, hCX, fun a ha => ?_⟩
    refine ⟨(hBω0 a ha).trans (le_max_left _ _), ?_⟩
    have h1 := norm_prim_le (convex_closedBall (chartAt E p p) (3 * g.r p / 4))
      ((Target.form_smooth M p).continuousOn.mono hKy_sub) hBω_nn
      (fun z hz => (hBω0 z hz).trans (le_max_left _ _))
      (Metric.mem_closedBall_self (by linarith only [g.rpos p])) ha
    have hdist : ‖a - chartAt E p p‖ ≤ 3 * g.r p / 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    exact h1.trans (mul_le_mul_of_nonneg_left hdist hBω_nn)
  choose c_t C_X B_ω B_lam hct_pos hCX_nn hBω_nn hBlam_nn htame hCX hform_bd using hchart_const
  -- Uniform overlap transition derivative bound `B_tr` over pairs `(y, y') ∈ S ×ˢ S` with `dist y y' < g.δ`:
  have htr_const : ∀ y y' : X, dist y y' < g.δ → ∃ B_tr ≥ 0,
      ∀ a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) ∩
            Metric.closedBall (chartAt E (g.idx y) y) (g.ρ / 2),
        ‖fderiv ℝ (fun b => chartAt E (g.idx y') ((chartAt E (g.idx y)).symm b)) a‖ ≤ B_tr := by
    intro y y' hyy'
    set p := g.idx y
    set p' := g.idx y'
    let K_ov := Metric.closedBall (chartAt E p p) (3 * g.r p / 4) ∩ Metric.closedBall (chartAt E p y) (g.ρ / 2)
    have hKov_comp : IsCompact K_ov :=
      (isCompact_closedBall _ _).inter_right (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    have hKov_cont : ContinuousOn (fun a => fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) a) K_ov := by
      intro a ⟨ha1, ha2⟩
      have ha_Bx : a ∈ Target.Bx g y := Metric.closedBall_subset_ball (by linarith only [g.rpos p]) ha1
      have ha_W : a ∈ Target.Wx g y := ⟨Metric.closedBall_subset_ball (half_lt_self g.ρpos) ha2, ha_Bx⟩
      have hback := g.back y a ha_W.1 ha_W.2
      have hdist_y' : dist ((chartAt E p).symm a) y' < g.ℓ := by
        have htri := dist_triangle ((chartAt E p).symm a) y y'
        linarith only [htri, hback, hyy', g.ηle, g.δle, g.ℓpos]
      have hsm := Target.trans_smooth p p' (Target.Bx_target g y ha_Bx) (Target.near_source g y' _ hdist_y').1
      have hsm' : ContDiffAt ℝ ∞ (fun b => chartAt E p' ((chartAt E p).symm b)) a :=
        hsm.of_le (WithTop.coe_le_coe.2 le_top)
      exact (hsm'.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨B0, hB0⟩ := hKov_comp.exists_bound_of_continuousOn hKov_cont
    exact ⟨max B0 0, le_max_right _ _, fun a ha => (hB0 a ha).trans (le_max_left _ _)⟩
  obtain ⟨c_t_min, hct_min_pos, hct_min⟩ : ∃ c > 0, ∀ y ∈ S, c ≤ c_t y := by
    by_cases hSne : S.Nonempty
    · exact ⟨S.inf' hSne c_t, (Finset.lt_inf'_iff hSne).2 fun y _ => hct_pos y, fun y hy => Finset.inf'_le c_t hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  let C_X_max : ℝ := ∑ y ∈ S, C_X y
  let B_ω_max : ℝ := ∑ y ∈ S, B_ω y
  let B_lam_max : ℝ := ∑ y ∈ S, B_lam y
  have hCXm_nn : 0 ≤ C_X_max := Finset.sum_nonneg fun y _ => hCX_nn y
  have hBωm_nn : 0 ≤ B_ω_max := Finset.sum_nonneg fun y _ => hBω_nn y
  have hBlamm_nn : 0 ≤ B_lam_max := Finset.sum_nonneg fun y _ => hBlam_nn y
  classical
  let pairs := (S ×ˢ S).filter fun q : X × X => dist q.1 q.2 < g.δ
  let B_tr_fn : X × X → ℝ := fun q => if h : dist q.1 q.2 < g.δ then Classical.choose (htr_const q.1 q.2 h) else 0
  have hBtr_nn : ∀ q, 0 ≤ B_tr_fn q := fun q => by
    unfold B_tr_fn; split_ifs with h
    · exact (Classical.choose_spec (htr_const q.1 q.2 h)).1
    · exact le_rfl
  let B_tr_max : ℝ := ∑ q ∈ pairs, B_tr_fn q
  have hBtrm_nn : 0 ≤ B_tr_max := Finset.sum_nonneg fun q _ => hBtr_nn q
  let δ_en : ℝ := min δ_bn (δ_mv / 2)
  have hδen_pos : 0 < δ_en := lt_min hδ_bn_pos (half_pos hδ_mv_pos)
  refine ⟨δ_en, hδen_pos, fun {ε} hε => ?_⟩
  let B_dens : ℝ := C_mv * (4 * δ_en + 1)
  have hBdens_nn : 0 ≤ B_dens := mul_nonneg hC_mv_nn.le (by positivity)
  let M_d : ℝ := Real.sqrt (B_dens / c_t_min) + C_X_max / (2 * Real.pi)
  have hMd_nn : 0 ≤ M_d := by positivity
  let denom_H : ℝ := (K : ℝ) * (2 * B_lam_max + B_ω_max * M_d * (2 * Real.pi / (K : ℝ))) + 1
  let denom_V : ℝ := (K : ℝ) * (B_lam_max * (1 + B_tr_max)) + 1
  have hdenomH_pos : 0 < denom_H := by positivity
  have hdenomV_pos : 0 < denom_V := by positivity
  let ε_ch : ℝ := min (ε / (4 * denom_H)) (ε / (4 * denom_V))
  have hεch_pos : 0 < ε_ch := lt_min (by positivity) (by positivity)
  -- Uniform continuity of `chartAt E (g.idx y)` on compact `closedBall y (3 * r_y y / 2)` for each `y ∈ S`:
  have hch_uc : ∀ y : X, ∃ η_y > 0, ∀ x₁ x₂ : X,
      dist x₁ y ≤ 3 * r_y y / 2 → dist x₂ y ≤ 3 * r_y y / 2 → dist x₁ x₂ < 2 * η_y →
        ‖chartAt E (g.idx y) x₁ - chartAt E (g.idx y) x₂‖ ≤ ε_ch := by
    intro y
    set p := g.idx y
    have hcont : ContinuousOn (chartAt E p) (Metric.closedBall y (3 * r_y y / 2)) :=
      (chartAt E p).continuousOn.mono fun x hx => (g.near y x (by
        have h1 : dist x y ≤ 3 * r_y y / 2 := Metric.mem_closedBall.1 hx
        have h2 : r_y y ≤ g.δ₁ / 4 := (hry_le y).trans (min_le_right _ _)
        linarith only [h1, h2, g.δ₁le, g.ℓpos])).1
    have huc := (isCompact_closedBall y (3 * r_y y / 2)).uniformContinuousOn_of_continuous hcont
    obtain ⟨δ_u, hδu, hmap⟩ := Metric.uniformContinuousOn_iff.1 huc ε_ch hεch_pos
    exact ⟨δ_u / 2, half_pos hδu, fun x₁ x₂ h1 h2 h12 => by
      have := hmap x₁ (Metric.mem_closedBall.2 h1) x₂ (Metric.mem_closedBall.2 h2) (by linarith only [h12])
      rw [dist_eq_norm] at this; exact this.le⟩
  choose η_ch_y hηchy_pos hηchy using hch_uc
  obtain ⟨η_ch, hηch_pos, hηch⟩ : ∃ η_ch > 0, ∀ y ∈ S, η_ch ≤ η_ch_y y := by
    by_cases hSne : S.Nonempty
    · exact ⟨S.inf' hSne η_ch_y, (Finset.lt_inf'_iff hSne).2 fun y _ => hηchy_pos y,
        fun y hy => Finset.inf'_le η_ch_y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  -- Uniform continuity of `σ.hamiltonian` on compact `floerSimplex n ×ˢ X ×ˢ Icc 0 1`:
  obtain ⟨FH, hFH_sm, hFH_eq⟩ := σ.hamiltonian_smooth
  have hH_uc : ∃ (W_H : Set (AN.FloerSimplex n)) (η_H : ℝ),
      IsOpen W_H ∧ AN.FloerSimplex.vertex v ∈ W_H ∧ 0 < η_H ∧
      ∀ p₁ p₂ : AN.FloerSimplex n, p₁ ∈ W_H → p₂ ∈ W_H →
        ∀ x₁ x₂ : X, dist x₁ x₂ < 2 * η_H → ∀ τ : AN.FloerTime,
          |σ.hamiltonian p₁ x₁ τ - σ.hamiltonian p₂ x₂ τ| ≤ ε / 4 := by
    let K_H : Set ((Fin n → ℝ) × X × ℝ) := AN.floerSimplex n ×ˢ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    have hKH_comp : IsCompact K_H := (isCompact_floerSimplex n).prod (isCompact_univ.prod isCompact_Icc)
    have hFH_cont : ContinuousOn FH K_H := hFH_sm.continuousOn.mono fun q hq => ⟨hq.1, trivial⟩
    -- Use `UniformContinuousOn` on the compact metric space `(Fin n → ℝ) × X × ℝ`!
    have huc := hKH_comp.uniformContinuousOn_of_continuous hFH_cont
    obtain ⟨δ_H, hδH, hmap⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
    let W_H : Set (AN.FloerSimplex n) := {p | dist p.val (AN.FloerSimplex.vertex v).val < δ_H / 2}
    have hWH_open : IsOpen W_H := isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    have hv_WH : AN.FloerSimplex.vertex v ∈ W_H := by simp [W_H, half_pos hδH]
    refine ⟨W_H, δ_H / 2, hWH_open, hv_WH, half_pos hδH, fun p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁₂ τ => ?_⟩
    obtain ⟨t, ht_mem, ht_eq⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, (t : AN.FloerTime) = τ := by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective τ
      refine ⟨Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨Int.floor r, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
    rw [← ht_eq, ← hFH_eq p₁ x₁ t, ← hFH_eq p₂ x₂ t]
    have hp12 : dist p₁.val p₂.val < δ_H := by
      have htri := dist_triangle p₁.val (AN.FloerSimplex.vertex v).val p₂.val
      have h2 : dist (AN.FloerSimplex.vertex v).val p₂.val = dist p₂.val (AN.FloerSimplex.vertex v).val := dist_comm _ _
      have hp1' : dist p₁.val (AN.FloerSimplex.vertex v).val < δ_H / 2 := hp₁
      have hp2' : dist p₂.val (AN.FloerSimplex.vertex v).val < δ_H / 2 := hp₂
      linarith only [htri, h2, hp1', hp2']
    have hdist_prod : dist (p₁.val, x₁, t) (p₂.val, x₂, t) < δ_H := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff, max_lt_iff]
      exact ⟨hp12, by linarith only [hx₁₂], hδH⟩
    have h1 := hmap (p₁.val, x₁, t) ⟨p₁.property, trivial, ht_mem⟩ (p₂.val, x₂, t) ⟨p₂.property, trivial, ht_mem⟩ hdist_prod
    rw [Real.dist_eq] at h1; exact h1.le
  obtain ⟨W_H, η_H, hWH_open, hv_WH, hηH_pos, hH_close⟩ := hH_uc
  -- Choose `η`, `N`, `T_bn`, `T := T_bn + 2`, `W := W_bn ∩ W_H`, `δ`!
  let η : ℝ := min (r_net / 2) (min η_ch η_H)
  have hη_pos : 0 < η := lt_min (half_pos hr_net_pos) (lt_min hηch_pos hηH_pos)
  let N : Set (X × X) := {q : X × X | dist q.1 q.2 < η}
  have hN_open : IsOpen N := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hN_diag : Set.diagonal X ⊆ N := fun q hq => by
    change dist q.1 q.2 < η; rw [Set.mem_diagonal_iff.1 hq, dist_self]; exact hη_pos
  obtain ⟨T_bn, hTbn_pos, hbn⟩ := hbn_close N hN_open hN_diag
  let T : ℝ := T_bn + 2
  have hT_pos : 0 < T := by positivity
  let W : Set (AN.FloerSimplex n) := W_bn ∩ W_H
  have hW_open : IsOpen W := hW_bn_open.inter hWH_open
  have hv_W : AN.FloerSimplex.vertex v ∈ W := ⟨hv_W_bn, hv_WH⟩
  let δ_m : ℝ := ε / (4 * (C_Δ + 1))
  have hδm_pos : 0 < δ_m := by positivity
  refine ⟨δ_m, W, T, hδm_pos, hW_open, hv_W, hT_pos, fun a b ℓ u hℓW hℓ hu hE hvar hab => ?_⟩
  -- Step 2: Obtain the nearby uncapped orbit `γ : UncappedOrbit σ v` on `(a + T_bn, b - T_bn)`.
  have hE_bn : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
      ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
        (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ_bn :=
    hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨γ, hγ⟩ := hbn a b ℓ u (fun s hs => (hℓW s hs).1) hℓ hu hE_bn (by dsimp only [T] at hab; linarith only [hab])
  set a' : ℝ := a + T
  set b' : ℝ := b - T
  have ha'b' : a' < b' := hab
  have ha'_eq : a' = a + T := rfl
  have hb'_eq : b' = b - T := rfl
  have hT_eq : T = T_bn + 2 := rfl
  -- For `j : Fin K`, set `t_j := 2π * j / K`, pick `y_j ∈ S` with `dist (γ.angleLoop t_j) y_j < r_y y_j / 2`.
  let tj : ℕ → ℝ := fun j => (j : ℝ) * (2 * Real.pi / (K : ℝ))
  have ht0 : tj 0 = 0 := by simp [tj]
  have htK : tj K = 2 * Real.pi := by
    simp only [tj]; field_simp [(Nat.cast_pos.2 hK_pos).ne']
  have htj_le : ∀ j : ℕ, tj j ≤ tj (j + 1) := fun j => by
    simp only [tj, Nat.cast_add, Nat.cast_one]
    have hstep : 0 ≤ 2 * Real.pi / (K : ℝ) := by positivity
    nlinarith only [hstep]
  have htj_step : ∀ j : ℕ, tj (j + 1) - tj j = 2 * Real.pi / (K : ℝ) := fun j => by
    simp only [tj, Nat.cast_add, Nat.cast_one]; ring
  choose y_fn hy_S hy_dist using fun j : Fin K => hS (γ.angleLoop (tj j.val : AN.AngleCircle))
  -- Periodic index `y_idx : ℕ → X := fun j => y_fn ⟨j % K, Nat.mod_lt j hK_pos⟩`.
  let y_idx : ℕ → X := fun j => y_fn ⟨j % K, Nat.mod_lt j hK_pos⟩
  have hy_idx_S : ∀ j : ℕ, y_idx j ∈ S := fun j => hy_S _
  have hy_idx_0K : y_idx K = y_idx 0 := by simp [y_idx, Nat.mod_self]
  -- Key closeness on every rectangle `[a', b'] × [tj j, tj (j + 1)]`:
  -- For ALL `s ∈ [a', b']` and `t ∈ [tj j, tj (j + 1)]`, `dist (u (t, s)) (y_idx j) < 3 * r_y (y_idx j) / 2`!
  have hu_rect_dist : ∀ (j : Fin K) (s : ℝ), s ∈ Set.Icc a' b' →
      ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)),
        dist (u ((t : AN.AngleCircle), s)) (y_idx j.val) < 3 * r_y (y_idx j.val) / 2 ∧
        dist (u ((t : AN.AngleCircle), s)) (γ.angleLoop (t : AN.AngleCircle)) < η := by
    intro j s hs t ht
    have hs_bn : s ∈ Set.Ioo (a + T_bn) (b - T_bn) := ⟨by linarith only [hs.1, ha'_eq, hT_eq], by linarith only [hs.2, hb'_eq, hT_eq]⟩
    have h1 : dist (u ((t : AN.AngleCircle), s)) (γ.angleLoop (t : AN.AngleCircle)) < η :=
      hγ s hs_bn (t : AN.AngleCircle)
    have h2 : dist (γ.angleLoop (t : AN.AngleCircle)) (γ.angleLoop (tj j.val : AN.AngleCircle)) < r_net :=
      hK_part v γ (tj j.val) t ht.1 (by linarith only [ht.2, htj_step j.val])
    have h3 : dist (γ.angleLoop (tj j.val : AN.AngleCircle)) (y_idx j.val) < r_y (y_idx j.val) / 2 := by
      have hmod : j.val % K = j.val := Nat.mod_eq_of_lt j.isLt
      simpa only [y_idx, hmod] using hy_dist j
    have htri1 := dist_triangle (u ((t : AN.AngleCircle), s)) (γ.angleLoop (t : AN.AngleCircle)) (γ.angleLoop (tj j.val : AN.AngleCircle))
    have htri2 := dist_triangle (u ((t : AN.AngleCircle), s)) (γ.angleLoop (tj j.val : AN.AngleCircle)) (y_idx j.val)
    have hr_le : r_net ≤ r_y (y_idx j.val) / 2 := hr_net_le.2 (y_idx j.val) (hy_idx_S j.val)
    have hη_le : η ≤ r_net / 2 := min_le_left _ _
    exact ⟨by linarith only [htri1, htri2, h1, h2, h3, hr_le, hη_le, hry_pos (y_idx j.val)], h1⟩
  -- Adjacent centers `y_idx j` and `y_idx (j + 1)` have `dist (y_idx j) (y_idx (j + 1)) < g.δ`!
  have hy_adj_dist : ∀ j : Fin K, dist (y_idx j.val) (y_idx (j.val + 1)) < g.δ := by
    intro j
    have hstep_γ : dist (γ.angleLoop (tj (j.val + 1) : AN.AngleCircle)) (γ.angleLoop (tj j.val : AN.AngleCircle)) < r_net :=
      hK_part v γ (tj j.val) (tj (j.val + 1)) (htj_le j.val) (htj_step j.val).le
    have h1 : dist (γ.angleLoop (tj j.val : AN.AngleCircle)) (y_idx j.val) < r_y (y_idx j.val) / 2 := by
      have hmod : j.val % K = j.val := Nat.mod_eq_of_lt j.isLt
      simpa only [y_idx, hmod] using hy_dist j
    have h2 : dist (γ.angleLoop (tj (j.val + 1) : AN.AngleCircle)) (y_idx (j.val + 1)) < r_y (y_idx (j.val + 1)) / 2 := by
      by_cases hlast : j.val + 1 < K
      · have hmod : (j.val + 1) % K = j.val + 1 := Nat.mod_eq_of_lt hlast
        simpa only [y_idx, hmod] using hy_dist ⟨j.val + 1, hlast⟩
      · have heqK : j.val + 1 = K := by omega
        rw [heqK, htK, hy_idx_0K]
        have h2pi : ((2 * Real.pi : ℝ) : AN.AngleCircle) = ((0 : ℝ) : AN.AngleCircle) := by
          rw [QuotientAddGroup.eq]; exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩
        rw [h2pi, ← ht0]
        have hmod : 0 % K = 0 := Nat.zero_mod K
        simpa only [y_idx, hmod] using hy_dist ⟨0, hK_pos⟩
    have htri1 := dist_triangle (y_idx j.val) (γ.angleLoop (tj j.val : AN.AngleCircle)) (γ.angleLoop (tj (j.val + 1) : AN.AngleCircle))
    have htri2 := dist_triangle (y_idx j.val) (γ.angleLoop (tj (j.val + 1) : AN.AngleCircle)) (y_idx (j.val + 1))
    rw [dist_comm (y_idx j.val) (γ.angleLoop (tj j.val : AN.AngleCircle)),
      dist_comm (γ.angleLoop (tj j.val : AN.AngleCircle)) (γ.angleLoop (tj (j.val + 1) : AN.AngleCircle))] at htri1
    have hr1 : r_y (y_idx j.val) ≤ g.δ / 8 := (hry_le _).trans (min_le_left _ _)
    have hr2 : r_y (y_idx (j.val + 1)) ≤ g.δ / 8 := (hry_le _).trans (min_le_left _ _)
    have hrn : r_net ≤ g.δ / 8 := hr_net_le.1.trans (min_le_left _ _)
    linarith only [htri1, htri2, hstep_γ, h1, h2, hr1, hr2, hrn, g.δpos]
  -- Step 3: Relate `AN.floerEnergyDensity` to `rescaledFloerDensity` and deduce the mean-value density bound!
  set uC : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  set uR : ℝ × ℝ → X := fun r => u ((r.1 : AN.AngleCircle), r.2)
  have hopen_strip : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hdens_eq : ∀ (t s : ℝ), a < s → s < b →
      AN.floerEnergyDensity σ ℓ uR t s = rescaledFloerDensity σ ℓ 0 1 uC ((s : ℂ) + (t : ℂ) * Complex.I) := by
    intro t s hsa hsb
    set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw₀_re : w₀.re = s := by simp [w₀]
    have hw₀_im : w₀.im = t := by simp [w₀]
    have hw₀_mem : w₀ ∈ {w : ℂ | a < w.re ∧ w.re < b} := by simp [hw₀_re, hsa, hsb]
    have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
      (hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀_mem)).mdifferentiableAt (by simp)
    have hιs_d : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
    have hιt_d : HasDerivAt (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) Complex.I t := by
      have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact h1.const_add (s : ℂ)
    have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uR (t, s')) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ) := by
      have hfun : (fun s' => uR (t, s')) = uC ∘ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) := by
        funext s'; simp [uR, uC]
      rw [hfun]
      have hcomp := DFunLike.congr_fun (mfderiv_comp s huC_md hιs_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ) := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ)
        rw [fderiv_deriv]; exact hιs_d.deriv
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ)) at hcomp
      exact hcomp.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀) h1)
    have hdt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uR (t', s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I := by
      have hfun : (fun t' => uR (t', s)) = uC ∘ (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) := by
        funext t'; simp [uR, uC]
      rw [hfun]
      have hcomp := DFunLike.congr_fun (mfderiv_comp t huC_md hιt_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = Complex.I := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = Complex.I
        rw [fderiv_deriv]; exact hιt_d.deriv
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ)) at hcomp
      exact hcomp.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀) h1)
    unfold AN.floerEnergyDensity rescaledFloerDensity
    have hu_eq : uR (t, s) = uC w₀ := by simp [uC, uR, hw₀_re, hw₀_im]
    simp only [hw₀_re, hw₀_im, zero_add, one_mul, hds, hdt]
    have hcon : ∀ (x₁ x₂ : X), x₁ = x₂ →
        ∀ (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x₁) (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x₂),
          HEq v₁ w₁ → HEq v₂ w₂ →
          (((M.symp.omega x₁) v₁ ((σ.almostComplex (ℓ s)).endo x₁ v₁) +
            (M.symp.omega x₁)
              (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁)
              ((σ.almostComplex (ℓ s)).endo x₁
                (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁))) / 2) =
          (((M.symp.omega x₂) w₁ ((σ.almostComplex (ℓ s)).endo x₂ w₁) +
            (M.symp.omega x₂)
              (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂)
              ((σ.almostComplex (ℓ s)).endo x₂
                (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂))) / 2) := by
      rintro x₁ _ rfl v₁ v₂ w₁ w₂ h1 h2; cases eq_of_heq h1; cases eq_of_heq h2; rfl
    exact hcon _ _ hu_eq (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I) HEq.rfl HEq.rfl
  have hdens_per : ∀ (w : ℂ) (m : ℤ),
      rescaledFloerDensity σ ℓ 0 1 uC (w + ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I) =
      rescaledFloerDensity σ ℓ 0 1 uC w := by
    intro w m
    set shift : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
    have hre : (w + shift).re = w.re := by simp [shift]
    have him : (w + shift).im = w.im + (m : ℝ) * (2 * Real.pi) := by simp [shift]
    have hu_shift : ∀ z : ℂ, uC (z + shift) = uC z := fun z => by
      have hz_re : (z + shift).re = z.re := by simp [shift]
      have hz_im : (z + shift).im = z.im + (m : ℝ) * (2 * Real.pi) := by simp [shift]
      simp only [uC, hz_re, hz_im]
      congr 1; refine Prod.ext ?_ rfl
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by simp [zsmul_eq_mul]⟩
    have hmd_shift : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w := by
      have hfun : (uC ∘ fun z : ℂ => z + shift) = uC := funext fun z => hu_shift z
      by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift)
      · have h1 := mfderiv_comp w (g := uC) (f := fun z : ℂ => z + shift) hmd
          ((differentiableAt_id.add_const shift).mdifferentiableAt)
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + shift) w = ContinuousLinearMap.id ℝ ℂ := by
          rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id (𝕜 := ℝ) w).add_const shift).fderiv
        ext v
        have hv := DFunLike.congr_fun h1 v
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ fun z : ℂ => z + shift) w v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + shift) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + shift) w v) at hv
        rw [hfun, h2] at hv
        exact hv.symm
      · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w := by
          intro hm
          have hm' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((w + shift) - shift) := by
            rwa [add_sub_cancel_right]
          have h1 := hm'.comp (w + shift) ((differentiableAt_id.sub_const shift).mdifferentiableAt)
          have heq : (fun z : ℂ => uC (z - shift)) = uC := funext fun z => by
            have := (hu_shift (z - shift)).symm
            rwa [sub_add_cancel] at this
          change MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : ℂ => uC (z - shift)) (w + shift) at h1
          rw [heq] at h1; exact hmd h1
        rw [mfderiv_zero_of_not_mdifferentiableAt hmd, mfderiv_zero_of_not_mdifferentiableAt hnot]
    have htau : (((w.im + (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AN.FloerTime) =
        (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, neg_mul]
      field_simp [Real.pi_ne_zero]
    unfold rescaledFloerDensity
    simp only [hre, him, hmd_shift, zero_add, one_mul, htau]
    have hcon : ∀ (x₁ x₂ : X), x₁ = x₂ →
        ∀ (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x₁) (w₁ w₂ : TangentSpace 𝓘(ℝ, E) x₂),
          HEq v₁ w₁ → HEq v₂ w₂ →
          (((M.symp.omega x₁) v₁ ((σ.almostComplex (ℓ w.re)).endo x₁ v₁) +
            (M.symp.omega x₁)
              (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (ℓ w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁)
              ((σ.almostComplex (ℓ w.re)).endo x₁
                (v₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (ℓ w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁))) / 2) =
          (((M.symp.omega x₂) w₁ ((σ.almostComplex (ℓ w.re)).endo x₂ w₁) +
            (M.symp.omega x₂)
              (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun y => σ.hamiltonian (ℓ w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂)
              ((σ.almostComplex (ℓ w.re)).endo x₂
                (w₂ - (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun y => σ.hamiltonian (ℓ w.re) y (((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂))) / 2) := by
      rintro x₁ _ rfl v₁ v₂ w₁ w₂ h1 h2; cases eq_of_heq h1; cases eq_of_heq h2; rfl
    exact hcon _ _ (hu_shift w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I) HEq.rfl HEq.rfl
  -- Energy on any ball `Metric.ball (s + t * I) 1` (`s ∈ [a', b']`) is `≤ 2 * E_strip ≤ δ_mv`:
  have hdens_bd : ∀ s ∈ Set.Icc a' b', ∀ t : ℝ,
      rescaledFloerDensity σ ℓ 0 1 uC ((s : ℂ) + (t : ℂ) * Complex.I) ≤ B_dens := by
    intro s hs t
    set z₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hball_sub : Metric.ball z₀ 1 ⊆ {w : ℂ | a < w.re ∧ w.re < b} := by
      intro w hw
      have hdist : ‖w - z₀‖ < 1 := Metric.mem_ball.1 hw
      have hre_d : |w.re - s| < 1 := by
        have h1 := Complex.abs_re_le_abs (w - z₀)
        rw [← Complex.norm_eq_abs] at h1
        simp only [Complex.sub_re, z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
        exact lt_of_le_of_lt h1 hdist
      have h1 := abs_lt.1 hre_d
      exact ⟨by linarith only [h1.1, hs.1, ha'_eq, hT_eq, hTbn_pos], by linarith only [h1.2, hs.2, hb'_eq, hT_eq, hTbn_pos]⟩
    -- Cover `Metric.ball z₀ 1` by two shifted period strips `S_m := {w | a < w.re < b ∧ m*2π ≤ w.im < (m+1)*2π}`!
    let m₀ : ℤ := Int.floor ((t - 1) / (2 * Real.pi))
    let strip : ℤ → Set ℂ := fun m =>
      {w : ℂ | a < w.re ∧ w.re < b ∧ (m : ℝ) * (2 * Real.pi) ≤ w.im ∧ w.im < ((m + 1 : ℤ) : ℝ) * (2 * Real.pi)}
    have hball_cov : Metric.ball z₀ 1 ⊆ strip m₀ ∪ strip (m₀ + 1) := by
      intro w hw
      have hre := hball_sub hw
      have him_d : |w.im - t| < 1 := by
        have h1 := Complex.abs_im_le_abs (w - z₀)
        rw [← Complex.norm_eq_abs] at h1
        simp only [Complex.sub_im, z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h1
        exact lt_of_le_of_lt h1 (Metric.mem_ball.1 hw)
      have h1 := abs_lt.1 him_d
      have hpi : 0 < 2 * Real.pi := by positivity
      have hm_le : (m₀ : ℝ) * (2 * Real.pi) ≤ t - 1 := by
        have := Int.floor_le ((t - 1) / (2 * Real.pi))
        rwa [le_div_iff₀ hpi] at this
      have hm_gt : t - 1 < ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        have := Int.lt_floor_add_one ((t - 1) / (2 * Real.pi))
        rw [div_lt_iff₀ hpi] at this; push_cast at this ⊢; linarith only [this]
      have hlt2 : w.im < ((m₀ + 1 + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        have hpi3 : 2 < 2 * Real.pi := by linarith only [Real.pi_gt_three]
        have hm_gt' : t - 1 < ((m₀ : ℝ) + 1) * (2 * Real.pi) := by push_cast at hm_gt; exact hm_gt
        push_cast; nlinarith only [h1.2, hm_gt', hpi3]
      by_cases hmid : w.im < ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi)
      · exact Or.inl ⟨hre.1, hre.2, by linarith only [h1.1, hm_le], hmid⟩
      · push_neg at hmid
        exact Or.inr ⟨hre.1, hre.2, hmid, hlt2⟩
    -- Energy on each shifted strip equals the cylinder energy on `Ico 0 (2π) ×ˢ Ioo a b` (which is `≤ δ`)!
    have hstrip_le : ∀ m : ℤ,
        rescaledFloerEnergy σ ℓ 0 1 uC (strip m) ≤ ENNReal.ofReal δ_en := by
      intro m
      unfold rescaledFloerEnergy
      -- Map `q = (t', s') ∈ Ico 0 (2π) ×ˢ Ioo a b` to `w = s' + (t' + m * 2π) * I ∈ strip m`!
      let φm : ℝ × ℝ → ℂ := fun q => (q.2 : ℂ) + ((q.1 + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
      have hmp : MeasurePreserving φm (volume.prod volume) volume := by
        -- `φm = (· + shift) ∘ equivRealProd.symm ∘ Prod.swap`
        let shift : ℂ := ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I
        have hφ_eq : φm = (fun w => w + shift) ∘ Complex.measurableEquivRealProd.symm ∘ Prod.swap := by
          funext q; apply Complex.ext <;> simp [φm, shift]
        rw [hφ_eq]
        exact (MeasureTheory.measurePreserving_add_right volume shift).comp
          ((Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
            MeasureTheory.Measure.measurePreserving_swap)
      have himg : φm '' (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b) = strip m := by
        ext w; constructor
        · rintro ⟨⟨t', s'⟩, ⟨⟨ht1, ht2⟩, ⟨hs1, hs2⟩⟩, rfl⟩
          refine ⟨by simp [φm, hs1], by simp [φm, hs2], ?_, ?_⟩
          · simp only [φm, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            linarith only [ht1]
          · simp only [φm, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            have hm1 : ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
              push_cast; ring
            rw [hm1]; linarith only [ht2]
        · rintro ⟨hs1, hs2, ht1, ht2⟩
          refine ⟨(w.im - (m : ℝ) * (2 * Real.pi), w.re), ⟨⟨by dsimp only; linarith only [ht1], ?_⟩, ⟨hs1, hs2⟩⟩, ?_⟩
          · have hm1 : ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
              push_cast; ring
            rw [hm1] at ht2; dsimp only; linarith only [ht2]
          · apply Complex.ext <;> simp [φm]
      have hmeas_dom : MeasurableSet (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b) :=
        measurableSet_Ico.prod measurableSet_Ioo
      have hme : MeasurableEmbedding φm := by
        have hφ_eq2 : φm =
            ⇑(Homeomorph.addRight (((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I)) ∘
              ⇑Complex.equivRealProdCLM.symm.toHomeomorph ∘ ⇑(Homeomorph.prodComm ℝ ℝ) := by
          funext q; apply Complex.ext <;> simp [φm]
        rw [hφ_eq2]
        exact (Homeomorph.addRight (((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I)).measurableEmbedding.comp
          (Complex.equivRealProdCLM.symm.toHomeomorph.measurableEmbedding.comp
            (Homeomorph.prodComm ℝ ℝ).measurableEmbedding)
      rw [← himg, ← hmp.setLIntegral_comp_emb hme _ _]
      refine (MeasureTheory.setLIntegral_mono' hmeas_dom fun q hq => ?_).trans hE
      have hpt : rescaledFloerDensity σ ℓ 0 1 uC (φm q) = AN.floerEnergyDensity σ ℓ uR q.1 q.2 := by
        have hshift_eq : φm q = ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) + (((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [φm]
        rw [hshift_eq, hdens_per, ← hdens_eq q.1 q.2 hq.2.1 hq.2.2]
      rw [hpt]
    have hE_ball : rescaledFloerEnergy σ ℓ 0 1 uC (Metric.ball z₀ 1) ≤ ENNReal.ofReal (2 * δ_en) := by
      calc rescaledFloerEnergy σ ℓ 0 1 uC (Metric.ball z₀ 1)
          ≤ rescaledFloerEnergy σ ℓ 0 1 uC (strip m₀ ∪ strip (m₀ + 1)) :=
            MeasureTheory.lintegral_mono_set hball_cov
        _ ≤ rescaledFloerEnergy σ ℓ 0 1 uC (strip m₀) + rescaledFloerEnergy σ ℓ 0 1 uC (strip (m₀ + 1)) :=
            MeasureTheory.lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal δ_en + ENNReal.ofReal δ_en := add_le_add (hstrip_le m₀) (hstrip_le (m₀ + 1))
        _ = ENNReal.ofReal (2 * δ_en) := by rw [← ENNReal.ofReal_add hδen_pos.le hδen_pos.le, two_mul]
    have hE_mv : rescaledFloerEnergy σ ℓ 0 1 uC (Metric.ball z₀ 1) ≤ ENNReal.ofReal δ_mv :=
      hE_ball.trans (ENNReal.ofReal_le_ofReal (by
        have h1 : δ_en ≤ δ_mv / 2 := min_le_right _ _
        linarith only [h1]))
    have hmv_pt := hmv ℓ 0 1 hℓ uC z₀ 1 zero_lt_one le_rfl
      ⟨hu.1.mono hball_sub, fun w hw => hu.2 w (hball_sub hw)⟩ hE_mv
    have htoReal : (rescaledFloerEnergy σ ℓ 0 1 uC (Metric.ball z₀ 1)).toReal ≤ 2 * δ_en := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_ball
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have h2 : (rescaledFloerEnergy σ ℓ 0 1 uC (Metric.ball z₀ 1)).toReal / (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≤ 4 * δ_en + 1 := by
      norm_num; linarith only [htoReal, hδen_pos]
    exact hmv_pt.trans (mul_le_mul_of_nonneg_left h2 hC_mv_nn.le)
  -- Uniform `t`-derivative bound `M_d` on `[a', b'] × [tj j, tj (j+1)]`:
  have hMd_bd : ∀ (j : Fin K) (s : ℝ), s ∈ Set.Icc a' b' →
      ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)),
        ‖deriv (fun t' : ℝ => chartAt E (g.idx (y_idx j.val)) (u ((t' : AN.AngleCircle), s))) t‖ ≤ M_d := by
    intro j s hs t ht
    have hdist_y : dist (u ((t : AN.AngleCircle), s)) (y_idx j.val) < g.ℓ := by
      have h1 := (hu_rect_dist j s hs t ht).1
      have h2 : r_y (y_idx j.val) ≤ g.δ₁ / 4 := (hry_le _).trans (min_le_right _ _)
      linarith only [h1, h2, g.δ₁le, g.ℓpos]
    have h1 := chart_t_deriv_bound_of_meanValue (hct_pos (y_idx j.val)) (hCX_nn (y_idx j.val))
      (htame (y_idx j.val)) (hCX (y_idx j.val))
      ⟨by linarith only [hs.1, ha'_eq, hT_pos], by linarith only [hs.2, hb'_eq, hT_pos]⟩
      hu hdist_y hBdens_nn (hdens_bd s hs t)
    have hct_ge : c_t_min ≤ c_t (y_idx j.val) := hct_min (y_idx j.val) (hy_idx_S j.val)
    have hCX_le : C_X (y_idx j.val) ≤ C_X_max := Finset.single_le_sum (fun y _ => hCX_nn y) (hy_idx_S j.val)
    refine h1.trans (add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hBdens_nn hct_min_pos hct_ge))
      (div_le_div_of_nonneg_right hCX_le (by positivity)))
  -- Step 4: Chart-coordinate rectangles `v_j (s, t) := chartAt E p_j (u (t, s))` and Green's theorem!
  let vj : ℕ → ℝ × ℝ → E := fun j q => chartAt E (g.idx (y_idx j)) (u ((q.2 : AN.AngleCircle), q.1))
  have hvj_mem : ∀ (j : Fin K) (s : ℝ), s ∈ Set.Icc a' b' →
      ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)),
        vj j.val (s, t) ∈ Metric.ball (chartAt E (g.idx (y_idx j.val)) (y_idx j.val)) (ρ_y' (y_idx j.val)) := by
    intro j s hs t ht
    have h1 := (hu_rect_dist j s hs t ht).1
    exact hry_map (y_idx j.val) _ (by linarith only [h1, hry_pos (y_idx j.val)])
  have hvj_sm : ∀ (j : Fin K) (s : ℝ), s ∈ Set.Icc a' b' →
      ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)), ContDiffAt ℝ 2 (vj j.val) (s, t) := by
    intro j s hs t ht
    set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw₀_mem : w₀ ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
      simp [w₀]; exact ⟨by linarith only [hs.1, ha'_eq, hT_pos], by linarith only [hs.2, hb'_eq, hT_pos]⟩
    have huC_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC w₀ := hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀_mem)
    have hdist_y : dist (u ((t : AN.AngleCircle), s)) (y_idx j.val) < g.ℓ := by
      have h1 := (hu_rect_dist j s hs t ht).1
      have h2 : r_y (y_idx j.val) ≤ g.δ₁ / 4 := (hry_le _).trans (min_le_right _ _)
      linarith only [h1, h2, g.δ₁le, g.ℓpos]
    have hch_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E (g.idx (y_idx j.val))) (uC w₀) := by
      have hu_eq : uC w₀ = u ((t : AN.AngleCircle), s) := by simp [uC, w₀]
      rw [hu_eq]
      exact contMDiffAt_extChartAt' (g.near (y_idx j.val) _ hdist_y).1
    have hcomp_c : ContDiffAt ℝ ∞ ((chartAt E (g.idx (y_idx j.val))) ∘ uC) w₀ :=
      contMDiffAt_iff_contDiffAt.1 (hch_at.comp w₀ huC_at)
    have hpair_sm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    have hv_eq : vj j.val = ((chartAt E (g.idx (y_idx j.val))) ∘ uC) ∘ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
      funext q; simp [vj, uC]
    rw [hv_eq]
    exact (hcomp_c.comp (s, t) hpair_sm.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  -- Identify `Target.form M (g.idx (y_idx j)) (vj j (s, t)) (∂_s vj) (∂_t vj)` with `ω(u(t, s))(∂_s u, ∂_t u)`:
  have hform_eq : ∀ (j : Fin K) (s : ℝ), s ∈ Set.Icc a' b' →
      ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)),
        Target.form M (g.idx (y_idx j.val)) (vj j.val (s, t))
          (fderiv ℝ (vj j.val) (s, t) (1, 0)) (fderiv ℝ (vj j.val) (s, t) (0, 1)) =
        M.symp.omega (uC ((s : ℂ) + (t : ℂ) * Complex.I))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I) := by
    intro j s hs t ht
    set p := g.idx (y_idx j.val)
    set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw₀_mem : w₀ ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
      simp [w₀]; exact ⟨by linarith only [hs.1, ha'_eq, hT_pos], by linarith only [hs.2, hb'_eq, hT_pos]⟩
    have hu_eq : uC w₀ = u ((t : AN.AngleCircle), s) := by simp [uC, w₀]
    have hdist_y : dist (uC w₀) (y_idx j.val) < g.ℓ := by
      rw [hu_eq]
      have h1 := (hu_rect_dist j s hs t ht).1
      have h2 : r_y (y_idx j.val) ≤ g.δ₁ / 4 := (hry_le _).trans (min_le_right _ _)
      linarith only [h1, h2, g.δ₁le, g.ℓpos]
    have hnear := g.near (y_idx j.val) (uC w₀) hdist_y
    have hmem_tgt : vj j.val (s, t) ∈ (chartAt E p).target := by
      have h1 := (hρy'_prop (y_idx j.val) _ (hvj_mem j s hs t ht)).1
      exact (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub (y_idx j.val)) h1
    rw [Target.form_apply, Target.chart_form M p hmem_tgt]
    have hinv_pt : (chartAt E p).symm (vj j.val (s, t)) = uC w₀ := by
      change (chartAt E p).symm (chartAt E p (u ((t : AN.AngleCircle), s))) = uC w₀
      rw [← hu_eq, (chartAt E p).left_inv hnear.1]
    have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
      (hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀_mem)).mdifferentiableAt (by simp)
    have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀) :=
      (contMDiffAt_extChartAt' (n := ∞) hnear.1).mdifferentiableAt (by simp)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (vj j.val (s, t)) :=
      (contMDiffAt_chart_symm p (by rw [Target.ext_target]; exact hmem_tgt)).mdifferentiableAt (by simp)
    have hpair_d : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I)) (s, t) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, t) :=
        Complex.ofRealCLM.hasFDerivAt.comp (s, t) (hasFDerivAt_fst)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ) * Complex.I)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I) (s, t) := by
        have h3 : (fun q : ℝ × ℝ => (q.2 : ℂ) * Complex.I) = fun q => q.2 • Complex.I := by
          funext q; simp [Complex.real_smul]
        rw [h3]
        exact hasFDerivAt_snd.smul_const Complex.I
      exact h1.add h2
    have hfd_vj : ∀ d : ℝ × ℝ, fderiv ℝ (vj j.val) (s, t) d =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ ((d.1 : ℂ) + (d.2 : ℂ) * Complex.I)) := by
      intro d
      have hv_eq : vj j.val = ((chartAt E p) ∘ uC) ∘ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) := by
        funext q; simp [vj, uC, p]
      have hc1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E p) ∘ uC) w₀ := hch_md.comp w₀ huC_md
      have hfd1 := (mdifferentiableAt_iff_differentiableAt.1 hc1).hasFDerivAt.comp (s, t) hpair_d
      rw [hv_eq, hfd1.fderiv, ContinuousLinearMap.comp_apply]
      have h2 : ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I)) d =
          (d.1 : ℂ) + (d.2 : ℂ) * Complex.I := by simp [Complex.real_smul]
      rw [h2, ← mfderiv_eq_fderiv, mfderiv_comp w₀ hch_md huC_md]
      rfl
    have hinv_d : ∀ z : ℂ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (vj j.val (s, t))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ z)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ z := by
      intro z
      have has : uC w₀ ∈ (extChartAt 𝓘(ℝ, E) p).source := by rw [extChartAt_source]; exact hnear.1
      have hv_eq2 : vj j.val (s, t) = extChartAt 𝓘(ℝ, E) p (uC w₀) := by simp [vj, uC, w₀, p]
      rw [hv_eq2]
      exact (chartEquiv 𝓘(ℝ, E) p has).symm_apply_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ z)
    rw [hfd_vj (1, 0), hfd_vj (0, 1)]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul, zero_add]
    rw [hinv_d 1, hinv_d Complex.I, hinv_pt]
  -- Define boundary terms: `H_j(s)` (horizontal on `[tj j, tj (j+1)]`) and `V_j(t)` (vertical on `[a', b']` in chart `j`)!
  let Hj : ℕ → ℝ → ℝ := fun j s =>
    ∫ t in (tj j)..(tj (j + 1)), Target.one M (g.idx (y_idx j)) (vj j (s, t)) (fderiv ℝ (vj j) (s, t) (0, 1))
  let Vj : ℕ → ℝ → ℝ := fun j t =>
    ∫ s in a'..b', Target.one M (g.idx (y_idx j)) (vj j (s, t)) (fderiv ℝ (vj j) (s, t) (1, 0))
  -- Green's theorem on each rectangle `j : Fin K`:
  have hgreen_j : ∀ j : Fin K,
      ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)),
        M.symp.omega (uC ((s : ℂ) + (t : ℂ) * Complex.I))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
      (Hj j.val b' - Hj j.val a') - (Vj j.val (tj (j.val + 1)) - Vj j.val (tj j.val)) := by
    intro j
    set y := y_idx j.val
    set p := g.idx y
    let Wj : Set E := Metric.ball (chartAt E p y) (ρ_y' y)
    have hWj_Bx : ∀ a ∈ Wj, a ∈ Target.Bx g y := fun a ha =>
      Metric.closedBall_subset_ball (by linarith only [g.rpos p]) (hρy'_prop y a ha).1
    have hg := green_rect (W := Wj) isOpen_ball
      (fun a ha => Target.one_smooth M g y (hWj_Bx a ha))
      (fun a ha u₁ u₂ => Target.one_d M g y (hWj_Bx a ha) u₁ u₂)
      ha'b'.le (htj_le j.val) (hvj_mem j) (hvj_sm j)
    have hcon : ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)),
          M.symp.omega (uC ((s : ℂ) + (t : ℂ) * Complex.I))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I) =
        ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)),
          Target.form M p (vj j.val (s, t)) (fderiv ℝ (vj j.val) (s, t) (1, 0)) (fderiv ℝ (vj j.val) (s, t) (0, 1)) := by
      refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ha'b'.le] at hs
      rw [Set.uIcc_of_le (htj_le j.val)] at ht
      exact (hform_eq j s hs t ht).symm
    rw [hcon, hg]
  -- Step 5: Bound horizontal differences `|Hj j b' - Hj j a'|` via `pathInt_diff_homotopy_le`!
  have hH_bound : ∀ j : Fin K,
      |Hj j.val b' - Hj j.val a'| ≤ (2 * B_lam_max + B_ω_max * M_d * (2 * Real.pi / (K : ℝ))) * ε_ch := by
    intro j
    set y := y_idx j.val
    set p := g.idx y
    let Wj : Set E := Metric.ball (chartAt E p y) (ρ_y' y)
    have hWj_Bx : ∀ a ∈ Wj, a ∈ Target.Bx g y := fun a ha =>
      Metric.closedBall_subset_ball (by linarith only [g.rpos p]) (hρy'_prop y a ha).1
    have hWj_tgt : Wj ⊆ (chartAt E p).target := fun a ha => Target.Bx_target g y (hWj_Bx a ha)
    let α : ℝ → E := fun t => vj j.val (a', t)
    let β : ℝ → E := fun t => vj j.val (b', t)
    have hα_deriv : ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)), deriv α t = fderiv ℝ (vj j.val) (a', t) (0, 1) := by
      intro t ht
      have h1 := ((hvj_sm j a' ⟨le_rfl, ha'b'.le⟩ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t a').prod (hasDerivAt_id t))
      exact h1.deriv
    have hβ_deriv : ∀ t ∈ Set.Icc (tj j.val) (tj (j.val + 1)), deriv β t = fderiv ℝ (vj j.val) (b', t) (0, 1) := by
      intro t ht
      have h1 := ((hvj_sm j b' ⟨ha'b'.le, le_rfl⟩ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t b').prod (hasDerivAt_id t))
      exact h1.deriv
    have hH_eq_b : Hj j.val b' = ∫ t in (tj j.val)..(tj (j.val + 1)), Target.one M p (β t) (deriv β t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (htj_le j.val)] at ht; rw [hβ_deriv t ht]
    have hH_eq_a : Hj j.val a' = ∫ t in (tj j.val)..(tj (j.val + 1)), Target.one M p (α t) (deriv α t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (htj_le j.val)] at ht; rw [hα_deriv t ht]
    rw [hH_eq_b, hH_eq_a, ← htj_step j.val]
    refine pathInt_diff_homotopy_le p (convex_ball _ _) isOpen_ball hWj_tgt
      (fun a ha => Target.one_smooth M g y (hWj_Bx a ha))
      (fun a ha u₁ u₂ => Target.one_d M g y (hWj_Bx a ha) u₁ u₂)
      hBlamm_nn hBωm_nn
      (fun a ha => ((hform_bd y a (hρy'_prop y a ha).1).2).trans
        (Finset.single_le_sum (fun z _ => hBlam_nn z) (hy_idx_S j.val)))
      (fun a ha => ((hform_bd y a (hρy'_prop y a ha).1).1).trans
        (Finset.single_le_sum (fun z _ => hBω_nn z) (hy_idx_S j.val)))
      (htj_le j.val)
      (fun t ht => hvj_mem j a' ⟨le_rfl, ha'b'.le⟩ t ht)
      (fun t ht => hvj_mem j b' ⟨ha'b'.le, le_rfl⟩ t ht)
      (fun t ht => (hvj_sm j a' ⟨le_rfl, ha'b'.le⟩ t ht).comp t (contDiffAt_const.prod contDiffAt_id))
      (fun t ht => (hvj_sm j b' ⟨ha'b'.le, le_rfl⟩ t ht).comp t (contDiffAt_const.prod contDiffAt_id))
      hεch_pos.le hMd_nn
      (fun t ht => by
        have ha1 := hu_rect_dist j a' ⟨le_rfl, ha'b'.le⟩ t ht
        have hb1 := hu_rect_dist j b' ⟨ha'b'.le, le_rfl⟩ t ht
        have htri := dist_triangle (u ((t : AN.AngleCircle), b')) (γ.angleLoop (t : AN.AngleCircle)) (u ((t : AN.AngleCircle), a'))
        rw [dist_comm (γ.angleLoop (t : AN.AngleCircle)) (u ((t : AN.AngleCircle), a'))] at htri
        have hη_le : η ≤ η_ch_y y :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans (hηch y (hy_idx_S j.val))
        exact hηchy y _ _ hb1.1.le ha1.1.le (by linarith only [htri, ha1.2, hb1.2, hη_le]))
      (fun t ht => hMd_bd j a' ⟨le_rfl, ha'b'.le⟩ t ht)
      (fun t ht => hMd_bd j b' ⟨ha'b'.le, le_rfl⟩ t ht)
  -- Step 6: Bound vertical transfer differences `|Vj (j+1) (tj (j+1)) - Vj j (tj (j+1))|` via `Target.transfer`!
  have hV_bound : ∀ j : Fin K,
      |Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1))| ≤
        B_lam_max * (1 + B_tr_max) * ε_ch := by
    intro j
    set y := y_idx j.val
    set y' := y_idx (j.val + 1)
    set p := g.idx y
    set p' := g.idx y'
    set t_e := tj (j.val + 1)
    obtain ⟨H_tr, hH_tr⟩ := Target.transfer M g y y' (hy_adj_dist j)
    -- Reparametrize `[a', b']` by `τ ∈ [0, 1]`: `s_lin τ := a' + τ * (b' - a')`.
    let s_lin : ℝ → ℝ := fun τ => a' + τ * (b' - a')
    let γ_edge : ℝ → X := fun τ => u ((t_e : AN.AngleCircle), s_lin τ)
    have hV_eq_pathInt : ∀ (k : ℕ),
        (∀ s ∈ Set.Icc a' b', ContDiffAt ℝ 2 (vj k) (s, t_e)) →
        Vj k t_e = pathInt (Target.one M (g.idx (y_idx k))) (fun τ => chartAt E (g.idx (y_idx k)) (γ_edge τ)) := by
      intro k hck
      have hba_pos : 0 < b' - a' := sub_pos.2 ha'b'
      have hd_s : ∀ s ∈ Set.Icc a' b', fderiv ℝ (vj k) (s, t_e) (1, 0) =
          deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) s := by
        intro s hs
        have h1 : HasDerivAt (fun s' => vj k (s', t_e)) (fderiv ℝ (vj k) (s, t_e) (1, 0)) s := by
          simpa only [Function.comp_def, id_eq] using
            ((hck s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_id s).prod (hasDerivAt_const s t_e))
        exact h1.deriv.symm
      have hd_τ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          deriv (fun τ' => chartAt E (g.idx (y_idx k)) (γ_edge τ')) τ =
            (b' - a') • deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) (s_lin τ) := by
        intro τ hτ
        have hs_mem : s_lin τ ∈ Set.Icc a' b' := ⟨by simp only [s_lin]; nlinarith only [hτ.1, hba_pos],
          by simp only [s_lin]; nlinarith only [hτ.2, hba_pos]⟩
        have h1 : HasDerivAt (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s')))
            (deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) (s_lin τ)) (s_lin τ) := by
          have hd : HasDerivAt (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s')))
              (fderiv ℝ (vj k) (s_lin τ, t_e) (1, 0)) (s_lin τ) := by
            simpa only [Function.comp_def, id_eq, vj] using
              ((hck (s_lin τ) hs_mem).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (s_lin τ)
                ((hasDerivAt_id (s_lin τ)).prod (hasDerivAt_const (s_lin τ) t_e))
          rwa [hd.deriv]
        have h2 : HasDerivAt s_lin (b' - a') τ := by
          have h := (hasDerivAt_const τ a').add ((hasDerivAt_id τ).mul_const (b' - a'))
          simpa only [zero_add, one_mul] using h
        exact (h1.scomp τ h2).deriv
      unfold Vj pathInt
      have hcon1 : ∫ s in a'..b', Target.one M (g.idx (y_idx k)) (vj k (s, t_e)) (fderiv ℝ (vj k) (s, t_e) (1, 0)) =
          ∫ s in a'..b', Target.one M (g.idx (y_idx k)) (chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s)))
            (deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) s) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le ha'b'.le] at hs; rw [hd_s s hs]
      have hcon2 : ∫ τ in (0 : ℝ)..1,
            Target.one M (g.idx (y_idx k)) (chartAt E (g.idx (y_idx k)) (γ_edge τ))
              (deriv (fun τ' => chartAt E (g.idx (y_idx k)) (γ_edge τ')) τ) =
          ∫ τ in (0 : ℝ)..1, (b' - a') *
            Target.one M (g.idx (y_idx k)) (chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), (b' - a') * τ + a')))
              (deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) ((b' - a') * τ + a')) :=
        intervalIntegral.integral_congr fun τ hτ => by
          rw [Set.uIcc_of_le zero_le_one] at hτ
          rw [hd_τ τ hτ, _root_.map_smul, smul_eq_mul]
          have hlin : s_lin τ = (b' - a') * τ + a' := by dsimp only [s_lin]; ring
          simp only [γ_edge, hlin]
      have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (c := b' - a') (d := a')
        (f := fun s => Target.one M (g.idx (y_idx k)) (chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s)))
          (deriv (fun s' => chartAt E (g.idx (y_idx k)) (u ((t_e : AN.AngleCircle), s'))) s))
      rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
      rw [hcon1, hcon2, intervalIntegral.integral_const_mul, hsub]
    -- Show `vj (j.val + 1)` is `C²` at `(s, t_e)` for all `s ∈ [a', b']` (using periodic index `j'`).
    let j' : Fin K := ⟨(j.val + 1) % K, Nat.mod_lt _ hK_pos⟩
    have ht_e_eq : (t_e : AN.AngleCircle) = (tj j'.val : AN.AngleCircle) := by
      by_cases hlast : j.val + 1 < K
      · have hmod : j'.val = j.val + 1 := Nat.mod_eq_of_lt hlast
        rw [hmod]
      · have heqK : j.val + 1 = K := by omega
        have hmod : j'.val = 0 := by simp [j', heqK]
        rw [hmod, ht0]
        change ((tj (j.val + 1) : ℝ) : AN.AngleCircle) = ((0 : ℝ) : AN.AngleCircle)
        rw [heqK, htK, QuotientAddGroup.eq]
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩
    have hvj_next_sm : ∀ s ∈ Set.Icc a' b', ContDiffAt ℝ 2 (vj (j.val + 1)) (s, t_e) := by
      intro s hs
      have hsm_j' := hvj_sm j' s hs (tj j'.val) ⟨le_rfl, htj_le j'.val⟩
      have hshift : ∀ q : ℝ × ℝ, vj (j.val + 1) q = vj j'.val (q.1, q.2 + (tj j'.val - t_e)) := by
        intro q
        have hidx : y_idx (j.val + 1) = y_idx j'.val := by simp [y_idx, j']
        have hang : ((q.2 + (tj j'.val - t_e) : ℝ) : AN.AngleCircle) = (q.2 : AN.AngleCircle) := by
          have hsub : ((tj j'.val - t_e : ℝ) : AN.AngleCircle) = 0 := by
            rw [QuotientAddGroup.mk_sub, sub_eq_zero, ht_e_eq]
          rw [QuotientAddGroup.mk_add, hsub, add_zero]
        simp only [vj, hidx, hang]
      have hfun : vj (j.val + 1) = vj j'.val ∘ (fun q : ℝ × ℝ => (q.1, q.2 + (tj j'.val - t_e))) := funext hshift
      rw [hfun]
      have htr_sm : ContDiff ℝ 2 (fun q : ℝ × ℝ => (q.1, q.2 + (tj j'.val - t_e))) :=
        contDiff_fst.prod (contDiff_snd.add contDiff_const)
      have hpt : (s, t_e + (tj j'.val - t_e)) = (s, tj j'.val) := by ring_nf
      exact (hpt.symm ▸ hsm_j').comp (s, t_e) htr_sm.contDiffAt
    have hVj_eq : Vj j.val t_e = pathInt (Target.one M p) (fun τ => chartAt E p (γ_edge τ)) :=
      hV_eq_pathInt j.val fun s hs => hvj_sm j s hs t_e ⟨htj_le j.val, le_rfl⟩
    have hVj1_eq : Vj (j.val + 1) t_e = pathInt (Target.one M p') (fun τ => chartAt E p' (γ_edge τ)) :=
      hV_eq_pathInt (j.val + 1) hvj_next_sm
    -- Apply `Target.transfer` to `γ_edge`:
    have hγ_tr : pathInt (Target.one M p) (fun τ => chartAt E p (γ_edge τ)) =
        H_tr (chartAt E p (γ_edge 1)) - H_tr (chartAt E p (γ_edge 0)) +
          pathInt (Target.one M p') (fun τ => chartAt E p' (γ_edge τ)) := by
      refine hH_tr γ_edge (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
      · have hs_mem : s_lin τ ∈ Set.Icc a' b' := ⟨by simp only [s_lin]; nlinarith only [hτ.1, ha'b'],
          by simp only [s_lin]; nlinarith only [hτ.2, ha'b']⟩
        have hw₀ : ((s_lin τ : ℂ) + (t_e : ℂ) * Complex.I) ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
          simp; exact ⟨by linarith only [hs_mem.1, ha'_eq, hT_pos], by linarith only [hs_mem.2, hb'_eq, hT_pos]⟩
        let φ_e : ℝ → ℂ := fun τ' => (s_lin τ' : ℂ) + (t_e : ℂ) * Complex.I
        have hcomp : γ_edge = uC ∘ φ_e := funext fun τ' => by simp [γ_edge, uC, φ_e]
        rw [hcomp]
        have h1 : ContinuousAt uC (φ_e τ) := hu.1.continuousOn.continuousAt (hopen_strip.mem_nhds hw₀)
        have h2 : ContinuousAt φ_e τ :=
          ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).add
            continuous_const).continuousAt
        exact ContinuousAt.comp h1 h2
      · have hs_mem : s_lin τ ∈ Set.Icc a' b' := ⟨by simp only [s_lin]; nlinarith only [hτ.1, ha'b'],
          by simp only [s_lin]; nlinarith only [hτ.2, ha'b']⟩
        have h1 := (hu_rect_dist j (s_lin τ) hs_mem t_e ⟨htj_le j.val, le_rfl⟩).1
        have h2 : r_y y ≤ g.δ₁ / 4 := (hry_le y).trans (min_le_right _ _)
        linarith only [h1, h2, g.δ₁pos]
      · have hs_mem : s_lin τ ∈ Set.Icc a' b' := ⟨by simp only [s_lin]; nlinarith only [hτ.1, ha'b'],
          by simp only [s_lin]; nlinarith only [hτ.2, ha'b']⟩
        have hsm := hvj_sm j (s_lin τ) hs_mem t_e ⟨htj_le j.val, le_rfl⟩
        have hfun : (fun τ' => chartAt E p (γ_edge τ')) = vj j.val ∘ (fun τ' => (s_lin τ', t_e)) := rfl
        rw [hfun]
        exact (hsm.of_le (by norm_num)).comp τ
          ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).prod contDiffAt_const)
    -- Construct the short straight segment `σ_path` in chart `p` joining `γ_edge 0` to `γ_edge 1`!
    set a₀ : E := chartAt E p (γ_edge 0)
    set a₁ : E := chartAt E p (γ_edge 1)
    have ha₀_ball : a₀ ∈ Metric.ball (chartAt E p y) (ρ_y' y) := by
      have := hvj_mem j a' ⟨le_rfl, ha'b'.le⟩ t_e ⟨htj_le j.val, le_rfl⟩
      simpa only [a₀, γ_edge, s_lin, zero_mul, add_zero, vj, p, y] using this
    have ha₁_ball : a₁ ∈ Metric.ball (chartAt E p y) (ρ_y' y) := by
      have := hvj_mem j b' ⟨ha'b'.le, le_rfl⟩ t_e ⟨htj_le j.val, le_rfl⟩
      simpa only [a₁, γ_edge, s_lin, one_mul, add_sub_cancel, vj, p, y] using this
    let seg_p : ℝ → E := fun τ => (1 - τ) • a₀ + τ • a₁
    let σ_path : ℝ → X := fun τ => (chartAt E p).symm (seg_p τ)
    have hseg_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, seg_p τ ∈ Metric.ball (chartAt E p y) (ρ_y' y) :=
      fun τ hτ => convex_ball (chartAt E p y) (ρ_y' y) ha₀_ball ha₁_ball (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
    have hseg_tgt : ∀ τ ∈ Set.Icc (0 : ℝ) 1, seg_p τ ∈ (chartAt E p).target := fun τ hτ =>
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y) (hρy'_prop y _ (hseg_ball τ hτ)).1
    have hseg_ch : ∀ τ ∈ Set.Icc (0 : ℝ) 1, chartAt E p (σ_path τ) = seg_p τ :=
      fun τ hτ => (chartAt E p).right_inv (hseg_tgt τ hτ)
    have hσ0 : chartAt E p (σ_path 0) = a₀ := by rw [hseg_ch 0 ⟨le_rfl, zero_le_one⟩]; simp [seg_p]
    have hσ1 : chartAt E p (σ_path 1) = a₁ := by rw [hseg_ch 1 ⟨zero_le_one, le_rfl⟩]; simp [seg_p]
    have hσ_tr : pathInt (Target.one M p) (fun τ => chartAt E p (σ_path τ)) =
        H_tr (chartAt E p (σ_path 1)) - H_tr (chartAt E p (σ_path 0)) +
          pathInt (Target.one M p') (fun τ => chartAt E p' (σ_path τ)) := by
      refine hH_tr σ_path (fun τ hτ => ?_) (fun τ hτ => (hρy'_prop y _ (hseg_ball τ hτ)).2.2) (fun τ hτ => ?_)
      · exact ((chartAt E p).continuousAt_symm (hseg_tgt τ hτ)).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousAt
      · have hopen_seg : ∀ᶠ τ' in 𝓝 τ, seg_p τ' ∈ (chartAt E p).target :=
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            ((chartAt E p).open_target.mem_nhds (hseg_tgt τ hτ))
        have hev : (fun τ' => chartAt E p (σ_path τ')) =ᶠ[𝓝 τ] seg_p := by
          filter_upwards [hopen_seg] with τ' hτ'; exact (chartAt E p).right_inv hτ'
        exact (((contDiffAt_const.sub contDiffAt_id).smul contDiffAt_const).add
          (contDiffAt_id.smul contDiffAt_const)).congr_of_eventuallyEq hev
    rw [hσ0, hσ1] at hσ_tr
    have hdiff_eq : Vj (j.val + 1) t_e - Vj j.val t_e =
        pathInt (Target.one M p') (fun τ => chartAt E p' (σ_path τ)) -
          pathInt (Target.one M p) (fun τ => chartAt E p (σ_path τ)) := by
      rw [hVj_eq, hVj1_eq]
      linarith only [hγ_tr, hσ_tr]
    -- Bound `‖a₁ - a₀‖ ≤ ε_ch`:
    have ha_close : ‖a₁ - a₀‖ ≤ ε_ch := by
      have h0d := hu_rect_dist j a' ⟨le_rfl, ha'b'.le⟩ t_e ⟨htj_le j.val, le_rfl⟩
      have h1d := hu_rect_dist j b' ⟨ha'b'.le, le_rfl⟩ t_e ⟨htj_le j.val, le_rfl⟩
      have htri := dist_triangle (u ((t_e : AN.AngleCircle), b')) (γ.angleLoop (t_e : AN.AngleCircle)) (u ((t_e : AN.AngleCircle), a'))
      rw [dist_comm (γ.angleLoop (t_e : AN.AngleCircle)) (u ((t_e : AN.AngleCircle), a'))] at htri
      have hη_le : η ≤ η_ch_y y := ((min_le_right _ _).trans (min_le_left _ _)).trans (hηch y (hy_idx_S j.val))
      have hclose_u := hηchy y _ _ h1d.1.le h0d.1.le (by linarith only [htri, h0d.2, h1d.2, hη_le])
      simpa only [a₀, a₁, γ_edge, s_lin, zero_mul, add_zero, one_mul, add_sub_cancel] using hclose_u
    -- Bound `|pathInt (one M p) (chart p ∘ σ_path)| ≤ B_lam_max * ε_ch`:
    have hseg_d : ∀ τ : ℝ, HasDerivAt seg_p (a₁ - a₀) τ := fun τ => by
      have h1 := ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const a₀
      have h2 := (hasDerivAt_id τ).smul_const a₁
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hb_p : |pathInt (Target.one M p) (fun τ => chartAt E p (σ_path τ))| ≤ B_lam_max * ε_ch := by
      unfold pathInt
      have hpt : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
          ‖Target.one M p (chartAt E p (σ_path τ)) (deriv (fun τ' => chartAt E p (σ_path τ')) τ)‖ ≤ B_lam_max * ε_ch := by
        intro τ hτ
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hτI : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
        have hopen_seg : ∀ᶠ τ' in 𝓝 τ, seg_p τ' ∈ (chartAt E p).target :=
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            ((chartAt E p).open_target.mem_nhds (hseg_tgt τ hτI))
        have hev : (fun τ' => chartAt E p (σ_path τ')) =ᶠ[𝓝 τ] seg_p := by
          filter_upwards [hopen_seg] with τ' hτ'; exact (chartAt E p).right_inv hτ'
        rw [hseg_ch τ hτI, hev.deriv_eq, (hseg_d τ).deriv]
        have hlam_le : ‖Target.one M p (seg_p τ)‖ ≤ B_lam_max :=
          ((hform_bd y _ (hρy'_prop y _ (hseg_ball τ hτI)).1).2).trans
            (Finset.single_le_sum (fun z _ => hBlam_nn z) (hy_idx_S j.val))
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hlam_le ha_close (norm_nonneg _) hBlamm_nn)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at h1
      exact h1
    -- Bound `|pathInt (one M p') (chart p' ∘ σ_path)| ≤ B_lam_max * B_tr_max * ε_ch`:
    have hb_p' : |pathInt (Target.one M p') (fun τ => chartAt E p' (σ_path τ))| ≤ B_lam_max * B_tr_max * ε_ch := by
      unfold pathInt
      have hpair_mem : (y, y') ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy_idx_S j.val, hy_idx_S (j.val + 1)⟩, hy_adj_dist j⟩
      have hBtr_le : B_tr_fn (y, y') ≤ B_tr_max := Finset.single_le_sum (fun q _ => hBtr_nn q) hpair_mem
      have hBtr_spec : ∀ a ∈ Metric.closedBall (chartAt E p p) (3 * g.r p / 4) ∩ Metric.closedBall (chartAt E p y) (g.ρ / 2),
          ‖fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) a‖ ≤ B_tr_fn (y, y') := by
        intro a ha
        have hspec := (Classical.choose_spec (htr_const y y' (hy_adj_dist j))).2 a ha
        have hval : B_tr_fn (y, y') = Classical.choose (htr_const y y' (hy_adj_dist j)) := dif_pos (hy_adj_dist j)
        rw [hval]; exact hspec
      have hpt : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
          ‖Target.one M p' (chartAt E p' (σ_path τ)) (deriv (fun τ' => chartAt E p' (σ_path τ')) τ)‖ ≤
            B_lam_max * B_tr_max * ε_ch := by
        intro τ hτ
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hτI : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
        have hprop := hρy'_prop y (seg_p τ) (hseg_ball τ hτI)
        have hdist_y' : dist (σ_path τ) y' < g.ℓ := by
          have ha_Bx : seg_p τ ∈ Target.Bx g y := Metric.closedBall_subset_ball (by linarith only [g.rpos p]) hprop.1
          have ha_W : seg_p τ ∈ Target.Wx g y := ⟨Metric.closedBall_subset_ball (half_lt_self g.ρpos) hprop.2.1, ha_Bx⟩
          have hback := g.back y (seg_p τ) ha_W.1 ha_W.2
          have htri := dist_triangle (σ_path τ) y y'
          linarith only [htri, hback, hy_adj_dist j, g.ηle, g.δle, g.ℓpos]
        have hnear' := g.near y' (σ_path τ) hdist_y'
        have hK'_mem : chartAt E p' (σ_path τ) ∈ Metric.closedBall (chartAt E p' p') (3 * g.r p' / 4) := by
          rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hnear'; linarith only [hnear'.2, g.rpos p']
        have hlam'_le : ‖Target.one M p' (chartAt E p' (σ_path τ))‖ ≤ B_lam_max :=
          ((hform_bd y' _ hK'_mem).2).trans (Finset.single_le_sum (fun z _ => hBlam_nn z) (hy_idx_S (j.val + 1)))
        have htr_sm := Target.trans_smooth p p' (hseg_tgt τ hτI) hnear'.1
        have htr_d : HasDerivAt (fun τ' => chartAt E p' (σ_path τ'))
            (fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) (seg_p τ) (a₁ - a₀)) τ :=
          ((htr_sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt τ (hseg_d τ)
        rw [htr_d.deriv]
        have hfd_le : ‖fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) (seg_p τ)‖ ≤ B_tr_max :=
          (hBtr_spec (seg_p τ) ⟨hprop.1, hprop.2.1⟩).trans hBtr_le
        have hvec_le : ‖fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) (seg_p τ) (a₁ - a₀)‖ ≤ B_tr_max * ε_ch :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hfd_le ha_close (norm_nonneg _) hBtrm_nn)
        calc ‖Target.one M p' (chartAt E p' (σ_path τ)) (fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) (seg_p τ) (a₁ - a₀))‖
            ≤ ‖Target.one M p' (chartAt E p' (σ_path τ))‖ *
              ‖fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) (seg_p τ) (a₁ - a₀)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ B_lam_max * (B_tr_max * ε_ch) := mul_le_mul hlam'_le hvec_le (norm_nonneg _) hBlamm_nn
          _ = B_lam_max * B_tr_max * ε_ch := by ring
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at h1
      exact h1
    rw [hdiff_eq]
    have htri := abs_sub (pathInt (Target.one M p') (fun τ => chartAt E p' (σ_path τ)))
      (pathInt (Target.one M p) (fun τ => chartAt E p (σ_path τ)))
    nlinarith only [htri, hb_p, hb_p']
  -- Step 7: Sum `hgreen_j` over `j : Fin K`, telescope `Vj`, and bound the symplectic integral by `ε / 2`!
  have hVj_per : Vj K (tj K) = Vj 0 (tj 0) := by
    have h2pi : ((2 * Real.pi : ℝ) : AN.AngleCircle) = ((0 : ℝ) : AN.AngleCircle) := by
      rw [QuotientAddGroup.eq]; exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩
    have hvj_eq : ∀ q : ℝ × ℝ, vj K (q.1, q.2 + 2 * Real.pi) = vj 0 q := fun q => by
      have hang : ((q.2 + 2 * Real.pi : ℝ) : AN.AngleCircle) = (q.2 : AN.AngleCircle) := by
        rw [QuotientAddGroup.mk_add]; rw [h2pi]; exact add_zero _
      simp only [vj, hy_idx_0K, hang]
    unfold Vj
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ha'b'.le] at hs
    rw [hy_idx_0K, htK, ht0]
    have hpt_eq : vj K (s, 2 * Real.pi) = vj 0 (s, 0) := by simpa using hvj_eq (s, 0)
    have hfd_eq : fderiv ℝ (vj K) (s, 2 * Real.pi) (1, 0) = fderiv ℝ (vj 0) (s, 0) (1, 0) := by
      have h0 : ContDiffAt ℝ 2 (vj 0) (s, 0) := by
        simpa only [ht0] using hvj_sm ⟨0, hK_pos⟩ s hs (tj 0) ⟨le_rfl, htj_le 0⟩
      have hfun : (fun s' => vj K (s', 2 * Real.pi)) = fun s' => vj 0 (s', 0) := funext fun s' => by
        simpa using hvj_eq (s', 0)
      have hK_sm : ContDiffAt ℝ 2 (vj K) (s, 2 * Real.pi) := by
        have htr : vj K = vj 0 ∘ (fun q : ℝ × ℝ => (q.1, q.2 - 2 * Real.pi)) := funext fun q => by
          simpa [sub_add_cancel] using hvj_eq (q.1, q.2 - 2 * Real.pi)
        rw [htr]
        have hpt : (s, 2 * Real.pi - 2 * Real.pi) = (s, 0) := by simp
        exact (hpt.symm ▸ h0).comp (s, 2 * Real.pi) (contDiff_fst.prod (contDiff_snd.sub contDiff_const)).contDiffAt
      have hd1 : HasDerivAt (fun s' => vj K (s', 2 * Real.pi)) (fderiv ℝ (vj K) (s, 2 * Real.pi) (1, 0)) s := by
        simpa only [Function.comp_def, id_eq] using
          (hK_sm.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prod (hasDerivAt_const s (2 * Real.pi)))
      have hd2 : HasDerivAt (fun s' => vj 0 (s', 0)) (fderiv ℝ (vj 0) (s, 0) (1, 0)) s := by
        simpa only [Function.comp_def, id_eq] using
          (h0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prod (hasDerivAt_const s (0 : ℝ)))
      rw [← hd1.deriv, hfun, hd2.deriv]
    rw [hpt_eq, hfd_eq]
  -- Symplectic integrand continuity on `[a', b'] × [0, 2π]`:
  let symp_f : ℝ × ℝ → ℝ := fun q =>
    M.symp.omega (uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) Complex.I)
  have hsymp_cont_j : ∀ j : Fin K, ContinuousOn symp_f (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) := by
    intro j
    have hcon : Set.EqOn symp_f (fun q => Target.form M (g.idx (y_idx j.val)) (vj j.val q)
        (fderiv ℝ (vj j.val) q (1, 0)) (fderiv ℝ (vj j.val) q (0, 1)))
        (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) :=
      fun q hq => (hform_eq j q.1 hq.1 q.2 hq.2).symm
    refine ContinuousOn.congr (fun q hq => ?_) hcon
    have hsm := hvj_sm j q.1 hq.1 q.2 hq.2
    have hmem_tgt : vj j.val q ∈ (chartAt E (g.idx (y_idx j.val))).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos (g.idx (y_idx j.val))])).trans (g.sub (y_idx j.val))
        (hρy'_prop (y_idx j.val) _ (hvj_mem j q.1 hq.1 q.2 hq.2)).1
    have hc_form : ContinuousAt (fun q' => Target.form M (g.idx (y_idx j.val)) (vj j.val q')) q :=
      ((Target.form_smooth M (g.idx (y_idx j.val))).continuousOn.continuousAt
        ((chartAt E (g.idx (y_idx j.val))).open_target.mem_nhds hmem_tgt)).comp hsm.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ (vj j.val)) q := (hsm.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (ca_apply (ca_apply hc_form (ca_apply hc_dv continuousAt_const))
      (ca_apply hc_dv continuousAt_const)).continuousWithinAt
  have hsymp_int_s : ∀ s ∈ Set.Icc a' b', ∀ j : Fin K,
      IntervalIntegrable (fun t => symp_f (s, t)) volume (tj j.val) (tj (j.val + 1)) :=
    fun s hs j => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (htj_le j.val)]
      exact (hsymp_cont_j j).comp (f := fun t => (s, t)) (continuous_const.prod_mk continuous_id).continuousOn
        fun t ht => ⟨hs, ht⟩)
  have hsymp_outer_j : ∀ j : Fin K,
      IntervalIntegrable (fun s => ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t)) volume a' b' := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b'.le, ← MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    have hmeas_j : MeasurableSet (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hind : Integrable ((Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator symp_f)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (MeasureTheory.integrable_indicator_iff hmeas_j).2
        (((hsymp_cont_j j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    refine hind.integral_prod_left.congr (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioc a' b'
    · simp only [Set.indicator_of_mem hs, intervalIntegral.integral_of_le (htj_le j.val),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext t; by_cases ht : t ∈ Set.Ioc (tj j.val) (tj (j.val + 1)) <;> simp [hs, ht]
    · simp only [Set.indicator_of_not_mem hs]
      have h0 : (fun t => (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator symp_f (s, t)) = fun _ => 0 := by
        funext t; simp [hs]
      rw [h0, MeasureTheory.integral_zero]
  have hsymp_le : ∫ s in a'..b', ∫ t in (0 : ℝ)..(2 * Real.pi), symp_f (s, t) ≤ ε / 2 := by
    have hglue : ∫ s in a'..b', ∫ t in (0 : ℝ)..(2 * Real.pi), symp_f (s, t) =
        ∑ j : Fin K, ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t) := by
      rw [← intervalIntegral.integral_finset_sum fun j _ => hsymp_outer_j j]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ha'b'.le] at hs
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in (tj k)..(tj (k + 1)), symp_f (s, t)) K]
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk => hsymp_int_s s hs ⟨k, hk⟩, ht0, htK]
    rw [hglue]
    have hsum_green : ∑ j : Fin K, ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t) =
        (∑ j : Fin K, (Hj j.val b' - Hj j.val a')) +
        (∑ j : Fin K, (Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1)))) := by
      have h1 : ∑ j : Fin K, ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t) =
          ∑ j : Fin K, ((Hj j.val b' - Hj j.val a') - (Vj j.val (tj (j.val + 1)) - Vj j.val (tj j.val))) :=
        Finset.sum_congr rfl fun j _ => hgreen_j j
      rw [h1, Finset.sum_sub_distrib]
      have htele : ∑ j : Fin K, (Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj j.val)) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => Vj (k + 1) (tj (k + 1)) - Vj k (tj k)) K,
          Finset.sum_range_sub (fun k => Vj k (tj k)) K, hVj_per, sub_self]
      have hre : ∑ j : Fin K, (Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1))) +
          ∑ j : Fin K, (Vj j.val (tj (j.val + 1)) - Vj j.val (tj j.val)) = 0 := by
        rw [← Finset.sum_add_distrib]
        simpa only [sub_add_sub_cancel] using htele
      linarith only [hre]
    rw [hsum_green]
    have hH_sum : ∑ j : Fin K, (Hj j.val b' - Hj j.val a') ≤ ε / 4 := by
      calc ∑ j : Fin K, (Hj j.val b' - Hj j.val a')
          ≤ ∑ j : Fin K, |Hj j.val b' - Hj j.val a'| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin K, (2 * B_lam_max + B_ω_max * M_d * (2 * Real.pi / (K : ℝ))) * ε_ch :=
            Finset.sum_le_sum fun j _ => hH_bound j
        _ = (K : ℝ) * (2 * B_lam_max + B_ω_max * M_d * (2 * Real.pi / (K : ℝ))) * ε_ch := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ denom_H * ε_ch := mul_le_mul_of_nonneg_right (by dsimp only [denom_H]; linarith only) hεch_pos.le
        _ ≤ denom_H * (ε / (4 * denom_H)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hdenomH_pos.le
        _ = ε / 4 := by field_simp [hdenomH_pos.ne']; ring
    have hV_sum : ∑ j : Fin K, (Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1))) ≤ ε / 4 := by
      calc ∑ j : Fin K, (Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1)))
          ≤ ∑ j : Fin K, |Vj (j.val + 1) (tj (j.val + 1)) - Vj j.val (tj (j.val + 1))| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin K, B_lam_max * (1 + B_tr_max) * ε_ch :=
            Finset.sum_le_sum fun j _ => hV_bound j
        _ = (K : ℝ) * (B_lam_max * (1 + B_tr_max)) * ε_ch := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ denom_V * ε_ch := mul_le_mul_of_nonneg_right (by dsimp only [denom_V]; linarith only) hεch_pos.le
        _ ≤ denom_V * (ε / (4 * denom_V)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hdenomV_pos.le
        _ = ε / 4 := by field_simp [hdenomV_pos.ne']; ring
    linarith only [hH_sum, hV_sum]
  -- Step 8: Bound the Hamiltonian term `(1 / 2π) ∫_0^{2π} ∫_{a'}^{b'} d_X H(∂_s u) ≤ ε / 2`!
  let ham_f : ℝ × ℝ → ℝ := fun q =>
    (1 / (2 * Real.pi)) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun y => σ.hamiltonian (ℓ q.1) y (((q.2 / (2 * Real.pi) : ℝ) : AN.FloerTime)))
      (uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (1 : ℂ)))
  have hham_line : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∫ s in a'..b', ham_f (s, t) ≤ (1 / (2 * Real.pi)) * (ε / 2) := by
    intro t _ht
    set τ : AN.FloerTime := ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
    let ut : ℝ → X := fun s => u ((t : AN.AngleCircle), s)
    have hut_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ut (Set.Ioo (a' - 1) (b' + 1)) := by
      have hfun : ut = uC ∘ (fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) := funext fun s => by simp [ut, uC]
      rw [hfun]
      have hι_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) (Set.Ioo (a' - 1) (b' + 1)) :=
        (Complex.ofRealCLM.contDiff.add contDiff_const).contMDiff.contMDiffOn
      exact hu.1.comp hι_sm fun s hs => by
        have hre : ((s : ℂ) + (t : ℂ) * Complex.I).re = s := by simp
        change a < ((s : ℂ) + (t : ℂ) * Complex.I).re ∧ ((s : ℂ) + (t : ℂ) * Complex.I).re < b
        rw [hre]
        exact ⟨by linarith only [hs.1, ha'_eq, hT_eq, hTbn_pos], by linarith only [hs.2, hb'_eq, hT_eq, hTbn_pos]⟩
    have hvar_bd := hΔ_var ℓ hℓ ut ha'b'.le hut_sm τ
    have hcon_ham : ∫ s in a'..b', ham_f (s, t) =
        (1 / (2 * Real.pi)) * ∫ s in a'..b', @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y τ)
          (ut s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ut s (1 : ℝ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ha'b'.le] at hs
      have hw₀ : ((s : ℂ) + (t : ℂ) * Complex.I) ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
        simp; exact ⟨by linarith only [hs.1, ha'_eq, hT_pos], by linarith only [hs.2, hb'_eq, hT_pos]⟩
      have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) :=
        (hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀)).mdifferentiableAt (by simp)
      have hι_d : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
      have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ut s (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) := by
        have hfun : ut = uC ∘ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) := funext fun s' => by simp [ut, uC]
        rw [hfun]
        have hc := DFunLike.congr_fun (mfderiv_comp s huC_md hι_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ) := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ)
          rw [fderiv_deriv]; exact hι_d.deriv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC ((s : ℂ) + (t : ℂ) * Complex.I)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ)) at hc
        rw [hc, h1]
      have hu_eq : uC ((s : ℂ) + (t : ℂ) * Complex.I) = ut s := by simp [uC, ut]
      simp only [ham_f, hds, τ, id_eq]
      have hgen : ∀ (x₁ x₂ : X), x₁ = x₂ →
          ∀ (v₁ : TangentSpace 𝓘(ℝ, E) x₁) (v₂ : TangentSpace 𝓘(ℝ, E) x₂), HEq v₁ v₂ →
            1 / (2 * Real.pi) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₁ v₁) =
            1 / (2 * Real.pi) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y (((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) x₂ v₂) := by
        rintro x₁ _ rfl v₁ v₂ h1; cases eq_of_heq h1; rfl
      exact hgen _ _ hu_eq _ _ HEq.rfl
    rw [hcon_ham]
    have hclose_end : |σ.hamiltonian (ℓ b') (ut b') τ - σ.hamiltonian (ℓ a') (ut a') τ| ≤ ε / 4 := by
      have ha'_bn : a' ∈ Set.Ioo (a + T_bn) (b - T_bn) := ⟨by linarith only [ha'_eq, hT_eq], by linarith only [ha'b', hb'_eq, hT_eq]⟩
      have hb'_bn : b' ∈ Set.Ioo (a + T_bn) (b - T_bn) := ⟨by linarith only [ha'b', ha'_eq, hT_eq], by linarith only [hb'_eq, hT_eq]⟩
      have ha'_in : a' ∈ Set.Ioo a b := ⟨by linarith only [ha'_eq, hT_pos], by linarith only [ha'b', hb'_eq, hT_pos]⟩
      have hb'_in : b' ∈ Set.Ioo a b := ⟨by linarith only [ha'b', ha'_eq, hT_pos], by linarith only [hb'_eq, hT_pos]⟩
      have h1 : dist (ut a') (γ.angleLoop (t : AN.AngleCircle)) < η := hγ a' ha'_bn (t : AN.AngleCircle)
      have h2 : dist (ut b') (γ.angleLoop (t : AN.AngleCircle)) < η := hγ b' hb'_bn (t : AN.AngleCircle)
      have htri := dist_triangle (ut b') (γ.angleLoop (t : AN.AngleCircle)) (ut a')
      rw [dist_comm (γ.angleLoop (t : AN.AngleCircle)) (ut a')] at htri
      have hη_H : η ≤ η_H := ((min_le_right _ _).trans (min_le_right _ _))
      exact hH_close (ℓ b') (ℓ a') (hℓW b' hb'_in).2 (hℓW a' ha'_in).2 (ut b') (ut a')
        (by linarith only [htri, h1, h2, hη_H]) τ
    have hCΔ_δ : C_Δ * ∫ s in a'..b', morseVelocityNorm ℓ s ≤ ε / 4 := by
      have h1 : C_Δ * ∫ s in a'..b', morseVelocityNorm ℓ s ≤ C_Δ * δ_m := mul_le_mul_of_nonneg_left hvar hCΔ_nn
      have h4 : C_Δ * δ_m ≤ ε / 4 := by
        dsimp only [δ_m]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hε, hCΔ_nn]
      linarith only [h1, h4]
    have hinner_le : ∫ s in a'..b', @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y τ)
        (ut s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ut s (1 : ℝ))) ≤ ε / 2 := by
      have h1 := abs_sub_le_iff.1 hvar_bd
      have h2 := abs_le.1 hclose_end
      linarith only [h1.2, h2.2, hCΔ_δ]
    exact mul_le_mul_of_nonneg_left hinner_le (by positivity)
  -- Step 9: Combine `symp_f + ham_f = rescaledFloerDensity = AN.floerEnergyDensity` and convert to `∫⁻`!
  let dens_f : ℝ × ℝ → ℝ := fun q => rescaledFloerDensity σ ℓ 0 1 uC ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
  have hdens_split : ∀ q ∈ Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      dens_f q = symp_f q + ham_f q := fun q hq => by
    have hw : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
      simp; exact ⟨by linarith only [hq.1.1, ha'_eq, hT_pos], by linarith only [hq.1.2, hb'_eq, hT_pos]⟩
    have h := (rescaledFloerDensity_eq_symp_add_ham hu hw).2
    have hre : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).re = q.1 := by simp
    have him : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).im = q.2 := by simp
    have hfn : (fun y => σ.hamiltonian (ℓ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).re) y
        (((0 + 1 * ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
      (fun y => σ.hamiltonian (ℓ q.1) y (((q.2 / (2 * Real.pi) : ℝ) : AN.FloerTime))) := by
      funext y; rw [hre, him, zero_add, one_mul]
    rw [hfn] at h
    simpa only [dens_f, symp_f, ham_f, id_eq] using h
  have hdens_nn : ∀ q ∈ Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ dens_f q := fun q hq => by
    have hw : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
      simp; exact ⟨by linarith only [hq.1.1, ha'_eq, hT_pos], by linarith only [hq.1.2, hb'_eq, hT_pos]⟩
    exact rescaledFloerDensity_nonneg hu hw
  -- `dens_f` is bounded on `[a', b'] × [0, 2π]` (by `B_dens`) and continuous on each subrectangle (via `symp_f` and `ham_f`),
  -- or even simpler: `dens_f (s, t) = ω(∂_s u, J ∂_s u)` is continuous on each subrectangle `j : Fin K`!
  have hdens_cont_j : ∀ j : Fin K, ContinuousOn dens_f (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) := by
    intro j
    obtain ⟨FJ, hFJ_sm, hFJ_eq⟩ := σ.complex_smooth
    set y := y_idx j.val
    set p := g.idx y
    set φ := extChartAt 𝓘(ℝ, E) p
    have hI2 : IsManifold 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1) X := M.symp.manifold.of_le (WithTop.coe_le_coe.2 le_top)
    have hT_fwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source)
        (Bundle.TotalSpace.proj ⁻¹' (chartAt E p).source) :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p) (n := 1 + 1)).contMDiffOn_tangentMapWithin
        (m := 1) le_rfl (chartAt E p).open_source.uniqueMDiffOn
    have hT_bwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target)
        (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := p) (n := 1 + 1)).contMDiffOn_tangentMapWithin
        (m := 1) le_rfl (isOpen_extChartAt_target p).uniqueMDiffOn
    -- Actually `dens_f = symp_f + ham_f`, and `dens_f` on `[a', b'] × [0, 2π]` is ALSO `rescaledFloerDensity` = `ω(∂_s u, J ∂_s u)`!
    -- Even easier: `dens_f (s, t) = Target.form M p (vj j (s, t)) (∂_s vj) (Jh (ℓ s, vj j (s, t), ∂_s vj))`!
    have hcon : Set.EqOn dens_f (fun q =>
        Target.form M p (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0))
          (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
            (FJ ((ℓ q.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
              ⟨vj j.val q, fderiv ℝ (vj j.val) q (1, 0)⟩))).2)
        (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) := by
      intro q hq
      set w₀ : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
      have hw₀ : w₀ ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
        simp [w₀]; exact ⟨by linarith only [hq.1.1, ha'_eq, hT_pos], by linarith only [hq.1.2, hb'_eq, hT_pos]⟩
      have h1 := (rescaledFloerDensity_eq_symp_add_ham hu hw₀).1
      have hdist_y : dist (uC w₀) y < g.ℓ := by
        have h1d := (hu_rect_dist j q.1 hq.1 q.2 hq.2).1
        have h2d : r_y y ≤ g.δ₁ / 4 := (hry_le y).trans (min_le_right _ _)
        have hu_eq : uC w₀ = u ((q.2 : AN.AngleCircle), q.1) := by simp [uC, w₀]
        rw [hu_eq]; linarith only [h1d, h2d, g.δ₁le, g.ℓpos]
      have hnear := g.near y (uC w₀) hdist_y
      have hmem_tgt : vj j.val q ∈ (chartAt E p).target :=
        (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)
          (hρy'_prop y _ (hvj_mem j q.1 hq.1 q.2 hq.2)).1
      have hat : vj j.val q ∈ φ.target := by rw [Target.ext_target]; exact hmem_tgt
      have hu_eq : uC w₀ = u ((q.2 : AN.AngleCircle), q.1) := by simp [uC, w₀]
      have hinv_pt : φ.symm (vj j.val q) = uC w₀ := by
        change (chartAt E p).symm (chartAt E p (u ((q.2 : AN.AngleCircle), q.1))) = uC w₀
        rw [← hu_eq, (chartAt E p).left_inv hnear.1]
      have has : uC w₀ ∈ φ.source := by rw [extChartAt_source]; exact hnear.1
      have hvs_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ) := by
        have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
          (hu.1.contMDiffAt (hopen_strip.mem_nhds hw₀)).mdifferentiableAt (by simp)
        have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀) :=
          (contMDiffAt_extChartAt' (n := ∞) hnear.1).mdifferentiableAt (by simp)
        have hv_eq : vj j.val = ((chartAt E p) ∘ uC) ∘ (fun r : ℝ × ℝ => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I) := by
          funext r; simp [vj, uC, p, y]
        have hfd_vj : fderiv ℝ (vj j.val) q (1, 0) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) := by
          have hι : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (q.2 : ℂ) * Complex.I) (1 : ℂ) q.1 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := q.1)).add_const ((q.2 : ℂ) * Complex.I)
          have hd1 : HasDerivAt (fun s' => vj j.val (s', q.2)) (fderiv ℝ (vj j.val) q (1, 0)) q.1 := by
            simpa only [Function.comp_def, id_eq] using
              ((hvj_sm j q.1 hq.1 q.2 hq.2).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1
                ((hasDerivAt_id q.1).prod (hasDerivAt_const q.1 q.2))
          have hd2 : HasDerivAt (((chartAt E p) ∘ uC) ∘ (fun s' : ℝ => (s' : ℂ) + (q.2 : ℂ) * Complex.I))
              (fderiv ℝ ((chartAt E p) ∘ uC) w₀ (1 : ℂ)) q.1 :=
            ((mdifferentiableAt_iff_differentiableAt.1 (hch_md.comp w₀ huC_md)).hasFDerivAt).comp_hasDerivAt q.1 hι
          have heq_f : (fun s' => vj j.val (s', q.2)) = ((chartAt E p) ∘ uC) ∘ (fun s' : ℝ => (s' : ℂ) + (q.2 : ℂ) * Complex.I) := by
            funext s'; simp [vj, uC, p, y]
          have h3 : fderiv ℝ (vj j.val) q (1, 0) = fderiv ℝ ((chartAt E p) ∘ uC) w₀ (1 : ℂ) := by
            rw [← hd1.deriv, heq_f, hd2.deriv]
          have h4 := DFunLike.congr_fun (mfderiv_comp w₀ hch_md huC_md) (1 : ℂ)
          rw [mfderiv_eq_fderiv] at h4
          exact h3.trans h4
        rw [hfd_vj]
        have hv_eq2 : vj j.val q = φ (uC w₀) := by simp [vj, uC, w₀, φ, p, y]
        rw [hv_eq2]
        exact (chartEquiv 𝓘(ℝ, E) p has).symm_apply_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))
      have htb : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨vj j.val q, fderiv ℝ (vj j.val) q (1, 0)⟩ =
          ⟨uC w₀, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)⟩ := by
        refine Bundle.TotalSpace.ext hinv_pt ?_
        change HEq (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))
        rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hat]
        exact heq_of_eq hvs_eq
      dsimp only
      rw [htb, hFJ_eq (ℓ q.1) (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))]
      have htf : (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
          ⟨uC w₀, (σ.almostComplex (ℓ q.1)).endo (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))⟩).2 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (uC w₀)
            ((σ.almostComplex (ℓ q.1)).endo (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))) := by
        simp only [tangentMapWithin, mfderivWithin_of_isOpen (chartAt E p).open_source hnear.1]
      rw [htf]
      change dens_f q = Target.form M p (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (uC w₀)
          ((σ.almostComplex (ℓ q.1)).endo (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ))))
      rw [Target.form_apply, Target.chart_form M p hmem_tgt]
      have hv_eq2 : vj j.val q = φ (uC w₀) := by simp [vj, uC, w₀, φ, p, y]
      have hinv2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (vj j.val q)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (uC w₀)
            ((σ.almostComplex (ℓ q.1)).endo (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)))) =
          (σ.almostComplex (ℓ q.1)).endo (uC w₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)) := by
        rw [hv_eq2]
        exact (chartEquiv 𝓘(ℝ, E) p has).symm_apply_apply _
      rw [hinv2]
      change dens_f q = (M.symp.omega (φ.symm (vj j.val q)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0)))
        (((σ.almostComplex (ℓ q.1)).endo (uC w₀)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ)))
      rw [hvs_eq, hinv_pt]
      simpa only [dens_f, w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using h1
    refine ContinuousOn.congr (fun q hq => ?_) hcon
    have hsm := hvj_sm j q.1 hq.1 q.2 hq.2
    have hmem_tgt : vj j.val q ∈ (chartAt E p).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)
        (hρy'_prop y _ (hvj_mem j q.1 hq.1 q.2 hq.2)).1
    have hat : vj j.val q ∈ φ.target := by rw [Target.ext_target]; exact hmem_tgt
    have hc_form : ContinuousAt (fun q' => Target.form M p (vj j.val q')) q :=
      ((Target.form_smooth M p).continuousOn.continuousAt
        ((chartAt E p).open_target.mem_nhds hmem_tgt)).comp hsm.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ (vj j.val)) q := (hsm.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hc_vs : ContinuousAt (fun q' => fderiv ℝ (vj j.val) q' (1, 0)) q := ca_apply hc_dv continuousAt_const
    have hc_mk : ContinuousAt (fun q' => (⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩ : TangentBundle 𝓘(ℝ, E) E)) q := by
      let mkp : ℝ × ℝ → E × E := fun x => (vj j.val x, fderiv ℝ (vj j.val) x (1, 0))
      have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 0
          (fun z : E × E => (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, E) E)) (mkp q) :=
        (Bundle.contMDiffAt_totalSpace _ _).2
          ⟨contMDiffAt_fst, by simpa [trivializationAt_model_space_apply] using contMDiffAt_snd⟩
      have h2 : ContinuousAt mkp q := hsm.continuousAt.prod hc_vs
      exact ContinuousAt.comp h1.continuousAt h2
    have hc_bwd : ContinuousAt (fun q' => tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
        ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩) q :=
      (hT_bwd.continuousOn.continuousAt ((isOpen_extChartAt_target p).preimage
        (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))) |>.mem_nhds hat)).comp hc_mk
    have hc_FJ : ContinuousAt (fun q' => FJ ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
        ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩)) q := by
      have hpair : ContinuousAt (fun q' : ℝ × ℝ => ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩)) q :=
        (hℓ.2.2.1.continuous.comp continuous_fst).continuousAt.prod hc_bwd
      have hmem_FJ : ((ℓ q.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨vj j.val q, fderiv ℝ (vj j.val) q (1, 0)⟩) ∈ AN.floerSimplex n ×ˢ Set.univ := ⟨(ℓ q.1).property, trivial⟩
      exact (hFJ_sm.continuousOn _ hmem_FJ).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair.tendsto
          (Filter.Eventually.of_forall fun q' => ⟨(ℓ q'.1).property, trivial⟩))
    have hc_fwd : ContinuousAt (fun q' => tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
        (FJ ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩))) q := by
      let fFJ : ℝ × ℝ → TangentBundle 𝓘(ℝ, E) X := fun q' =>
        FJ ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩)
      have hproj_in : (fFJ q).1 ∈ (chartAt E p).source := by
        have h1 : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨vj j.val q, fderiv ℝ (vj j.val) q (1, 0)⟩ =
            ⟨φ.symm (vj j.val q), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0))⟩ := by
          refine Bundle.TotalSpace.ext rfl ?_
          change HEq (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0)))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (vj j.val q) (fderiv ℝ (vj j.val) q (1, 0)))
          rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hat]
        change (FJ ((ℓ q.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨vj j.val q, fderiv ℝ (vj j.val) q (1, 0)⟩)).1 ∈ _
        rw [h1, hFJ_eq (ℓ q.1) (φ.symm (vj j.val q)) _]
        have := φ.map_target hat; rwa [extChartAt_source] at this
      have hT_at : ContinuousAt (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source) (fFJ q) :=
        hT_fwd.continuousOn.continuousAt (((chartAt E p).open_source.preimage
          (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : X → Type _))).mem_nhds hproj_in)
      change ContinuousAt (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source ∘ fFJ) q
      exact hT_at.comp hc_FJ
    have hc_snd : ContinuousAt (fun q' => (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
        (FJ ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩))).2) q := by
      let f_fwd : ℝ × ℝ → TangentBundle 𝓘(ℝ, E) E := fun q' =>
        tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
          (FJ ((ℓ q'.1).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
            ⟨vj j.val q', fderiv ℝ (vj j.val) q' (1, 0)⟩))
      have h2 := (Bundle.contMDiffAt_totalSpace _ _).1
        (contMDiffAt_id (I := 𝓘(ℝ, E).tangent) (n := 0) (x := f_fwd q))
      have h2' : ContinuousAt (fun z : TangentBundle 𝓘(ℝ, E) E => (z.2 : E)) (f_fwd q) := by
        simpa [trivializationAt_model_space_apply] using h2.2.continuousAt
      change ContinuousAt ((fun z : TangentBundle 𝓘(ℝ, E) E => (z.2 : E)) ∘ f_fwd) q
      exact h2'.comp hc_fwd
    exact (ca_apply (ca_apply hc_form hc_vs) hc_snd).continuousWithinAt
  -- Assemble the `ℝ`-valued double integral of `dens_f` over `[a', b'] × [0, 2π]` via `hsymp_le` and `hham_line`!
  have hham_cont_j : ∀ j : Fin K, ContinuousOn ham_f (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) := by
    intro j
    have hcon : Set.EqOn ham_f (fun q => dens_f q - symp_f q)
        (Set.Icc a' b' ×ˢ Set.Icc (tj j.val) (tj (j.val + 1))) := fun q hq => by
      have htj_mem : q.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨(by simp [tj] : (0 : ℝ) ≤ tj 0).trans ((show tj 0 ≤ tj j.val by simp [tj]; positivity).trans hq.2.1),
         hq.2.2.trans (by
           have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
           rw [← htK]; simp only [tj]; exact mul_le_mul_of_nonneg_right hle (by positivity))⟩
      have hsp := hdens_split q ⟨hq.1, htj_mem⟩
      dsimp only; linarith only [hsp]
    exact ((hdens_cont_j j).sub (hsymp_cont_j j)).congr hcon
  have hham_int_j : ∀ j : Fin K,
      IntegrableOn ham_f (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun j =>
    ((hham_cont_j j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hdens_int_j : ∀ j : Fin K,
      IntegrableOn dens_f (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun j =>
    ((hdens_cont_j j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hsymp_int_j : ∀ j : Fin K,
      IntegrableOn symp_f (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun j =>
    ((hsymp_cont_j j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  -- Helper: `∫_{Ioc a' b' ×ˢ Ioc (tj j) (tj (j+1))} f = ∫ s in a'..b', ∫ t in (tj j)..(tj (j+1)), f (s, t)`
  -- and `= ∫ t in (tj j)..(tj (j+1)), ∫ s in a'..b', f (s, t)` for any `IntegrableOn f` on that box!
  have hbox_iter : ∀ (f : ℝ × ℝ → ℝ) (j : Fin K),
      IntegrableOn f (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) →
      (∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), f q
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
        ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), f (s, t)) ∧
      (∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), f q
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
        ∫ t in (tj j.val)..(tj (j.val + 1)), ∫ s in a'..b', f (s, t)) := by
    intro f j hf
    have hmeas : MeasurableSet (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hind : Integrable ((Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator f)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (MeasureTheory.integrable_indicator_iff hmeas).2 hf
    constructor
    · rw [← MeasureTheory.integral_indicator hmeas, MeasureTheory.integral_prod _ hind,
        intervalIntegral.integral_of_le ha'b'.le, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioc a' b'
      · simp only [Set.indicator_of_mem hs, intervalIntegral.integral_of_le (htj_le j.val),
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; funext t; by_cases ht : t ∈ Set.Ioc (tj j.val) (tj (j.val + 1)) <;> simp [hs, ht]
      · simp only [Set.indicator_of_not_mem hs]
        have h0 : (fun t => (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator f (s, t)) = fun _ => 0 := by
          funext t; simp [hs]
        rw [h0, MeasureTheory.integral_zero]
    · rw [← MeasureTheory.integral_indicator hmeas, MeasureTheory.integral_prod_symm _ hind,
        intervalIntegral.integral_of_le (htj_le j.val), ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Ioc (tj j.val) (tj (j.val + 1))
      · simp only [Set.indicator_of_mem ht, intervalIntegral.integral_of_le ha'b'.le,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; funext s; by_cases hs : s ∈ Set.Ioc a' b' <;> simp [hs, ht]
      · simp only [Set.indicator_of_not_mem ht]
        have h0 : (fun s => (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator f (s, t)) = fun _ => 0 := by
          funext s; simp [ht]
        rw [h0, MeasureTheory.integral_zero]
  -- Bound `∑ j, ∫_{box j} dens_f ≤ ε`:
  have hsum_dens_le : ∑ j : Fin K,
      ∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), dens_f q
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) ≤ ε := by
    have hsplit_box : ∀ j : Fin K,
        ∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), dens_f q
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
        (∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t)) +
        (∫ t in (tj j.val)..(tj (j.val + 1)), ∫ s in a'..b', ham_f (s, t)) := by
      intro j
      have hcon : ∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), dens_f q
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
          ∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)), (symp_f q + ham_f q)
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq => ?_
        have htj_mem : q.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨(by simp [tj] : (0 : ℝ) ≤ tj 0).trans ((show tj 0 ≤ tj j.val by simp [tj]; positivity).trans hq.2.1.le),
           hq.2.2.trans (by
             have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
             rw [← htK]; simp only [tj]; exact mul_le_mul_of_nonneg_right hle (by positivity))⟩
        exact hdens_split q ⟨⟨hq.1.1.le, hq.1.2⟩, htj_mem⟩
      rw [hcon, MeasureTheory.integral_add (hsymp_int_j j) (hham_int_j j),
        (hbox_iter symp_f j (hsymp_int_j j)).1, (hbox_iter ham_f j (hham_int_j j)).2]
    rw [Finset.sum_congr rfl fun j _ => hsplit_box j, Finset.sum_add_distrib]
    have hsymp_part : ∑ j : Fin K, ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t) ≤ ε / 2 := by
      have hglue : ∫ s in a'..b', ∫ t in (0 : ℝ)..(2 * Real.pi), symp_f (s, t) =
          ∑ j : Fin K, ∫ s in a'..b', ∫ t in (tj j.val)..(tj (j.val + 1)), symp_f (s, t) := by
        rw [← intervalIntegral.integral_finset_sum fun j _ => hsymp_outer_j j]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ha'b'.le] at hs
        rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in (tj k)..(tj (k + 1)), symp_f (s, t)) K]
        rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk => hsymp_int_s s hs ⟨k, hk⟩, ht0, htK]
      linarith only [hglue, hsymp_le]
    have hham_part : ∑ j : Fin K, ∫ t in (tj j.val)..(tj (j.val + 1)), ∫ s in a'..b', ham_f (s, t) ≤ ε / 2 := by
      have hj_le : ∀ j : Fin K,
          ∫ t in (tj j.val)..(tj (j.val + 1)), ∫ s in a'..b', ham_f (s, t) ≤
            (tj (j.val + 1) - tj j.val) * ((1 / (2 * Real.pi)) * (ε / 2)) := by
        intro j
        have houter_int : IntervalIntegrable (fun t => ∫ s in a'..b', ham_f (s, t)) volume (tj j.val) (tj (j.val + 1)) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (htj_le j.val),
            ← MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
          have hmeas : MeasurableSet (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))) :=
            measurableSet_Ioc.prod measurableSet_Ioc
          have hind := (MeasureTheory.integrable_indicator_iff hmeas).2 (hham_int_j j)
          refine hind.integral_prod_right.congr (Filter.Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ Set.Ioc (tj j.val) (tj (j.val + 1))
          · simp only [Set.indicator_of_mem ht, intervalIntegral.integral_of_le ha'b'.le,
              ← MeasureTheory.integral_indicator measurableSet_Ioc]
            congr 1; funext s; by_cases hs : s ∈ Set.Ioc a' b' <;> simp [hs, ht]
          · simp only [Set.indicator_of_not_mem ht]
            have h0 : (fun s => (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))).indicator ham_f (s, t)) = fun _ => 0 := by
              funext s; simp [ht]
            rw [h0, MeasureTheory.integral_zero]
        have hmono := intervalIntegral.integral_mono_on (htj_le j.val) houter_int intervalIntegrable_const
          fun t ht => hham_line t ⟨(by simp [tj] : (0 : ℝ) ≤ tj 0).trans ((show tj 0 ≤ tj j.val by simp [tj]; positivity).trans ht.1),
            ht.2.trans (by
              have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
              rw [← htK]; simp only [tj]; exact mul_le_mul_of_nonneg_right hle (by positivity))⟩
        refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsum_tj : ∑ j : Fin K, (tj (j.val + 1) - tj j.val) = 2 * Real.pi := by
        rw [Fin.sum_univ_eq_sum_range (fun k => tj (k + 1) - tj k) K,
          Finset.sum_range_sub tj K, htK, ht0, sub_zero]
      calc ∑ j : Fin K, ∫ t in (tj j.val)..(tj (j.val + 1)), ∫ s in a'..b', ham_f (s, t)
          ≤ ∑ j : Fin K, (tj (j.val + 1) - tj j.val) * ((1 / (2 * Real.pi)) * (ε / 2)) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = (∑ j : Fin K, (tj (j.val + 1) - tj j.val)) * ((1 / (2 * Real.pi)) * (ε / 2)) := by
            rw [← Finset.sum_mul]
        _ = (2 * Real.pi) * ((1 / (2 * Real.pi)) * (ε / 2)) := by rw [hsum_tj]
        _ = ε / 2 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [hsymp_part, hham_part]
  -- Finally relate `∫⁻_{(0,2π) × (a', b')} floerEnergyDensity` to `∑ j, ENNReal.ofReal (∫_{box j} dens_f)`!
  -- Swap `(t, s) ↔ (s, t)` via `Measure.measurePreserving_swap`, cover `Ioo a' b' ×ˢ Ico 0 (2π)` by `⋃ j, Ioc a' b' ×ˢ Ioc (tj j) (tj (j+1))` up to null set `{t = 0}`!
  have hcov_ae : Set.Ioo a' b' ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi) ⊆
      (⋃ j : Fin K, Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨s, t⟩ ⟨hs, ht1, ht2⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht_pos
    · exact Or.inr ⟨trivial, Set.mem_singleton 0⟩
    · left
      -- Pick `j : Fin K` with `tj j < t ≤ tj (j + 1)`!
      let m : ℕ := Nat.ceil (t * (K : ℝ) / (2 * Real.pi)) - 1
      have htK_pos : 0 < t * (K : ℝ) / (2 * Real.pi) := by positivity
      have hm_lt : m < K := by
        have h1 : t * (K : ℝ) / (2 * Real.pi) < (K : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith only [ht2, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.2 hK_pos]
        have h2 : Nat.ceil (t * (K : ℝ) / (2 * Real.pi)) ≤ K := Nat.ceil_le.2 h1.le
        have h3 : 1 ≤ Nat.ceil (t * (K : ℝ) / (2 * Real.pi)) := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 htK_pos).ne'
        omega
      have hm1 : Nat.ceil (t * (K : ℝ) / (2 * Real.pi)) = m + 1 := by
        have h3 : 1 ≤ Nat.ceil (t * (K : ℝ) / (2 * Real.pi)) := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 htK_pos).ne'
        omega
      refine Set.mem_iUnion.2 ⟨⟨m, hm_lt⟩, ⟨hs.1, hs.2.le⟩, ?_, ?_⟩
      · have hlt : (m : ℝ) < t * (K : ℝ) / (2 * Real.pi) := by
          by_contra hge; push_neg at hge
          have := Nat.ceil_le.2 hge; omega
        rw [lt_div_iff₀ (by positivity)] at hlt
        simp only [tj]; rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.2 hK_pos)]
        nlinarith only [hlt]
      · have hle : t * (K : ℝ) / (2 * Real.pi) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [← hm1]; exact Nat.le_ceil _
        rw [div_le_iff₀ (by positivity)] at hle
        simp only [tj, Nat.cast_add, Nat.cast_one]
        rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.2 hK_pos)]
        have hle' : t * (K : ℝ) ≤ ((m : ℝ) + 1) * (2 * Real.pi) := by push_cast at hle; exact hle
        linarith only [hle']
  have hnull : ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hswap_eq : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a' b',
        ENNReal.ofReal (AN.floerEnergyDensity σ ℓ uR q.1 q.2)) =
      ∫⁻ q in Set.Ioo a' b' ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hmp := MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have himg : Prod.swap '' (Set.Ioo a' b' ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)) =
        Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a' b' := by
      ext ⟨t, s⟩; simp [and_comm]
    rw [MeasureTheory.Measure.volume_eq_prod, ← himg]
    rw [← hmp.setLIntegral_comp_emb (Homeomorph.prodComm ℝ ℝ).measurableEmbedding
      (fun p => ENNReal.ofReal (AN.floerEnergyDensity σ ℓ uR p.1 p.2)) _]
    refine MeasureTheory.setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ico) (Filter.Eventually.of_forall fun q hq => ?_)
    have h1 := hdens_eq q.2 q.1 (by linarith only [hq.1.1, ha'_eq, hT_pos]) (by linarith only [hq.1.2, hb'_eq, hT_pos])
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, dens_f, h1]
  rw [hswap_eq]
  calc (∫⁻ q in Set.Ioo a' b' ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))
      ≤ (∫⁻ q in (⋃ j : Fin K, Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1))) ∪ (Set.univ ×ˢ ({0} : Set ℝ)),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
        MeasureTheory.lintegral_mono_set hcov_ae
    _ ≤ (∫⁻ q in ⋃ j : Fin K, Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) +
        (∫⁻ q in Set.univ ×ˢ ({0} : Set ℝ),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
        MeasureTheory.lintegral_union_le _ _ _
    _ = (∫⁻ q in ⋃ j : Fin K, Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
        rw [MeasureTheory.setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∑ j : Fin K, ∫⁻ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
          ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        calc (∫⁻ q in ⋃ j : Fin K, Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
                ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))
            ≤ ∑' j : Fin K, ∫⁻ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
                ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
              MeasureTheory.lintegral_iUnion_le _ _
          _ = ∑ j : Fin K, ∫⁻ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
                ENNReal.ofReal (dens_f q) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
              tsum_fintype _
    _ = ∑ j : Fin K, ENNReal.ofReal (∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
          dens_f q ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnn_ae : 0 ≤ᵐ[((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)))] dens_f := by
          change ∀ᵐ q ∂_, 0 ≤ dens_f q
          rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
          refine Filter.Eventually.of_forall fun q hq => hdens_nn q ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          exact ⟨(by simp [tj] : (0 : ℝ) ≤ tj 0).trans ((show tj 0 ≤ tj j.val by simp [tj]; positivity).trans hq.2.1.le),
            hq.2.2.trans (by
              have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
              rw [← htK]; simp only [tj]; exact mul_le_mul_of_nonneg_right hle (by positivity))⟩
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hdens_int_j j) hnn_ae).symm
    _ = ENNReal.ofReal (∑ j : Fin K, ∫ q in Set.Ioc a' b' ×ˢ Set.Ioc (tj j.val) (tj (j.val + 1)),
          dens_f q ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => MeasureTheory.setIntegral_nonneg
          (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq => hdens_nn q ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩]
        exact ⟨(by simp [tj] : (0 : ℝ) ≤ tj 0).trans ((show tj 0 ≤ tj j.val by simp [tj]; positivity).trans hq.2.1.le),
          hq.2.2.trans (by
            have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
            rw [← htK]; simp only [tj]; exact mul_le_mul_of_nonneg_right hle (by positivity))⟩
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsum_dens_le

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BreakingStokes
end