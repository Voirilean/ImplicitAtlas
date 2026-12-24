import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Equicontinuity

/-!
# The limiting holomorphic vector field

Normalised difference quotients of automorphisms tending to the identity have a
nonzero holomorphic limit, a vector field vanishing at the marked points.
-/

noncomputable section
open Set Metric Complex Filter ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open scoped Manifold ContDiff Topology

-- the linters are very slow on the long proof below
set_option linter.all false

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A holomorphic vector field written in the discs of an atlas. -/
structure AtlasField (A : DiscAtlas N) (S : Finset N) where
  V : A.J → ℂ → ℂ
  C : ℝ
  diff : ∀ j, DifferentiableOn ℂ (V j) (ball (0:ℂ) (7/4))
  bound : ∀ j, ∀ w ∈ ball (0:ℂ) (7/4), ‖V j w‖ ≤ C
  ne : ∃ j, ∃ w ∈ closedBall (0:ℂ) 1, V j w ≠ 0
  fixed : ∀ j, ∀ w ∈ ball (0:ℂ) (7/4), A.ψ j w ∈ S → V j w = 0
  compat : ∀ i j (z w : ℂ), z ∈ ball (0:ℂ) (7/4) → w ∈ ball (0:ℂ) (7/4) → A.ψ i z = A.ψ j w →
    V j w = deriv (fun u => A.κ j (A.ψ i u)) z * V i z

/-- Cauchy estimate: a bounded holomorphic function on the disc of radius two is
Lipschitz on a smaller disc. -/
lemma lipschitz_of_bound (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0:ℂ) 2)) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ z ∈ closedBall (0:ℂ) (15/8), ‖f z‖ ≤ C) :
    ∀ x ∈ closedBall (0:ℂ) (7/4), ∀ y ∈ closedBall (0:ℂ) (7/4), ‖f y - f x‖ ≤ 8 * C * ‖y - x‖ := by
  intro x hx y hy
  have hd : ∀ z ∈ closedBall (0:ℂ) (7/4), ‖deriv f z‖ ≤ 8 * C := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsub : closedBall z (1/8) ⊆ ball (0:ℂ) 2 := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm] at hu
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' u z
      linarith
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1/8) (f := f)
      (C := C) (by norm_num) ⟨hf.mono (ball_subset_closedBall.trans hsub), by
        rw [closure_ball z (by norm_num : (1/8 : ℝ) ≠ 0)]
        exact hf.continuousOn.mono hsub⟩ (fun u hu => hb u (by
          rw [mem_sphere, dist_eq_norm] at hu
          rw [mem_closedBall_zero_iff]
          have := norm_le_norm_add_norm_sub' u z
          linarith))
    calc ‖deriv f z‖ ≤ C / (1/8) := h
      _ = 8 * C := by ring
  exact (convex_closedBall (0:ℂ) (7/4)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z (closedBall_subset_ball (by norm_num) hz)).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz))) hd hx hy

variable [ConnectedSpace N]

theorem exists_atlasField (A : DiscAtlas N) (S : Finset N)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 N) ≠ 0)
    (hinf : Set.Infinite {e : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N | ∀ s ∈ S, e s = s}) :
    Nonempty (AtlasField A S) := by
  classical
  obtain ⟨δ, hδ, C, hC, htr⟩ := A.transition
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  obtain ⟨τ0, hτ0def⟩ : ∃ τ0 : ℝ, τ0 = min δ 1 := ⟨_, rfl⟩
  have hτ0 : 0 < τ0 := hτ0def ▸ lt_min hδ one_pos
  have hτn : ∀ n : ℕ, 0 < τ0 * (1 / ((n:ℝ) + 1)) := fun n => mul_pos hτ0 (by positivity)
  choose g hgS hgne hnear using fun n => exists_near_id A S hS hinf _ (hτn n)
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → A.J → ℂ → ℂ, d = fun n j w => A.κ j (g n (A.ψ j w)) - w :=
    ⟨_, rfl⟩
  have hdd : ∀ n j, DifferentiableOn ℂ (d n j) (ball (0:ℂ) 2) := by
    intro n j z hz
    have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
    have h1 := (hnear n j z (mem_closedBall_zero_iff.mpr hz2.le)).1
    have h2 := A.holo (g n) (g n).contMDiff j j z (mem_ball_zero_iff.mpr (by linarith)) h1
    rw [hddef]
    exact (h2.sub differentiableAt_id).differentiableWithinAt
  have hsmall : ∀ n j w, ‖w‖ ≤ 2 → ‖d n j w‖ ≤ τ0 * (1 / ((n:ℝ) + 1)) := by
    intro n j w hw
    rw [hddef]
    exact (hnear n j w (mem_closedBall_zero_iff.mpr hw)).2
  have himg : ∀ n j w, ‖w‖ ≤ 2 → g n (A.ψ j w) = A.ψ j (w + d n j w) := by
    intro n j w hw
    have h1 := (hnear n j w (mem_closedBall_zero_iff.mpr hw)).1
    have e : w + d n j w = A.κ j (g n (A.ψ j w)) := by rw [hddef]; ring
    rw [e]
    exact (A.eq_ψ_κ h1).2.symm
  -- the size of the displacement on the unit discs
  have hcov : ∀ x : N, ∃ j, ∃ w ∈ closedBall (0:ℂ) 1, A.ψ j w = x := fun x => by
    obtain ⟨j, w, hw, e⟩ := A.cover x
    exact ⟨j, w, ball_subset_closedBall hw, e⟩
  have hmax : ∀ n, ∃ j0 : A.J, ∃ w0 ∈ closedBall (0:ℂ) 1,
      0 < ‖d n j0 w0‖ ∧ ∀ j, ∀ w ∈ closedBall (0:ℂ) 1, ‖d n j w‖ ≤ ‖d n j0 w0‖ := by
    intro n
    obtain ⟨x, hx⟩ := hgne n
    obtain ⟨j1, w1, hw1, e1⟩ := hcov x
    have hpos : 0 < ‖d n j1 w1‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hx
      have hw12 : ‖w1‖ ≤ 2 := by
        rw [mem_closedBall_zero_iff] at hw1
        linarith
      rw [← e1, himg n j1 w1 hw12, h0, add_zero]
    have hcont : ∀ j, ContinuousOn (fun w => ‖d n j w‖) (closedBall (0:ℂ) 1) := fun j =>
      ((hdd n j).continuousOn.mono (closedBall_subset_ball (by norm_num))).norm
    have hj : ∀ j, ∃ w ∈ closedBall (0:ℂ) 1, IsMaxOn (fun w => ‖d n j w‖) (closedBall (0:ℂ) 1) w :=
      fun j => (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
        ⟨0, mem_closedBall_self zero_le_one⟩ (hcont j)
    choose wm hwm hm using hj
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => ‖d n j (wm j)‖)
      ⟨j1, Finset.mem_univ _⟩
    have hle : ∀ j, ∀ w ∈ closedBall (0:ℂ) 1, ‖d n j w‖ ≤ ‖d n j0 (wm j0)‖ := fun j w hw =>
      (hm j hw).trans (hj0 j (Finset.mem_univ _))
    exact ⟨j0, wm j0, hwm j0, lt_of_lt_of_le hpos (hle j1 w1 hw1), hle⟩
  choose j0 w0 hw0 hMpos hMle using hmax
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℝ, M = fun n => ‖d n (j0 n) (w0 n)‖ := ⟨_, rfl⟩
  have hM0 : ∀ n, 0 < M n := fun n => by rw [hMdef]; exact hMpos n
  have hMb : ∀ n j, ∀ w ∈ closedBall (0:ℂ) 1, ‖d n j w‖ ≤ M n := fun n j w hw => by
    rw [hMdef]; exact hMle n j w hw
  have hMτ : ∀ n, M n ≤ τ0 * (1 / ((n:ℝ) + 1)) := by
    intro n
    rw [hMdef]
    refine hsmall n _ _ ?_
    have := mem_closedBall_zero_iff.mp (hw0 n)
    linarith
  have hMτ0 : ∀ n, M n ≤ τ0 := fun n => (hMτ n).trans (mul_le_of_le_one_right hτ0.le
    (by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]))
  have hMC : ∀ n j z, ‖z‖ ≤ 2 → ‖d n j z‖ ≤ C * M n := by
    intro n j z hz
    obtain ⟨i, w', hw', e⟩ := hcov (A.ψ j z)
    have hw'1 : ‖w'‖ ≤ 1 := mem_closedBall_zero_iff.mp hw'
    have hgi : ‖d n i w'‖ ≤ M n := hMb n i w' hw'
    have hstep : ‖(w' + d n i w') - w'‖ ≤ δ := by
      rw [add_sub_cancel_left]
      exact hgi.trans ((hMτ0 n).trans (hτ0def ▸ min_le_left _ _))
    have h := (htr i j w' (w' + d n i w') (by linarith) hstep
      ⟨z, mem_closedBall_zero_iff.mpr (by linarith), e.symm⟩).2
    rw [← himg n i w' (by linarith), e, A.κψ j z (mem_ball_zero_iff.mpr (by linarith)),
      add_sub_cancel_left] at h
    have e2 : d n j z = A.κ j (g n (A.ψ j z)) - z := by rw [hddef]
    rw [e2]
    exact h.trans (mul_le_mul_of_nonneg_left hgi hC0.le)
  -- normalised difference quotients
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ → A.J → ℂ → ℂ, h = fun n j w => d n j w / (M n : ℂ) := ⟨_, rfl⟩
  have hnorm : ∀ n j w, ‖h n j w‖ = ‖d n j w‖ / M n := fun n j w => by
    rw [hhdef]
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (hM0 n).le]
  have hhd : ∀ n j, DifferentiableOn ℂ (h n j) (ball (0:ℂ) 2) := fun n j => by
    rw [hhdef]
    exact (hdd n j).div_const _
  have hhb : ∀ n j w, ‖w‖ ≤ 2 → ‖h n j w‖ ≤ C := fun n j w hw => by
    rw [hnorm, div_le_iff₀ (hM0 n)]
    exact hMC n j w hw
  have hhL : ∀ n j, ∀ x ∈ closedBall (0:ℂ) (7/4), ∀ y ∈ closedBall (0:ℂ) (7/4),
      ‖h n j y - h n j x‖ ≤ 8 * C * ‖y - x‖ := fun n j =>
    lipschitz_of_bound _ (hhd n j) C hC0.le (fun z hz => hhb n j z (by
      have := mem_closedBall_zero_iff.mp hz
      linarith))
  -- the limit along an ultrafilter
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hlim : ∀ (K : Set ℂ), IsCompact K → ∀ f : ℕ → ℂ, (∀ n, f n ∈ K) →
      ∃ x ∈ K, Tendsto f (U : Filter ℕ) (𝓝 x) := by
    intro K hK f hf
    obtain ⟨x, hx, hle⟩ := hK.ultrafilter_le_nhds (U.map f)
      (le_principal_iff.mpr (by
        change f ⁻¹' K ∈ U
        rw [show f ⁻¹' K = univ from eq_univ_of_forall hf]
        exact univ_mem))
    exact ⟨x, hx, hle⟩
  obtain ⟨V, hVdef⟩ : ∃ V : A.J → ℂ → ℂ, V = fun j w => limUnder (U : Filter ℕ) (fun n => h n j w) :=
    ⟨_, rfl⟩
  have hVt : ∀ j w, ‖w‖ ≤ 2 → Tendsto (fun n => h n j w) (U : Filter ℕ) (𝓝 (V j w)) := by
    intro j w hw
    obtain ⟨x, -, hx⟩ := hlim _ (isCompact_closedBall (0:ℂ) C) (fun n => h n j w)
      (fun n => mem_closedBall_zero_iff.mpr (hhb n j w hw))
    have e : V j w = x := by
      rw [hVdef]
      exact hx.limUnder_eq
    rw [e]
    exact hx
  have h74 : ∀ w ∈ closedBall (0:ℂ) (7/4), ‖w‖ ≤ 2 := fun w hw => by
    have := mem_closedBall_zero_iff.mp hw
    linarith
  have hVb : ∀ j w, ‖w‖ ≤ 2 → ‖V j w‖ ≤ C := fun j w hw =>
    le_of_tendsto (hVt j w hw).norm (Eventually.of_forall fun n => hhb n j w hw)
  have hVL : ∀ j, ∀ x ∈ closedBall (0:ℂ) (7/4), ∀ y ∈ closedBall (0:ℂ) (7/4),
      ‖V j y - V j x‖ ≤ 8 * C * ‖y - x‖ := fun j x hx y hy =>
    le_of_tendsto ((hVt j y (h74 y hy)).sub (hVt j x (h74 x hx))).norm
      (Eventually.of_forall fun n => hhL n j x hx y hy)
  have hunif : ∀ j, TendstoUniformlyOn (fun n => h n j) (V j) (U : Filter ℕ)
      (closedBall (0:ℂ) (7/4)) := by
    intro j
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε / (4 * (8 * C + 1)) := ⟨_, rfl⟩
    have hρ : 0 < ρ := hρdef ▸ div_pos hε (by positivity)
    have hCρ : 8 * C * ρ ≤ ε / 4 := by
      have e : (8 * C + 1) * ρ = ε / 4 := by
        rw [hρdef]
        field_simp
        ring
      calc 8 * C * ρ ≤ (8 * C + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
        _ = ε / 4 := e
    obtain ⟨t, ht, htf, hcovt⟩ := finite_cover_balls_of_compact
      (isCompact_closedBall (0:ℂ) (7/4)) hρ
    have hev : ∀ᶠ n in (U : Filter ℕ), ∀ c ∈ t, dist (h n j c) (V j c) < ε / 4 := by
      rw [eventually_all_finite htf]
      intro c hc
      exact Metric.tendsto_nhds.mp (hVt j c (h74 c (ht hc))) _ (by positivity)
    filter_upwards [hev] with n hn x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcovt hx)
    rw [mem_ball, dist_eq_norm] at hxc
    have h1 : ‖V j x - V j c‖ ≤ ε / 4 :=
      (hVL j c (ht hc) x hx).trans ((mul_le_mul_of_nonneg_left hxc.le (by positivity)).trans hCρ)
    have h2 : ‖h n j x - h n j c‖ ≤ ε / 4 :=
      (hhL n j c (ht hc) x hx).trans ((mul_le_mul_of_nonneg_left hxc.le (by positivity)).trans hCρ)
    have h3 := hn c hc
    rw [← dist_eq_norm] at h2 h1
    have h4 := dist_triangle4 (V j x) (V j c) (h n j c) (h n j x)
    rw [dist_comm (V j c) (h n j c), dist_comm (h n j c) (h n j x)] at h4
    linarith
  have h7 : ball (0:ℂ) (7/4) ⊆ closedBall (0:ℂ) (7/4) := ball_subset_closedBall
  refine ⟨⟨V, C, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    refine ((hunif j).mono h7).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hhd n j).mono ?_) isOpen_ball
    exact ball_subset_ball (by norm_num)
  · exact fun j w hw => hVb j w (h74 w (h7 hw))
  · -- nontriviality
    have hj : ∃ j : A.J, ∀ᶠ n in (U : Filter ℕ), j0 n = j := by
      by_contra hcon
      push_neg at hcon
      have hall : ∀ᶠ n in (U : Filter ℕ), ∀ j : A.J, j0 n ≠ j := by
        rw [eventually_all]
        intro j
        exact Ultrafilter.eventually_not.mpr (hcon j)
      obtain ⟨n, hn⟩ := hall.exists
      exact hn (j0 n) rfl
    obtain ⟨j, hj⟩ := hj
    obtain ⟨ws, hws, hwt⟩ := hlim _ (isCompact_closedBall (0:ℂ) 1) w0 hw0
    have h174 : closedBall (0:ℂ) 1 ⊆ closedBall (0:ℂ) (7/4) :=
      closedBall_subset_closedBall (by norm_num)
    refine ⟨j, ws, hws, ?_⟩
    have ht : Tendsto (fun n => h n j (w0 n)) (U : Filter ℕ) (𝓝 (V j ws)) := by
      have h1 : Tendsto (fun n => h n j (w0 n) - h n j ws) (U : Filter ℕ) (𝓝 0) := by
        refine squeeze_zero_norm (fun n => hhL n j ws (h174 hws) (w0 n) (h174 (hw0 n))) ?_
        have h2 := ((hwt.sub_const ws).norm).const_mul (8 * C)
        simpa using h2
      have h3 := h1.add (hVt j ws (h74 ws (h174 hws)))
      simpa using h3
    have h1 : ∀ᶠ n in (U : Filter ℕ), ‖h n j (w0 n)‖ = 1 := by
      filter_upwards [hj] with n hn
      have e : ‖d n j (w0 n)‖ = M n := by rw [← hn, hMdef]
      rw [hnorm, e, div_self (hM0 n).ne']
    have h2 : ‖V j ws‖ = 1 :=
      tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr' (h1.mono fun n hn => hn.symm))
    intro h0
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  · intro j w hw hwS
    have hw2 : ‖w‖ ≤ 2 := h74 w (h7 hw)
    have hz : ∀ n, h n j w = 0 := by
      intro n
      have e : d n j w = 0 := by
        rw [hddef]
        dsimp only
        rw [hgS n _ hwS, A.κψ j w (mem_ball_zero_iff.mpr (by linarith)), sub_self]
      rw [hhdef]
      dsimp only
      rw [e, zero_div]
    exact tendsto_nhds_unique (hVt j w hw2) (by simp only [hz]; exact tendsto_const_nhds)
  · intro i j z w hz hw e
    have hz2 : ‖z‖ ≤ 2 := h74 z (h7 hz)
    have hw2 : ‖w‖ ≤ 2 := h74 w (h7 hw)
    have hz4 : z ∈ ball (0:ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
    have hw4 : w ∈ ball (0:ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨T, hTdef⟩ : ∃ T : ℂ → ℂ, T = fun u => A.κ j (A.ψ i u) := ⟨_, rfl⟩
    have hTz : T z = w := by
      rw [hTdef]
      dsimp only
      rw [e, A.κψ j w hw4]
    have hTd : DifferentiableAt ℂ T z := by
      rw [hTdef]
      exact A.holo id contMDiff_id i j z hz4 ⟨w, hw4, e.symm⟩
    rw [← hTdef]
    have hMt : Tendsto (fun n => (M n : ℂ)) (U : Filter ℕ) (𝓝 0) := by
      have h1 : Tendsto M atTop (𝓝 0) := by
        refine squeeze_zero (fun n => (hM0 n).le) hMτ ?_
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul τ0
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp (h1.mono_left hU)
      simpa using h2
    have hu : Tendsto (fun n => (M n : ℂ) * h n i z) (U : Filter ℕ) (𝓝 0) := by
      simpa using hMt.mul (hVt i z hz2)
    have hM0c : ∀ n, (M n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hM0 n).ne'
    have hmh : ∀ n k x, (M n : ℂ) * h n k x = d n k x := fun n k x => by
      rw [hhdef]
      exact mul_div_cancel₀ _ (hM0c n)
    have hdj : ∀ n, d n j w = T (z + d n i z) - T z := by
      intro n
      have h1 : g n (A.ψ j w) = A.ψ i (z + d n i z) := by rw [← e, himg n i z hz2]
      have h2 : d n j w = A.κ j (g n (A.ψ j w)) - w := by rw [hddef]
      rw [h2, h1, hTz, hTdef]
    have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hTd.hasDerivAt
    have h1 := (hlo.comp_tendsto hu)
    have h2 : (fun n => (M n : ℂ) * h n i z) =O[(U : Filter ℕ)] (fun n => (M n : ℂ)) := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hhb n i z hz2) (norm_nonneg _)
    have h3 := (h1.trans_isBigO h2).tendsto_div_nhds_zero
    have h4 : Tendsto (fun n => h n j w - h n i z * deriv T z) (U : Filter ℕ) (𝓝 0) := by
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply, smul_eq_mul]
      rw [hmh, ← hdj, ← hmh n j w, sub_div, mul_div_cancel_left₀ _ (hM0c n), ← hmh n i z,
        mul_assoc, mul_div_cancel_left₀ _ (hM0c n)]
    have h5 := (hVt j w hw2).sub ((hVt i z hz2).mul_const (deriv T z))
    have h6 := tendsto_nhds_unique h5 h4
    rw [mul_comm]
    exact sub_eq_zero.mp h6

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
