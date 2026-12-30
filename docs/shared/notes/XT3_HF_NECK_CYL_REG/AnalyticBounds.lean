import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit

/-!
# Uniform `C^k` Derivative Bounds for Real-Analytic Periodic Bundle Maps

On an arbitrary (possibly infinite-dimensional, possibly incomplete) real normed space `V`,
closed balls are not compact, so mere `C^∞` regularity does not provide a single radius `r₀ > 0`
on which all derivatives `iteratedFDeriv ℝ k f` are simultaneously bounded.
Here we exploit the actual platform hypothesis `ContDiff ℝ ⊤` (real analyticity, `ω` in
`WithTop ℕ∞`): passing to `UniformSpace.Completion F` (via the isometric linear embedding
`UniformSpace.Completion.toComplL`) gives `HasFPowerSeriesOnBall.changeOrigin` and
`FormalMultilinearSeries.hasFPowerSeriesOnBall_changeOrigin`, yielding a single radius `r₀ > 0`
on which every `k`-th Fréchet derivative of `A(t, 0, v)` and `Q(t, 0, v)` is uniformly bounded
on `ℝ × B_V(0, r₀)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full

private lemma iteratedFDeriv_comp_toComplL {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ⊤ f) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k ((UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)) ∘ f) x =
      (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k f x) := by
  exact ContinuousLinearMap.iteratedFDeriv_comp_left
    (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F))
    ((hf.of_le (by exact_mod_cast le_top)).contDiffAt (x := x))
    (i := k) (by exact_mod_cast le_rfl)

private lemma norm_iteratedFDeriv_le_comp_toComplL {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ⊤ f) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      ‖iteratedFDeriv ℝ k ((UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)) ∘ f) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hiso : ‖(iteratedFDeriv ℝ k f x) v‖ =
      ‖(UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)) ((iteratedFDeriv ℝ k f x) v)‖ := by
    exact (UniformSpace.Completion.norm_coe _).symm
  rw [hiso]
  have happ : (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)) ((iteratedFDeriv ℝ k f x) v) =
      (iteratedFDeriv ℝ k ((UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := F)) ∘ f) x) v := by
    rw [iteratedFDeriv_comp_toComplL hf k x]
    rfl
  rw [happ]
  exact ContinuousMultilinearMap.le_opNorm _ v

/-- On a single positive-radius ball around `x₀`, every `k`-th Fréchet derivative of a real-analytic
map `f : E → F` (`ContDiff ℝ ⊤ f`) is uniformly bounded, without finite-dimensionality or
completeness of `E` or `F`. -/
theorem analytic_uniform_iteratedFDeriv_bound_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ⊤ f) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  let ι : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  let g : E → UniformSpace.Completion F := ι ∘ f
  have hg_cd : ContDiff ℝ ⊤ g := ι.contDiff.comp hf
  have hg_an : AnalyticOn ℝ g Set.univ := fun x _ => (hg_cd.contDiffAt (x := x)).analyticAt.analyticWithinAt
  have hg_at : AnalyticAt ℝ g x₀ := (hg_cd.contDiffAt (x := x₀)).analyticAt
  obtain ⟨p, R, hp⟩ := hg_at
  obtain ⟨r_nn, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr_pos_real : (0 : ℝ) < (r_nn : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hr_pos)
  refine ⟨(r_nn : ℝ), hr_pos_real, fun k => ?_⟩
  have hp_rad : (r_nn : ENNReal) < p.radius := hr_lt.trans_le hp.r_le
  have hchg := p.hasFPowerSeriesOnBall_changeOrigin k (lt_of_lt_of_le hp.r_pos hp.r_le)
  set q := p.changeOriginSeries k
  have hq_rad : (r_nn : ENNReal) < q.radius := hp_rad.trans_le hchg.r_le
  have hq_summable : Summable (fun n : ℕ => ‖q n‖ * (r_nn : ℝ) ^ n) :=
    q.summable_norm_mul_pow hq_rad
  set M : ℝ := (k.factorial : ℝ) * ∑' n : ℕ, ‖q n‖ * (r_nn : ℝ) ^ n
  have hM_nn : 0 ≤ M := by
    refine mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun n => ?_)
    exact mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg (q n)) (pow_nonneg hr_pos_real.le n)
  refine ⟨M, hM_nn, fun x hx => ?_⟩
  refine (norm_iteratedFDeriv_le_comp_toComplL hf k x).trans ?_
  set y : E := x - x₀
  have hy_norm : ‖y‖ < (r_nn : ℝ) := by
    simpa [y, Metric.mem_ball, dist_eq_norm] using hx
  have hy_nn : (‖y‖₊ : ENNReal) < (r_nn : ENNReal) := by
    exact_mod_cast hy_norm
  have hy_R : (‖y‖₊ : ENNReal) < R := hy_nn.trans hr_lt
  have hp_x : HasFPowerSeriesOnBall g (p.changeOrigin y) (x₀ + y) (R - ‖y‖₊) :=
    hp.changeOrigin hy_R
  have hx_eq : x₀ + y = x := add_sub_cancel x₀ x
  rw [hx_eq] at hp_x
  have hderiv_le : ‖iteratedFDeriv ℝ k g x‖ ≤ (k.factorial : ℝ) * ‖p.changeOrigin y k‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (Nat.cast_nonneg _) (ContinuousMultilinearMap.opNorm_nonneg _)) fun v => ?_
    rw [hp_x.iteratedFDeriv_eq_sum hg_an v]
    calc ‖∑ σ : Equiv.Perm (Fin k), (p.changeOrigin y k) (fun i => v (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin k), ‖(p.changeOrigin y k) (fun i => v (σ i))‖ := norm_sum_le _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v (σ i)‖ :=
          Finset.sum_le_sum fun σ _ => ContinuousMultilinearMap.le_opNorm _ _
      _ = ∑ _σ : Equiv.Perm (Fin k), ‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v i‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          congr 1
          exact Equiv.prod_comp σ (fun i => ‖v i‖)
      _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v i‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (k.factorial : ℝ) * ‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v i‖ := by
          rw [Fintype.card_perm, Fintype.card_fin]; ring
  have hchg_le : ‖p.changeOrigin y k‖ ≤ ∑' n : ℕ, ‖q n‖ * (r_nn : ℝ) ^ n := by
    have hmem : y ∈ EMetric.ball (0 : E) p.radius := by
      simpa [EMetric.mem_ball, edist_zero_right, enorm_eq_nnnorm] using hy_nn.trans hp_rad
    have hsum : HasSum (fun n : ℕ => q n (fun _ => y)) (p.changeOrigin y k) := by
      simpa using hchg.hasSum hmem
    have hnorm_le : ∀ n : ℕ, ‖q n (fun _ => y)‖ ≤ ‖q n‖ * (r_nn : ℝ) ^ n := fun n => by
      calc ‖q n (fun _ => y)‖
          ≤ ‖q n‖ * ∏ _i : Fin n, ‖y‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖q n‖ * ‖y‖ ^ n := by simp
        _ ≤ ‖q n‖ * (r_nn : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm.le n)
              (ContinuousMultilinearMap.opNorm_nonneg (q n))
    have hsumm_y : Summable (fun n : ℕ => ‖q n (fun _ => y)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hq_summable
    calc ‖p.changeOrigin y k‖
        = ‖∑' n : ℕ, q n (fun _ => y)‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖q n (fun _ => y)‖ := norm_tsum_le_tsum_norm hsumm_y
      _ ≤ ∑' n : ℕ, ‖q n‖ * (r_nn : ℝ) ^ n := tsum_le_tsum hnorm_le hsumm_y hq_summable
  exact hderiv_le.trans (mul_le_mul_of_nonneg_left hchg_le (Nat.cast_nonneg _))

/-- Uniform `C^k` bounds on `ℝ × B_V(0, r₀)` for a `1`-periodic real-analytic map `f : ℝ × V → F`. -/
theorem periodic_analytic_uniform_bounds {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × V → F} (hf : ContDiff ℝ ⊤ f) (hper : ∀ t v, f (t + 1, v) = f (t, v)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (t : ℝ) (v : V), ‖v‖ < r₀ → ‖iteratedFDeriv ℝ k f (t, v)‖ ≤ M := by
  have hloc : ∀ t₀ : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Metric.ball (t₀, (0 : V)) r, ‖iteratedFDeriv ℝ k f p‖ ≤ M :=
    fun t₀ => analytic_uniform_iteratedFDeriv_bound_ball hf (t₀, (0 : V))
  choose r hr_pos hM using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t₀ : ℝ, Metric.ball t₀ (r t₀) := fun t _ =>
    Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr_pos t)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t₀ => Metric.ball t₀ (r t₀))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    have h0 : (0 : ℝ) ∈ ⋃ i ∈ s, Metric.ball i (r i) := hs ⟨le_rfl, zero_le_one⟩
    rcases Set.mem_iUnion₂.mp h0 with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  set r₀ : ℝ := s.inf' hs_ne r
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).mpr fun i _ => hr_pos i
  -- Periodicity of `iteratedFDeriv ℝ k f` in the first coordinate
  have hper_int : ∀ (m : ℤ) (t : ℝ) (v : V), f (t + m, v) = f (t, v) := by
    intro m
    induction m using Int.induction_on with
    | hz => intro t v; simp
    | hp n ih =>
      intro t v
      rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hper, ih]
    | hn n ih =>
      intro t v
      rw [← hper (t + (((-(n : ℤ) - 1 : ℤ) : ℝ))),
        show t + (((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]
  have hiter_shift : ∀ (k : ℕ) (m : ℤ) (t : ℝ) (v : V),
      iteratedFDeriv ℝ k f (t + m, v) = iteratedFDeriv ℝ k f (t, v) := by
    intro k m t v
    have hfun2 : (fun p : ℝ × V => f (((m : ℝ), (0 : V)) + p)) = f := by
      ext ⟨t', v'⟩
      simp only [Prod.mk_add_mk, zero_add, add_comm (m : ℝ) t']
      exact hper_int m t' v'
    have h := congrFun (iteratedFDeriv_comp_add_left' (𝕜 := ℝ) (f := f) k ((m : ℝ), (0 : V))) (t, v)
    rw [hfun2] at h
    simpa [Prod.mk_add_mk, add_comm (m : ℝ) t] using h.symm
  refine ⟨r₀, hr₀_pos, fun k => ?_⟩
  choose Mk hMk_nn hMk using fun t₀ => hM t₀ k
  set M : ℝ := s.sup' hs_ne Mk
  have hM_nn : 0 ≤ M := (hMk_nn hs_ne.choose).trans (Finset.le_sup' Mk hs_ne.choose_spec)
  refine ⟨M, hM_nn, fun t v hv => ?_⟩
  have ht_eq : t = Int.fract t + (⌊t⌋ : ℤ) := by simp only [Int.fract, sub_add_cancel]
  have hfrac_mem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨tᵢ, htᵢ_mem, hdist⟩ := Set.mem_iUnion₂.mp (hs hfrac_mem)
  have hr_le : r₀ ≤ r tᵢ := Finset.inf'_le r htᵢ_mem
  have hball : (Int.fract t, v) ∈ Metric.ball (tᵢ, (0 : V)) (r tᵢ) := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hdist, by simpa [dist_zero_right] using hv.trans_le hr_le⟩
  have hnorm_eq : iteratedFDeriv ℝ k f (t, v) = iteratedFDeriv ℝ k f (Int.fract t, v) := by
    conv_lhs => rw [ht_eq]
    exact hiter_shift k ⌊t⌋ (Int.fract t) v
  rw [hnorm_eq]
  exact (hMk tᵢ _ hball).trans (Finset.le_sup' Mk htᵢ_mem)

/-- Bundled uniform bounds on `A₀(t, v) = A t 0 v` and `Q₀(t, v) = Q t 0 v` derived from
`AN.ConnectingCylinderData A Q`. -/
structure ConnectingCylinderUniformBounds {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℝ → ℝ → V → (V →L[ℝ] V)) (Q : ℝ → ℝ → V → V) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  MA : ℕ → ℝ
  MQ : ℕ → ℝ
  MA_nonneg : ∀ k, 0 ≤ MA k
  MQ_nonneg : ∀ k, 0 ≤ MQ k
  A_iter_le : ∀ k t v, ‖v‖ < r₀ →
    ‖iteratedFDeriv ℝ k (fun p : ℝ × V => A p.1 0 p.2) (t, v)‖ ≤ MA k
  Q_iter_le : ∀ k t v, ‖v‖ < r₀ →
    ‖iteratedFDeriv ℝ k (fun p : ℝ × V => Q p.1 0 p.2) (t, v)‖ ≤ MQ k
  A_norm_le : ∀ t v, ‖v‖ < r₀ → ‖A t 0 v‖ ≤ MA 1 * ‖v‖
  Q_fderiv_le : ∀ t v, ‖v‖ < r₀ → ‖fderiv ℝ (fun w => Q t 0 w) v‖ ≤ MQ 2 * ‖v‖
  Q_norm_le : ∀ t v, ‖v‖ < r₀ → ‖Q t 0 v‖ ≤ MQ 2 * ‖v‖ ^ 2

theorem connectingCylinder_uniformBounds {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → ℝ → V → (V →L[ℝ] V)} {Q : ℝ → ℝ → V → V}
    (hAQ : AN.ConnectingCylinderData A Q) :
    Nonempty (ConnectingCylinderUniformBounds A Q) := by
  let emb : ℝ × V → (ℝ × ℝ) × V := fun p => ((p.1, 0), p.2)
  have hemb : ContDiff ℝ ⊤ emb :=
    (contDiff_fst.prod contDiff_const).prod contDiff_snd
  let A₀ : ℝ × V → (V →L[ℝ] V) := fun p => A p.1 0 p.2
  let Q₀ : ℝ × V → V := fun p => Q p.1 0 p.2
  have hA₀_cd : ContDiff ℝ ⊤ A₀ := hAQ.1.comp hemb
  have hQ₀_cd : ContDiff ℝ ⊤ Q₀ := hAQ.2.1.comp hemb
  have hA₀_per : ∀ t v, A₀ (t + 1, v) = A₀ (t, v) := fun t v => by
    simp only [A₀, hAQ.2.2.1 t 0]
  have hQ₀_per : ∀ t v, Q₀ (t + 1, v) = Q₀ (t, v) := fun t v => by
    simp only [Q₀, hAQ.2.2.2.1 t 0]
  obtain ⟨rA, hrA_pos, hMA_ex⟩ := periodic_analytic_uniform_bounds hA₀_cd hA₀_per
  obtain ⟨rQ, hrQ_pos, hMQ_ex⟩ := periodic_analytic_uniform_bounds hQ₀_cd hQ₀_per
  choose MA hMA_nn hMA using hMA_ex
  choose MQ hMQ_nn hMQ using hMQ_ex
  set r₀ : ℝ := min rA rQ
  have hr₀_pos : 0 < r₀ := lt_min hrA_pos hrQ_pos
  have hr₀A : r₀ ≤ rA := min_le_left _ _
  have hr₀Q : r₀ ≤ rQ := min_le_right _ _
  -- MVT for `A₀(t, ·)` using `A t 0 0 = 0`
  have hA_norm : ∀ t v, ‖v‖ < r₀ → ‖A t 0 v‖ ≤ MA 1 * ‖v‖ := by
    intro t v hv
    let slice : V → ℝ × V := fun w => (t, w)
    have hslice_fd : ∀ w, HasFDerivAt slice (ContinuousLinearMap.inr ℝ ℝ V) w := fun w =>
      (hasFDerivAt_const t w).prod (hasFDerivAt_id w)
    have hfd_le : ∀ w ∈ Metric.ball (0 : V) r₀, ‖fderiv ℝ (fun u => A t 0 u) w‖ ≤ MA 1 := by
      intro w hw
      have hwA : ‖w‖ < rA := (by simpa [Metric.mem_ball] using hw : ‖w‖ < r₀).trans_le hr₀A
      have hcomp : HasFDerivAt (fun u => A t 0 u)
          ((fderiv ℝ A₀ (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V)) w :=
        (hA₀_cd.differentiable le_top (t, w)).hasFDerivAt.comp w (hslice_fd w)
      rw [hcomp.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (hMA_nn 1) fun x => ?_
      have heval : ((fderiv ℝ A₀ (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V)) x =
          (iteratedFDeriv ℝ 1 A₀ (t, w)) ![((0 : ℝ), x)] := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          iteratedFDeriv_one_apply, Matrix.cons_val_zero]
      rw [heval]
      calc ‖(iteratedFDeriv ℝ 1 A₀ (t, w)) ![((0 : ℝ), x)]‖
          ≤ ‖iteratedFDeriv ℝ 1 A₀ (t, w)‖ * ∏ i : Fin 1, ‖(![((0 : ℝ), x)] : Fin 1 → ℝ × V) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 A₀ (t, w)‖ * ‖x‖ := by simp [Prod.norm_def]
        _ ≤ MA 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hMA 1 t w hwA) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => A t 0 u) (s := Metric.ball (0 : V) r₀)
      (fun w _ => (hA₀_cd.comp (contDiff_const.prod contDiff_id)).differentiable le_top w)
      hfd_le (convex_ball (0 : V) r₀) (Metric.mem_ball_self hr₀_pos) (by simpa [Metric.mem_ball] using hv)
    simpa [hAQ.2.2.2.2.1 t 0] using hmvt
  -- MVT for `fderiv (Q t 0)` using `fderiv (Q t 0) 0 = 0`
  have hQ_fderiv : ∀ t v, ‖v‖ < r₀ → ‖fderiv ℝ (fun w => Q t 0 w) v‖ ≤ MQ 2 * ‖v‖ := by
    intro t v hv
    let q : V → V := fun w => Q t 0 w
    have hq_cd : ContDiff ℝ ⊤ q := hQ₀_cd.comp (contDiff_const.prod contDiff_id)
    let slice : V → ℝ × V := fun w => (t, w)
    have hfd_le : ∀ w ∈ Metric.ball (0 : V) r₀, ‖fderiv ℝ (fderiv ℝ q) w‖ ≤ MQ 2 := by
      intro w hw
      have hwQ : ‖w‖ < rQ := (by simpa [Metric.mem_ball] using hw : ‖w‖ < r₀).trans_le hr₀Q
      have hcomp_eq : fderiv ℝ q = fun u => (fderiv ℝ Q₀ (t, u)).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
        ext u x
        have h1 : HasFDerivAt q ((fderiv ℝ Q₀ (t, u)).comp (ContinuousLinearMap.inr ℝ ℝ V)) u :=
          (hQ₀_cd.differentiable le_top (t, u)).hasFDerivAt.comp u
            ((hasFDerivAt_const t u).prod (hasFDerivAt_id u))
        rw [h1.fderiv]
      have h2 : HasFDerivAt (fderiv ℝ q)
          (((ContinuousLinearMap.compL ℝ V (ℝ × V) V).flip (ContinuousLinearMap.inr ℝ ℝ V)).comp
            ((fderiv ℝ (fderiv ℝ Q₀) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V))) w := by
        rw [hcomp_eq]
        have hf1 : HasFDerivAt (fun u => fderiv ℝ Q₀ (t, u))
            ((fderiv ℝ (fderiv ℝ Q₀) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V)) w := by
          have hcd1 : ContDiff ℝ ⊤ (fderiv ℝ Q₀) := hQ₀_cd.fderiv_right le_top
          exact (hcd1.differentiable le_top (t, w)).hasFDerivAt.comp w
            ((hasFDerivAt_const t w).prod (hasFDerivAt_id w))
        exact ((ContinuousLinearMap.compL ℝ V (ℝ × V) V).flip (ContinuousLinearMap.inr ℝ ℝ V)).hasFDerivAt.comp w hf1
      rw [h2.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (hMQ_nn 2) fun x => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hMQ_nn 2) (norm_nonneg x)) fun y => ?_
      have heval : (((ContinuousLinearMap.compL ℝ V (ℝ × V) V).flip (ContinuousLinearMap.inr ℝ ℝ V)).comp
            ((fderiv ℝ (fderiv ℝ Q₀) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V))) x y =
          (iteratedFDeriv ℝ 2 Q₀ (t, w)) ![((0 : ℝ), x), ((0 : ℝ), y)] := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply,
          iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [heval]
      calc ‖(iteratedFDeriv ℝ 2 Q₀ (t, w)) ![((0 : ℝ), x), ((0 : ℝ), y)]‖
          ≤ ‖iteratedFDeriv ℝ 2 Q₀ (t, w)‖ * ∏ i : Fin 2, ‖(![((0 : ℝ), x), ((0 : ℝ), y)] : Fin 2 → ℝ × V) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 Q₀ (t, w)‖ * (‖x‖ * ‖y‖) := by
            simp [Fin.prod_univ_two, Prod.norm_def]
        _ ≤ MQ 2 * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right (hMQ 2 t w hwQ) (by positivity)
        _ = MQ 2 * ‖x‖ * ‖y‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ q) (s := Metric.ball (0 : V) r₀)
      (fun w _ => (hq_cd.fderiv_right le_top).differentiable le_top w)
      hfd_le (convex_ball (0 : V) r₀) (Metric.mem_ball_self hr₀_pos) (by simpa [Metric.mem_ball] using hv)
    simpa [q, hAQ.2.2.2.2.2.2.1 t 0] using hmvt
  -- MVT for `Q t 0` on the ball of radius `‖v‖` using `Q t 0 0 = 0` and `hQ_fderiv`
  have hQ_norm : ∀ t v, ‖v‖ < r₀ → ‖Q t 0 v‖ ≤ MQ 2 * ‖v‖ ^ 2 := by
    intro t v hv
    by_cases hv0 : v = 0
    · simp [hv0, hAQ.2.2.2.2.2.1 t 0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hfd_le : ∀ w ∈ Metric.closedBall (0 : V) ‖v‖, ‖fderiv ℝ (fun u => Q t 0 u) w‖ ≤ MQ 2 * ‖v‖ := by
      intro w hw
      have hw_le : ‖w‖ ≤ ‖v‖ := by simpa [Metric.mem_closedBall] using hw
      exact (hQ_fderiv t w (hw_le.trans_lt hv)).trans
        (mul_le_mul_of_nonneg_left hw_le (hMQ_nn 2))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => Q t 0 u) (s := Metric.closedBall (0 : V) ‖v‖) (x := (0 : V)) (y := v)
      (fun w _ => (hQ₀_cd.comp (contDiff_const.prod contDiff_id)).differentiable le_top w)
      hfd_le (convex_closedBall (0 : V) ‖v‖) (Metric.mem_closedBall_self hv_pos.le)
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    have h1 : ‖Q t 0 v‖ ≤ MQ 2 * ‖v‖ * ‖v‖ := by simpa [hAQ.2.2.2.2.2.1 t 0] using hmvt
    linarith only [h1, show MQ 2 * ‖v‖ * ‖v‖ = MQ 2 * ‖v‖ ^ 2 by ring]
  exact ⟨{
    r₀ := r₀
    r₀_pos := hr₀_pos
    MA := MA
    MQ := MQ
    MA_nonneg := hMA_nn
    MQ_nonneg := hMQ_nn
    A_iter_le := fun k t v hv => hMA k t v (hv.trans_le hr₀A)
    Q_iter_le := fun k t v hv => hMQ k t v (hv.trans_le hr₀Q)
    A_norm_le := hA_norm
    Q_fderiv_le := hQ_fderiv
    Q_norm_le := hQ_norm
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
