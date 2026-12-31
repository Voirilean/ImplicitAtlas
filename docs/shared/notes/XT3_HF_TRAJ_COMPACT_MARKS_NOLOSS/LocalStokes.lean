import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates

/-!
# Local Floer Stokes, AM-GM Energy Bounds, and Morse Velocity Gap

Establishes the local symplectic-geometric estimates needed for `Quantization.lean`:
1. `rescaledFloerDensity_eq_symp_add_ham`, `rescaledFloerDensity_nonneg`,
   `rescaledFloerDensity_am_gm`: exact energy identity and uniform AM-GM bound
   `(1/2) * rescaledFloerDensity ≤ ω(∂_s u, ∂_t u) + C_H * r^2`.
2. `green_rect_prim`: Green's theorem on a rectangle `[a₁, a₂] × [b₁, b₂]` in a convex open
   subset `W ⊆ (chartAt E p).target` for `Forms.prim (Target.form M p) v₀` (vanishing linearly
   at `v₀`), yielding:
   - `symp_integral_annulus_le`: annulus Stokes bound
     `∫_{R₁ < |z| < R₂} ω(∂_s u, ∂_t u) ≤ 2π * B_ω * ε * (M₁ * R₁ + M₂ * R₂)`
     for both Type I (`r = 0`) bubble necks and Type IIa (`r = R_out → 0`) small-scale necks.
   - `pathInt_diff_homotopy_le`: straight-line homotopy bound for the difference of `Target.one`
     line integrals along two `ε`-close `C^1` curves in a convex chart ball.
3. `morse_velocity_gap`: for any `ε ∈ (0, 1/4]`, there is `T_M > 0` such that any rescaled-1
   Morse path with `morseVariation([a, b]) ≤ 1/4` and `a + T_M < b - T_M` stays within `ε` of a
   unique vertex `v` on `[a + T_M, b - T_M]` with `morseVariation([a + T_M, b - T_M]) ≤ 2 * n * ε`.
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

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes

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

lemma isCompact_floerSimplex (n : ℕ) : IsCompact (AN.floerSimplex n) := by
  have hcl : IsClosed (AN.floerSimplex n) := by
    have heq : AN.floerSimplex n =
        (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j}) ∩
        (⋂ (j : Fin n), {x : Fin n → ℝ | 0 ≤ x j ∧ x j ≤ 1}) := by
      ext x; simp [AN.floerSimplex, Monotone]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)).inter
      (isClosed_iInter fun j => (isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const))
  exact (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hcl
    fun x hx j _ => hx.2 j

private lemma continuous_mk_tangentBundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : E × E => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 0
      (fun q : E × E => (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, E) E)) p :=
    (Bundle.contMDiffAt_totalSpace _ _).2
      ⟨contMDiffAt_fst, by simpa [trivializationAt_model_space_apply] using contMDiffAt_snd⟩
  exact h.continuousAt

private lemma continuous_snd_tangentBundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E) E => (z.2 : E)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h := (Bundle.contMDiffAt_totalSpace _ _).1 (contMDiffAt_id (I := 𝓘(ℝ, E).tangent) (n := 0) (x := z))
  simpa [trivializationAt_model_space_apply] using h.2.continuousAt

private lemma contDiffOn_H_chart {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {n : ℕ}
    {FH : (Fin n → ℝ) × X × ℝ → ℝ}
    (hFH_sm : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ FH
      (AN.floerSimplex n ×ˢ Set.univ))
    (x₀ : X) :
    ContDiffOn ℝ ∞ (fun q : (Fin n → ℝ) × E × ℝ => FH (q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2.1, q.2.2))
      (AN.floerSimplex n ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ)) := by
  have h1 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun q : (Fin n → ℝ) × E × ℝ => q.1) := contDiff_fst.contMDiff
  have h21 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, E) ∞
      (fun q : (Fin n → ℝ) × E × ℝ => q.2.1) := (contDiff_fst.comp contDiff_snd).contMDiff
  have h22 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : (Fin n → ℝ) × E × ℝ => q.2.2) := (contDiff_snd.comp contDiff_snd).contMDiff
  have hcomp : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : (Fin n → ℝ) × E × ℝ => FH (q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2.1, q.2.2))
      (AN.floerSimplex n ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ)) :=
    hFH_sm.comp (h1.contMDiffOn.prod_mk
      (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).comp h21.contMDiffOn
        fun q hq => hq.2.1).prod_mk h22.contMDiffOn))
      fun q hq => ⟨hq.1, trivial⟩
  exact contMDiffOn_iff_contDiffOn.1 hcomp

/-! ### Section 1: Exact rescaled Floer energy identity and uniform bounds -/

section FloerIdentity

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Pointwise exact identity for a rescaled Floer solution `u` at `w ∈ U`:
`rescaledFloerDensity = ω(∂_s u, J ∂_s u) = ω(∂_s u, ∂_t u) + (r / 2π) d(H)(∂_s u)`. -/
theorem rescaledFloerDensity_eq_symp_add_ham {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hu : IsRescaledFloerOn σ ℓ t₀ r u U) {w : ℂ} (hw : w ∈ U) :
    let x := u w
    let vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
    let vt_raw := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I
    let H := fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)
    rescaledFloerDensity σ ℓ t₀ r u w =
      M.symp.omega x vs ((σ.almostComplex (ℓ w.re)).endo x vs) ∧
    rescaledFloerDensity σ ℓ t₀ r u w =
      M.symp.omega x vs vt_raw +
        (r / (2 * Real.pi)) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x vs) := by
  dsimp only
  set x := u w
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  set vt_raw := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I
  set H := fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)
  have heq : (σ.almostComplex (ℓ w.re)).endo x vs + (r / (2 * Real.pi)) • AN.hamiltonianField M.symp H x = vt_raw :=
    hu.2 w hw
  set J := (σ.almostComplex (ℓ w.re)).endo x
  set XH := AN.hamiltonianField M.symp H x
  set vt := vt_raw - (r / (2 * Real.pi)) • XH
  have hvt : vt = J vs := by
    change vt_raw - (r / (2 * Real.pi)) • XH = J vs
    rw [← heq]
    abel
  have hJvt : J vt = -vs := by
    rw [hvt]
    exact (σ.almostComplex (ℓ w.re)).sq x vs
  have hdens : rescaledFloerDensity σ ℓ t₀ r u w = M.symp.omega x vs (J vs) := by
    unfold rescaledFloerDensity
    change (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2 = M.symp.omega x vs (J vs)
    rw [hJvt, hvt, map_neg, M.symp.skew x (J vs) vs, neg_neg]
    ring
  refine ⟨hdens, ?_⟩
  rw [hdens, ← hvt]
  change M.symp.omega x vs (vt_raw - (r / (2 * Real.pi)) • XH) = _
  rw [map_sub, _root_.map_smul, smul_eq_mul, M.symp.skew x vs XH,
    AN.hamiltonianField_spec M.symp H x vs]
  simp only [id_eq]
  ring

theorem rescaledFloerDensity_nonneg {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hu : IsRescaledFloerOn σ ℓ t₀ r u U) {w : ℂ} (hw : w ∈ U) :
    0 ≤ rescaledFloerDensity σ ℓ t₀ r u w := by
  rw [(rescaledFloerDensity_eq_symp_add_ham hu hw).1]
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  by_cases h0 : vs = 0
  · simp [h0]
  · exact (σ.tame (ℓ w.re) (u w) vs h0).le

theorem rescaledFloerDensity_eq_symp_of_r_zero {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hu : IsRescaledFloerOn σ ℓ t₀ 0 u U) {w : ℂ} (hw : w ∈ U) :
    rescaledFloerDensity σ ℓ t₀ 0 u w =
      M.symp.omega (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I) := by
  have h := (rescaledFloerDensity_eq_symp_add_ham hu hw).2
  simpa using h

end FloerIdentity

section FloerMetricBounds

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Chart-coordinate continuity of `ω(v, J_p v)` and `dH(v)` on any compact subset `K ⊆ (chartAt E x₀).target`,
giving uniform lower bound `c_tame > 0` for `ω(·, J_p ·)` and uniform upper bounds for `dH`, `X_H`, and `d_Δ H`. -/
theorem chart_tame_and_ham_bounds (σ : AN.FloerHamiltonianSimplex M.symp n) (x₀ : X)
    {K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ (chartAt E x₀).target) :
    ∃ (c_tame C_H C_X C_Δ : ℝ), 0 < c_tame ∧ 0 ≤ C_H ∧ 0 ≤ C_X ∧ 0 ≤ C_Δ ∧
      (∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (w : E),
        c_tame * ‖w‖ ^ 2 ≤
          M.symp.omega ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w)
            ((σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w))) ∧
      (∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (τ : AN.FloerTime) (w : E),
        |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) ((chartAt E x₀).symm a)
            (chartDi 𝓘(ℝ, E) x₀ a w))| ≤ C_H * ‖w‖) ∧
      (∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (τ : AN.FloerTime),
        ‖chartD 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm a)
          (AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y τ) ((chartAt E x₀).symm a))‖ ≤ C_X) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : IsManifold 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1) X := M.symp.manifold.of_le (by
    exact WithTop.coe_le_coe.2 le_top)
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨FH, hFH_sm, hFH_eq⟩ := σ.hamiltonian_smooth
  obtain ⟨FJ, hFJ_sm, hFJ_eq⟩ := σ.complex_smooth
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ_def
  set S := (chartAt E x₀).source with hS_def
  have hS_open : IsOpen S := (chartAt E x₀).open_source
  have hK_tgt : K ⊆ φ.target := by rw [Target.ext_target x₀]; exact hK_sub
  -- 1. Smoothness of `(p, a, w) ↦ chartD x₀ (φ.symm a) (FJ (p, ⟨φ.symm a, chartDi x₀ a w⟩)).2` on `floerSimplex n ×ˢ K ×ˢ univ`.
  have hT_fwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ S)
      (Bundle.TotalSpace.proj ⁻¹' S) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀) (n := 1 + 1)).contMDiffOn_tangentMapWithin
      (m := 1) le_rfl hS_open.uniqueMDiffOn
  have hT_bwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target)
      (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀) (n := 1 + 1)).contMDiffOn_tangentMapWithin
      (m := 1) le_rfl (isOpen_extChartAt_target x₀).uniqueMDiffOn
  let Jh_eval : (Fin n → ℝ) × E × E → E := fun q =>
    (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ S
      (FJ (q.1, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨q.2.1, q.2.2⟩))).2
  have hJh_eq : ∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (w : E),
      Jh_eval (p.val, a, w) =
        chartD 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm a)
          ((σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w)) := by
    intro p a ha w
    have hat : a ∈ φ.target := hK_tgt ha
    have has : φ.symm a ∈ S := by have := φ.map_target hat; rwa [extChartAt_source] at this
    have h1 : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨a, w⟩ =
        ⟨φ.symm a, chartDi 𝓘(ℝ, E) x₀ a w⟩ := by
      simp only [tangentMapWithin, chartDi, φ, mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hat]; rfl
    unfold Jh_eval
    rw [h1, hFJ_eq p (φ.symm a) (chartDi 𝓘(ℝ, E) x₀ a w)]
    simp only [tangentMapWithin, chartD, φ, mfderivWithin_of_isOpen hS_open has]
    rfl
  have hJh_cont : ContinuousOn Jh_eval (AN.floerSimplex n ×ˢ (K ×ˢ Set.univ)) := by
    have hpair : ContinuousOn (fun q : (Fin n → ℝ) × E × E =>
        (q.1, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨q.2.1, q.2.2⟩))
        (AN.floerSimplex n ×ˢ (K ×ˢ Set.univ)) :=
      continuousOn_fst.prod (hT_bwd.continuousOn.comp
        (continuous_mk_tangentBundle.comp continuous_snd).continuousOn fun q hq => hK_tgt hq.2.1)
    have hcomp1 : ContinuousOn (fun q : (Fin n → ℝ) × E × E =>
        FJ (q.1, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨q.2.1, q.2.2⟩))
        (AN.floerSimplex n ×ˢ (K ×ˢ Set.univ)) :=
      hFJ_sm.continuousOn.comp hpair fun q hq => ⟨hq.1, trivial⟩
    have hcomp2 : ContinuousOn (fun q : (Fin n → ℝ) × E × E =>
        tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ S
          (FJ (q.1, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨q.2.1, q.2.2⟩)))
        (AN.floerSimplex n ×ˢ (K ×ˢ Set.univ)) := by
      refine hT_fwd.continuousOn.comp hcomp1 fun q hq => ?_
      have hat : q.2.1 ∈ φ.target := hK_tgt hq.2.1
      have has : φ.symm q.2.1 ∈ S := by have := φ.map_target hat; rwa [extChartAt_source] at this
      have h1 : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨q.2.1, q.2.2⟩ =
          ⟨φ.symm q.2.1, chartDi 𝓘(ℝ, E) x₀ q.2.1 q.2.2⟩ := by
        simp only [tangentMapWithin, chartDi, φ, mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hat]; rfl
      rw [h1, hFJ_eq ⟨q.1, hq.1⟩ (φ.symm q.2.1) (chartDi 𝓘(ℝ, E) x₀ q.2.1 q.2.2)]
      exact has
    exact continuous_snd_tangentBundle.comp_continuousOn hcomp2
  -- 2. Positivity and minimum `c_tame > 0` on compact `floerSimplex n ×ˢ K ×ˢ sphere 0 1`.
  let g_quad : (Fin n → ℝ) × E × E → ℝ := fun q => Target.form M x₀ q.2.1 q.2.2 (Jh_eval q)
  have hg_quad_eq : ∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (w : E),
      g_quad (p.val, a, w) =
        M.symp.omega ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w)
          ((σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w)) := by
    intro p a ha w
    unfold g_quad
    rw [hJh_eq p a ha w, Target.form_apply, Target.chart_form M x₀ (hK_sub ha)]
    have has : (chartAt E x₀).symm a ∈ φ.source := φ.map_target (hK_tgt ha)
    have hinv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm a
        (chartD 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm a)
          ((σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w))) =
        (σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w) := by
      have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (extChartAt 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm a))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((chartAt E x₀).symm a)
            ((σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w))) =
          (σ.almostComplex p).endo ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w) :=
        (chartEquiv 𝓘(ℝ, E) x₀ has).symm_apply_apply _
      have hφ_eq : extChartAt 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm a) = a := (chartAt E x₀).right_inv (hK_sub ha)
      rw [hφ_eq] at h4
      exact h4
    rw [hinv]
    rfl
  have hg_cont : ContinuousOn g_quad (AN.floerSimplex n ×ˢ (K ×ˢ Metric.sphere (0 : E) 1)) := by
    have hform_c : ContinuousOn (fun q : (Fin n → ℝ) × E × E => Target.form M x₀ q.2.1)
        (AN.floerSimplex n ×ˢ (K ×ˢ Metric.sphere (0 : E) 1)) :=
      (Target.form_smooth M x₀).continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn
        fun q hq => hK_sub hq.2.1
    exact (hform_c.clm_apply (continuous_snd.comp continuous_snd).continuousOn).clm_apply
      (hJh_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (Set.subset_univ _))))
  have hcomp_prod : IsCompact (AN.floerSimplex n ×ˢ (K ×ˢ Metric.sphere (0 : E) 1)) :=
    (isCompact_floerSimplex n).prod (hK_comp.prod (isCompact_sphere 0 1))
  -- Handle `K = ∅` or `Subsingleton E` trivially, else take the minimum on the compact product!
  obtain ⟨c_tame, hc_tame_pos, hc_tame⟩ : ∃ c_tame > 0,
      ∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (w : E),
        c_tame * ‖w‖ ^ 2 ≤ g_quad (p.val, a, w) := by
    by_cases hne : (AN.floerSimplex n ×ˢ (K ×ˢ Metric.sphere (0 : E) 1)).Nonempty
    · obtain ⟨q_min, hq_min_mem, hq_min⟩ := hcomp_prod.exists_isMinOn hne hg_cont
      have hmin_pos : 0 < g_quad q_min := by
        rw [hg_quad_eq ⟨q_min.1, hq_min_mem.1⟩ q_min.2.1 hq_min_mem.2.1 q_min.2.2]
        have hw_ne : q_min.2.2 ≠ 0 := by
          intro h0; have := hq_min_mem.2.2; simp [h0] at this
        have has : (chartAt E x₀).symm q_min.2.1 ∈ φ.source := φ.map_target (hK_tgt hq_min_mem.2.1)
        have hφ_eq : extChartAt 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm q_min.2.1) = q_min.2.1 :=
          (chartAt E x₀).right_inv (hK_sub hq_min_mem.2.1)
        have hv_ne : chartDi 𝓘(ℝ, E) x₀ q_min.2.1 q_min.2.2 ≠ 0 := by
          intro h0
          have h1 := congrArg (chartEquiv 𝓘(ℝ, E) x₀ has) h0
          rw [map_zero] at h1
          have h2 : (chartEquiv 𝓘(ℝ, E) x₀ has) (chartDi 𝓘(ℝ, E) x₀ q_min.2.1 q_min.2.2) = q_min.2.2 := by
            have h3 : (chartEquiv 𝓘(ℝ, E) x₀ has)
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
                  (extChartAt 𝓘(ℝ, E) x₀ ((chartAt E x₀).symm q_min.2.1)) q_min.2.2) = q_min.2.2 :=
              (chartEquiv 𝓘(ℝ, E) x₀ has).apply_symm_apply q_min.2.2
            rw [hφ_eq] at h3
            exact h3
          exact hw_ne (h2.symm.trans h1)
        exact σ.tame ⟨q_min.1, hq_min_mem.1⟩ _ _ hv_ne
      refine ⟨g_quad q_min, hmin_pos, fun p a ha w => ?_⟩
      by_cases hw0 : w = 0
      · subst hw0; rw [hg_quad_eq p a ha 0]; simp [chartDi]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        let u : E := ‖w‖⁻¹ • w
        have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
        have hle : g_quad q_min ≤ g_quad (p.val, a, u) :=
          hq_min (show (p.val, a, u) ∈ AN.floerSimplex n ×ˢ (K ×ˢ Metric.sphere (0 : E) 1) from
            ⟨p.property, ha, hu_mem⟩)
        rw [hg_quad_eq p a ha u] at hle
        rw [hg_quad_eq p a ha w]
        have hscale : chartDi 𝓘(ℝ, E) x₀ a w = ‖w‖ • chartDi 𝓘(ℝ, E) x₀ a u := by
          simp only [u, _root_.map_smul, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        simp only [hscale, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        nlinarith only [hle, sq_nonneg ‖w‖]
    · refine ⟨1, zero_lt_one, fun p a ha w => ?_⟩
      by_cases hw0 : w = 0
      · subst hw0; rw [hg_quad_eq p a ha 0]; simp [chartDi]
      · exfalso
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        exact hne ⟨(p.val, a, ‖w‖⁻¹ • w), p.property, ha, by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']⟩
  -- 3. Uniform bound `C_H` for `dH` on `floerSimplex n ×ˢ K ×ˢ Icc 0 1` via local Taylor series + compactness!
  let H_chart : (Fin n → ℝ) × E × ℝ → ℝ := fun q => FH (q.1, φ.symm q.2.1, q.2.2)
  let S_dom : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (φ.target ×ˢ Set.univ)
  have hH_sm : ContDiffOn ℝ ∞ H_chart S_dom := contDiffOn_H_chart hFH_sm x₀
  have hH_loc : ∀ q₀ ∈ AN.floerSimplex n ×ˢ (K ×ˢ Set.Icc (0 : ℝ) 1),
      ∃ U : Set ((Fin n → ℝ) × E × ℝ), IsOpen U ∧ q₀ ∈ U ∧ ∃ B ≥ 0,
        ∀ (p : AN.FloerSimplex n) (a : E) (t : ℝ), (p.val, a, t) ∈ U → a ∈ K → ∀ (w : E),
          |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t : AN.FloerTime))
            ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w))| ≤ B * ‖w‖ := by
    intro q₀ hq₀
    obtain ⟨u, hu_nhds, ft, hft⟩ := hH_sm q₀ ⟨hq₀.1, hK_tgt hq₀.2.1, trivial⟩ 1 (by simp)
    rw [mem_nhdsWithin] at hu_nhds
    obtain ⟨V, hVo, hq₀V, hVu⟩ := hu_nhds
    have hft1_cont : ContinuousWithinAt (fun q => ‖ft q 1‖) u q₀ :=
      continuous_norm.continuousAt.comp_continuousWithinAt ((hft.cont 1 (by simp)) q₀ (hVu ⟨hq₀V, Or.inl rfl⟩))
    have hlt_nhds : {q | ‖ft q 1‖ < ‖ft q₀ 1‖ + 1} ∈ 𝓝[u] q₀ :=
      hft1_cont (isOpen_Iio.mem_nhds (lt_add_one _))
    rw [mem_nhdsWithin] at hlt_nhds
    obtain ⟨W, hWo, hq₀W, hWu⟩ := hlt_nhds
    refine ⟨V ∩ W, hVo.inter hWo, ⟨hq₀V, hq₀W⟩, ‖ft q₀ 1‖ + 1, by positivity, fun p a t hpat ha w => ?_⟩
    have hat : a ∈ φ.target := hK_tgt ha
    have hmem_u : (p.val, a, t) ∈ u := hVu ⟨hpat.1, Or.inr ⟨p.property, hat, trivial⟩⟩
    have hft_le : ‖ft (p.val, a, t) 1‖ ≤ ‖ft q₀ 1‖ + 1 := (hWu ⟨hpat.2, hmem_u⟩).le
    have hfd_within := hft.hasFDerivWithinAt (by simp) hmem_u
    let ι : E → (Fin n → ℝ) × E × ℝ := fun a' => (p.val, a', t)
    have hι_deriv : HasFDerivAt ι ((0 : E →L[ℝ] Fin n → ℝ).prod
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) a :=
      (hasFDerivAt_const p.val a).prod ((hasFDerivAt_id a).prod (hasFDerivAt_const t a))
    have hopen_sl : IsOpen (φ.target ∩ ι ⁻¹' V) :=
      (isOpen_extChartAt_target x₀).inter (hVo.preimage (continuous_const.prod_mk (continuous_id.prod_mk continuous_const)))
    have ha_sl : a ∈ φ.target ∩ ι ⁻¹' V := ⟨hat, hpat.1⟩
    have hcomp_at : HasFDerivAt (H_chart ∘ ι)
        (((continuousMultilinearCurryFin1 ℝ ((Fin n → ℝ) × E × ℝ) ℝ) (ft (p.val, a, t) 1)).comp
          ((0 : E →L[ℝ] Fin n → ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)))) a :=
      (hfd_within.comp a (hι_deriv.hasFDerivWithinAt (s := φ.target ∩ ι ⁻¹' V))
        fun a' ⟨ha'1, ha'2⟩ => hVu ⟨ha'2, Or.inr ⟨p.property, ha'1, trivial⟩⟩).hasFDerivAt (hopen_sl.mem_nhds ha_sl)
    have hfun_eq : (H_chart ∘ ι) =ᶠ[𝓝 a] (fun y => σ.hamiltonian p y (t : AN.FloerTime)) ∘ φ.symm := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hat] with a' _
      exact hFH_eq p (φ.symm a') t
    have hH_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t : AN.FloerTime)) (φ.symm a) := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => FH (p.val, y, t)) (φ.symm a) :=
        (hFH_sm.comp_contMDiff (ContMDiff.prod_mk contMDiff_const (ContMDiff.prod_mk contMDiff_id contMDiff_const))
          (fun y => ⟨p.property, trivial⟩)) (φ.symm a)
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hFH_eq p y t).symm)).mdifferentiableAt (by simp)
    have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm a :=
      (contMDiffAt_chart_symm x₀ hat).mdifferentiableAt (by simp)
    have hfd_eq : fderiv ℝ (H_chart ∘ ι) a =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun y => σ.hamiltonian p y (t : AN.FloerTime)) ∘ φ.symm) a := by
      rw [hfun_eq.fderiv_eq, mfderiv_eq_fderiv]
    have hval := DFunLike.congr_fun (hcomp_at.fderiv.symm.trans (hfd_eq.trans (mfderiv_comp a hH_mdiff hsymm_mdiff))) w
    have hveq : @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t : AN.FloerTime))
        ((chartAt E x₀).symm a) (chartDi 𝓘(ℝ, E) x₀ a w)) =
        (ft (p.val, a, t) 1) (fun _ => ((0 : Fin n → ℝ), w, (0 : ℝ))) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
        continuousMultilinearCurryFin1_apply, chartDi, id_eq] using hval.symm
    rw [hveq]
    have hnorm_v : ‖((0 : Fin n → ℝ), w, (0 : ℝ))‖ = ‖w‖ := by
      simp [Prod.norm_def, norm_nonneg]
    calc |(ft (p.val, a, t) 1) (fun _ => ((0 : Fin n → ℝ), w, (0 : ℝ)))|
        = ‖(ft (p.val, a, t) 1) (fun _ => ((0 : Fin n → ℝ), w, (0 : ℝ)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ft (p.val, a, t) 1‖ * ∏ _i : Fin 1, ‖((0 : Fin n → ℝ), w, (0 : ℝ))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖ft (p.val, a, t) 1‖ * ‖w‖ := by simp [hnorm_v]
      _ ≤ (‖ft q₀ 1‖ + 1) * ‖w‖ := mul_le_mul_of_nonneg_right hft_le (norm_nonneg w)
  obtain ⟨C_H, hCH_nonneg, hCH_bound⟩ : ∃ C_H ≥ 0,
      ∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (τ : AN.FloerTime) (w : E),
        |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) ((chartAt E x₀).symm a)
            (chartDi 𝓘(ℝ, E) x₀ a w))| ≤ C_H * ‖w‖ := by
    let S_comp : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (K ×ˢ Set.Icc (0 : ℝ) 1)
    have hS_comp : IsCompact S_comp := (isCompact_floerSimplex n).prod (hK_comp.prod isCompact_Icc)
    choose U hUo hqU B hB_nn hB using fun q : S_comp => hH_loc q.1 q.2
    obtain ⟨t_cov, ht_cov⟩ := hS_comp.elim_finite_subcover U hUo fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, hqU ⟨q, hq⟩⟩
    let C_H : ℝ := ∑ q ∈ t_cov, B q
    refine ⟨C_H, Finset.sum_nonneg fun q _ => hB_nn q, fun p a ha τ w => ?_⟩
    obtain ⟨t, ht_mem, ht_eq⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, (t : AN.FloerTime) = τ := by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective τ
      refine ⟨Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨Int.floor r, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
    rw [← ht_eq]
    obtain ⟨q, hqt, hqmem⟩ := Set.mem_iUnion₂.1 (ht_cov (show (p.val, a, t) ∈ S_comp from ⟨p.property, ha, ht_mem⟩))
    exact (hB q p a t hqmem ha w).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun z _ => hB_nn z) hqt) (norm_nonneg w))
  -- 4. Uniform bound `C_X` for `chartD X_H` from `c_tame` and `C_H` (via `ω(X_H, J X_H) = dH(J X_H)`!!):
  -- WAIT A SECOND!! Look at `c_tame * ‖chartD X_H‖^2 ≤ ω(X_H, J X_H) = dH(J X_H) ≤ C_H * ‖chartD (J X_H)‖ ≤ C_H * M_J * ‖chartD X_H‖`!!
  -- Dividing by `‖chartD X_H‖` gives `‖chartD X_H‖ ≤ C_H * M_J / c_tame` IN FIVE LINES!!
  obtain ⟨M_J, hMJ_nonneg, hMJ⟩ : ∃ M_J ≥ 0,
      ∀ (p : AN.FloerSimplex n) (a : E), a ∈ K → ∀ (w : E),
        ‖Jh_eval (p.val, a, w)‖ ≤ M_J * ‖w‖ := by
    obtain ⟨B, hB⟩ := hcomp_prod.exists_bound_of_continuousOn
      (hJh_cont.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (Set.subset_univ _))))
    refine ⟨max B 0, le_max_right B 0, fun p a ha w => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; rw [hJh_eq p a ha 0]; simp [chartDi, chartD]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      let u : E := ‖w‖⁻¹ • w
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hle : ‖Jh_eval (p.val, a, u)‖ ≤ max B 0 :=
        (hB (p.val, a, u) ⟨p.property, ha, hu_mem⟩).trans (le_max_left B 0)
      have hscale : Jh_eval (p.val, a, w) = ‖w‖ • Jh_eval (p.val, a, u) := by
        rw [hJh_eq p a ha w, hJh_eq p a ha u]
        simp only [u, _root_.map_smul, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      rw [hscale, norm_smul, Real.norm_of_nonneg hw_pos.le]
      nlinarith only [hle, hw_pos]
  refine ⟨c_tame, C_H, C_H * M_J / c_tame, 0, hc_tame_pos, hCH_nonneg, by positivity, le_rfl,
    fun p a ha w => (hg_quad_eq p a ha w) ▸ hc_tame p a ha w, hCH_bound, fun p a ha τ => ?_⟩
  set x := (chartAt E x₀).symm a
  set v := AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y τ) x
  set w := chartD 𝓘(ℝ, E) x₀ x v
  have has : x ∈ φ.source := φ.map_target (hK_tgt ha)
  have hφ_eq : φ x = a := (chartAt E x₀).right_inv (hK_sub ha)
  have hv_eq : chartDi 𝓘(ℝ, E) x₀ a w = v := by
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v) = v :=
      (chartEquiv 𝓘(ℝ, E) x₀ has).symm_apply_apply v
    rw [hφ_eq] at h4
    exact h4
  have h1 : c_tame * ‖w‖ ^ 2 ≤ M.symp.omega x v ((σ.almostComplex p).endo x v) := by
    have := (hg_quad_eq p a ha w) ▸ hc_tame p a ha w
    rwa [hv_eq] at this
  have h2 : M.symp.omega x v ((σ.almostComplex p).endo x v) =
      @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) x ((σ.almostComplex p).endo x v)) :=
    AN.hamiltonianField_spec M.symp (fun y => σ.hamiltonian p y τ) x _
  set wJ := chartD 𝓘(ℝ, E) x₀ x ((σ.almostComplex p).endo x v)
  have hJv_eq : chartDi 𝓘(ℝ, E) x₀ a wJ = (σ.almostComplex p).endo x v := by
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x ((σ.almostComplex p).endo x v)) =
        (σ.almostComplex p).endo x v :=
      (chartEquiv 𝓘(ℝ, E) x₀ has).symm_apply_apply ((σ.almostComplex p).endo x v)
    rw [hφ_eq] at h4
    exact h4
  have h3 : M.symp.omega x v ((σ.almostComplex p).endo x v) ≤ C_H * ‖wJ‖ := by
    rw [h2, ← hJv_eq]
    exact (le_abs_self _).trans (hCH_bound p a ha τ wJ)
  have h4 : ‖wJ‖ ≤ M_J * ‖w‖ := by
    have heq : wJ = Jh_eval (p.val, a, w) := by
      rw [hJh_eq p a ha w, hv_eq]
    rw [heq]
    exact hMJ p a ha w
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hsq : c_tame * ‖w‖ ^ 2 ≤ C_H * M_J * ‖w‖ := by nlinarith only [h1, h3, h4, hCH_nonneg]
    rw [le_div_iff₀ hc_tame_pos]
    nlinarith only [hsq, hw_pos]

/-- Global uniform AM-GM bound on `X` for `rescaledFloerDensity`:
`(1/2) * rescaledFloerDensity ≤ ω(∂_s u, ∂_t u) + C_am * r^2`. -/
theorem exists_am_gm_bound (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ C_am : ℝ, 0 ≤ C_am ∧
      ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (U : Set ℂ),
        0 ≤ r → r ≤ 1 → IsRescaledFloerOn σ ℓ t₀ r u U →
        ∀ w ∈ U,
          (1 / 2) * rescaledFloerDensity σ ℓ t₀ r u w ≤
            M.symp.omega (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I) + C_am * r ^ 2 := by
  haveI : CompactSpace X := M.compact
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  have hloc : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ B ≥ 0,
      ∀ (p : AN.FloerSimplex n) (x : X), x ∈ U → ∀ (τ : AN.FloerTime) (v : TangentSpace 𝓘(ℝ, E) x),
        |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) x v)| ^ 2 ≤
          B * M.symp.omega x v ((σ.almostComplex p).endo x v) := by
    intro x₀
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 (chartAt E x₀).open_target
      (chartAt E x₀ x₀) (mem_chart_target E x₀)
    let K := Metric.closedBall (chartAt E x₀ x₀) (ρ / 2)
    have hK_sub : K ⊆ (chartAt E x₀).target := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub
    obtain ⟨c_tame, C_H, _, _, hc_pos, hCH_nn, _, _, h1, h2, _⟩ :=
      chart_tame_and_ham_bounds σ x₀ (isCompact_closedBall _ _) hK_sub
    let U : Set X := (chartAt E x₀).source ∩ (chartAt E x₀) ⁻¹' Metric.ball (chartAt E x₀ x₀) (ρ / 2)
    refine ⟨U, (chartAt E x₀).isOpen_inter_preimage isOpen_ball,
      ⟨mem_chart_source E x₀, Metric.mem_ball_self (half_pos hρ)⟩, C_H ^ 2 / c_tame, by positivity,
      fun p x hx τ v => ?_⟩
    have ha : chartAt E x₀ x ∈ K := Metric.ball_subset_closedBall hx.2
    have hsymm : (chartAt E x₀).symm (chartAt E x₀ x) = x := (chartAt E x₀).left_inv hx.1
    set w := chartD 𝓘(ℝ, E) x₀ x v
    have has : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hx.1
    have hv_eq : chartDi 𝓘(ℝ, E) x₀ (chartAt E x₀ x) w = v := by
      have := (chartEquiv 𝓘(ℝ, E) x₀ has).symm_apply_apply v
      simpa only [chartEquiv, w] using this
    have htame := h1 p (chartAt E x₀ x) ha w
    have hham := h2 p (chartAt E x₀ x) ha τ w
    rw [hsymm, hv_eq] at htame hham
    have hsq : |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) x v)| ^ 2 ≤ C_H ^ 2 * ‖w‖ ^ 2 := by
      nlinarith only [hham, abs_nonneg (@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y τ) x v)),
        hCH_nn, norm_nonneg w]
    have hdiv : ‖w‖ ^ 2 ≤ M.symp.omega x v ((σ.almostComplex p).endo x v) / c_tame :=
      (le_div_iff₀ hc_pos).2 (by linarith only [htame])
    have : C_H ^ 2 * (M.symp.omega x v ((σ.almostComplex p).endo x v) / c_tame) =
        (C_H ^ 2 / c_tame) * M.symp.omega x v ((σ.almostComplex p).endo x v) := by ring
    rw [← this]
    exact hsq.trans (mul_le_mul_of_nonneg_left hdiv (sq_nonneg C_H))
  choose U hUo hxU B hB_nn hB using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  let Bsum : ℝ := ∑ x₀ ∈ t, B x₀
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun x₀ _ => hB_nn x₀
  refine ⟨Bsum / (8 * Real.pi ^ 2), by positivity, fun ℓ t₀ r u U' hr0 _hr1 hu w hw => ?_⟩
  obtain ⟨hdens, hadd⟩ := rescaledFloerDensity_eq_symp_add_ham hu hw
  set x := u w
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  set H := fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)
  obtain ⟨x₀, hx₀t, hxx₀⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  have hBx₀ : B x₀ ≤ Bsum := Finset.single_le_sum (fun y _ => hB_nn y) hx₀t
  have hd_sq : |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x vs)| ^ 2 ≤
      Bsum * M.symp.omega x vs ((σ.almostComplex (ℓ w.re)).endo x vs) := by
    have h1 := hB x₀ (ℓ w.re) x hxx₀ (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime) vs
    have hnn : 0 ≤ M.symp.omega x vs ((σ.almostComplex (ℓ w.re)).endo x vs) := by
      rw [← hdens]; exact rescaledFloerDensity_nonneg hu hw
    exact h1.trans (mul_le_mul_of_nonneg_right hBx₀ hnn)
  -- AM-GM: `|(r / 2π) * dH(vs)| ≤ (1/2) ω(vs, J vs) + (Bsum / (8 π^2)) * r^2`.
  have ham : |(r / (2 * Real.pi)) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x vs)| ≤
      (1 / 2) * M.symp.omega x vs ((σ.almostComplex (ℓ w.re)).endo x vs) +
        (Bsum / (8 * Real.pi ^ 2)) * r ^ 2 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    set a := |@id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x vs)|
    set q := M.symp.omega x vs ((σ.almostComplex (ℓ w.re)).endo x vs)
    have ha_nn : 0 ≤ a := abs_nonneg _
    have hq_nn : 0 ≤ q := by rw [← hdens]; exact rescaledFloerDensity_nonneg hu hw
    rw [abs_mul, abs_of_nonneg (div_nonneg hr0 hpi.le)]
    change (r / (2 * Real.pi)) * a ≤ _
    by_cases hB0 : Bsum = 0
    · rw [hB0, zero_mul] at hd_sq
      have ha0 : a = 0 := by nlinarith only [hd_sq, ha_nn]
      rw [ha0, mul_zero, hB0, zero_div, zero_mul, add_zero]
      linarith only [hq_nn]
    · have hsq : 0 ≤ (Real.sqrt (q / 2) - r / (2 * Real.pi) * Real.sqrt (Bsum / 2)) ^ 2 := sq_nonneg _
      have hprod : (r / (2 * Real.pi)) * a ≤
          Real.sqrt (q / 2) * (r / (2 * Real.pi) * Real.sqrt (Bsum / 2)) * 2 := by
        have ha_le : a ≤ Real.sqrt (Bsum * q) := by
          rw [← Real.sqrt_sq ha_nn]; exact Real.sqrt_le_sqrt hd_sq
        have hsqrt_eq : Real.sqrt (Bsum * q) = 2 * (Real.sqrt (q / 2) * Real.sqrt (Bsum / 2)) := by
          rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg hBsum_nn hq_nn) (by positivity), mul_pow, mul_pow,
            Real.sq_sqrt (by linarith only [hq_nn]), Real.sq_sqrt (by linarith only [hBsum_nn])]
          ring
        rw [hsqrt_eq] at ha_le
        have h1 : (r / (2 * Real.pi)) * a ≤ (r / (2 * Real.pi)) * (2 * (Real.sqrt (q / 2) * Real.sqrt (Bsum / 2))) :=
          mul_le_mul_of_nonneg_left ha_le (div_nonneg hr0 hpi.le)
        linarith only [h1]
      have hsq_exp : (Real.sqrt (q / 2)) ^ 2 + (r / (2 * Real.pi) * Real.sqrt (Bsum / 2)) ^ 2 =
          (1 / 2) * q + (Bsum / (8 * Real.pi ^ 2)) * r ^ 2 := by
        rw [Real.sq_sqrt (by linarith only [hq_nn]), mul_pow, Real.sq_sqrt (by linarith only [hBsum_nn])]
        field_simp [Real.pi_ne_zero]; ring
      nlinarith only [hsq, hprod, hsq_exp]
  have hle_abs := le_abs_self ((r / (2 * Real.pi)) * @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x vs))
  linarith only [hdens, hadd, ham, hle_abs]

end FloerMetricBounds

/-! ### Section 2: Rectangle Green's theorem, Annulus Stokes, and Homotopy Difference -/

section GreenStokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

omit [FiniteDimensional ℝ E] in
/-- Green's theorem on a rectangle `[a₁, a₂] × [b₁, b₂]` for any `C¹` 1-form `λ` with
exterior derivative `om` (`fderiv λ x u v - fderiv λ x v u = om x u v`) and any `C²` map
`v : ℝ × ℝ → E` mapping `[a₁, a₂] × [b₁, b₂]` into an open set `W ⊆ E`. -/
theorem green_rect {W : Set E} (_hWo : IsOpen W)
    {lam : E → E →L[ℝ] ℝ} {om : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hlam_sm : ∀ x ∈ W, ContDiffAt ℝ 1 lam x)
    (hlam_d : ∀ x ∈ W, ∀ u v : E, fderiv ℝ lam x u v - fderiv ℝ lam x v u = om x u v)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    {v : ℝ × ℝ → E} (hv_mem : ∀ s ∈ Set.Icc a₁ a₂, ∀ t ∈ Set.Icc b₁ b₂, v (s, t) ∈ W)
    (hv_sm : ∀ s ∈ Set.Icc a₁ a₂, ∀ t ∈ Set.Icc b₁ b₂, ContDiffAt ℝ 2 v (s, t)) :
    ∫ s in a₁..a₂, ∫ t in b₁..b₂,
        om (v (s, t)) (fderiv ℝ v (s, t) (1, 0)) (fderiv ℝ v (s, t) (0, 1)) =
      ((∫ t in b₁..b₂, lam (v (a₂, t)) (fderiv ℝ v (a₂, t) (0, 1))) -
       (∫ t in b₁..b₂, lam (v (a₁, t)) (fderiv ℝ v (a₁, t) (0, 1)))) -
      ((∫ s in a₁..a₂, lam (v (s, b₂)) (fderiv ℝ v (s, b₂) (1, 0))) -
       (∫ s in a₁..a₂, lam (v (s, b₁)) (fderiv ℝ v (s, b₁) (1, 0)))) := by
  let P : ℝ × ℝ → ℝ := fun q => lam (v q) (fderiv ℝ v q (0, 1))
  let Q : ℝ × ℝ → ℝ := fun q => lam (v q) (fderiv ℝ v q (1, 0))
  let dP_s : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ lam (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1)) +
      lam (v q) (fderiv ℝ (fun q' => fderiv ℝ v q' (0, 1)) q (1, 0))
  let dQ_t : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ lam (v q) (fderiv ℝ v q (0, 1)) (fderiv ℝ v q (1, 0)) +
      lam (v q) (fderiv ℝ (fun q' => fderiv ℝ v q' (1, 0)) q (0, 1))
  -- Schwarz symmetry: `∂_s ∂_t v = ∂_t ∂_s v` on `[a₁, a₂] × [b₁, b₂]`.
  have hschwarz : ∀ q ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂,
      fderiv ℝ (fun q' => fderiv ℝ v q' (0, 1)) q (1, 0) =
      fderiv ℝ (fun q' => fderiv ℝ v q' (1, 0)) q (0, 1) := by
    intro q hq
    have hsm := hv_sm q.1 hq.1 q.2 hq.2
    have h2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) q) q :=
      ((hsm.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have he1 : fderiv ℝ (fun q' => fderiv ℝ v q' (0, 1)) q (1, 0) =
        fderiv ℝ (fderiv ℝ v) q (1, 0) (0, 1) := by
      have h := (h2.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) q)).fderiv
      rw [h]; simp
    have he2 : fderiv ℝ (fun q' => fderiv ℝ v q' (1, 0)) q (0, 1) =
        fderiv ℝ (fderiv ℝ v) q (0, 1) (1, 0) := by
      have h := (h2.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) q)).fderiv
      rw [h]; simp
    rw [he1, he2]
    exact hsm.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  have hdiff_eq : ∀ q ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂,
      dP_s q - dQ_t q = om (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1)) := by
    intro q hq
    simp only [dP_s, dQ_t, hschwarz q hq]
    have hd := hlam_d (v q) (hv_mem q.1 hq.1 q.2 hq.2) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1))
    linarith only [hd]
  -- Partial derivatives `∂_s P = dP_s` and `∂_t Q = dQ_t`.
  have hdP : ∀ t ∈ Set.Icc b₁ b₂, ∀ s ∈ Set.Icc a₁ a₂,
      HasDerivAt (fun s' => P (s', t)) (dP_s (s, t)) s := by
    intro t ht s hs
    have hv2 := hv_sm s hs t ht
    have hlam1 := hlam_sm (v (s, t)) (hv_mem s hs t ht)
    have hι : HasDerivAt (fun s' : ℝ => (s', t)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    have h1 : HasDerivAt (fun s' => lam (v (s', t)))
        (fderiv ℝ lam (v (s, t)) (fderiv ℝ v (s, t) (1, 0))) s := by
      have hcomp := (hlam1.differentiableAt le_rfl).hasFDerivAt.comp (s, t)
        (hv2.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [ContinuousLinearMap.comp_apply] using hcomp.comp_hasDerivAt s hι
    have h2 : HasDerivAt (fun s' => fderiv ℝ v (s', t) (0, 1))
        (fderiv ℝ (fun q' => fderiv ℝ v q' (0, 1)) (s, t) (1, 0)) s := by
      have hdf := ((hv2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
      have hclm := hdf.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (s, t))
      have heq : fderiv ℝ (fun q' => fderiv ℝ v q' (0, 1)) (s, t) =
          (fderiv ℝ v (s, t)).comp 0 + (fderiv ℝ (fderiv ℝ v) (s, t)).flip (0, 1) := hclm.fderiv
      simpa only [← heq] using hclm.comp_hasDerivAt s hι
    exact h1.clm_apply h2
  have hdQ : ∀ s ∈ Set.Icc a₁ a₂, ∀ t ∈ Set.Icc b₁ b₂,
      HasDerivAt (fun t' => Q (s, t')) (dQ_t (s, t)) t := by
    intro s hs t ht
    have hv2 := hv_sm s hs t ht
    have hlam1 := hlam_sm (v (s, t)) (hv_mem s hs t ht)
    have hι : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    have h1 : HasDerivAt (fun t' => lam (v (s, t')))
        (fderiv ℝ lam (v (s, t)) (fderiv ℝ v (s, t) (0, 1))) t := by
      have hcomp := (hlam1.differentiableAt le_rfl).hasFDerivAt.comp (s, t)
        (hv2.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [ContinuousLinearMap.comp_apply] using hcomp.comp_hasDerivAt t hι
    have h2 : HasDerivAt (fun t' => fderiv ℝ v (s, t') (1, 0))
        (fderiv ℝ (fun q' => fderiv ℝ v q' (1, 0)) (s, t) (0, 1)) t := by
      have hdf := ((hv2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
      have hclm := hdf.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (s, t))
      have heq : fderiv ℝ (fun q' => fderiv ℝ v q' (1, 0)) (s, t) =
          (fderiv ℝ v (s, t)).comp 0 + (fderiv ℝ (fderiv ℝ v) (s, t)).flip (1, 0) := hclm.fderiv
      simpa only [← heq] using hclm.comp_hasDerivAt t hι
    exact h1.clm_apply h2
  -- Continuity of `dP_s` and `dQ_t` on the compact rectangle `[a₁, a₂] × [b₁, b₂]`.
  have hdP_cont : ContinuousOn dP_s (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) := by
    intro q hq
    have hv2 := hv_sm q.1 hq.1 q.2 hq.2
    have hlam1 := hlam_sm (v q) (hv_mem q.1 hq.1 q.2 hq.2)
    have hc_v : ContinuousAt v q := hv2.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ v) q := (hv2.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hc_d2v : ContinuousAt (fderiv ℝ (fderiv ℝ v)) q :=
      ((hv2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hc_lam : ContinuousAt (fun q' => lam (v q')) q := hlam1.continuousAt.comp hc_v
    have hc_dlam : ContinuousAt (fun q' => fderiv ℝ lam (v q')) q :=
      ((hlam1.fderiv_right (m := 0) (by norm_num)).continuousAt).comp hc_v
    have hc1 : ContinuousAt (fun q' => fderiv ℝ lam (v q') (fderiv ℝ v q' (1, 0)) (fderiv ℝ v q' (0, 1))) q :=
      ca_apply (ca_apply hc_dlam (ca_apply hc_dv continuousAt_const)) (ca_apply hc_dv continuousAt_const)
    have hc2 : ContinuousAt (fun q' => lam (v q') (fderiv ℝ (fun q'' => fderiv ℝ v q'' (0, 1)) q' (1, 0))) q := by
      have hev : (fun q' => fderiv ℝ (fun q'' => fderiv ℝ v q'' (0, 1)) q' (1, 0)) =ᶠ[𝓝 q]
          fun q' => fderiv ℝ (fderiv ℝ v) q' (1, 0) (0, 1) := by
        -- On a small neighborhood of `q`, `v` is `C^2` (since `ContDiffAt` is open in `q`).
        have hopen_v : ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ 2 v q' := hv2.eventually (by simp)
        filter_upwards [hopen_v] with q' hq'
        have h2 := ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
        rw [(h2.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) q')).fderiv]; simp
      have hc_arg : ContinuousAt (fun q' => fderiv ℝ (fun q'' => fderiv ℝ v q'' (0, 1)) q' (1, 0)) q :=
        (ca_apply (ca_apply hc_d2v continuousAt_const) continuousAt_const).congr hev.symm
      exact ca_apply hc_lam hc_arg
    exact (hc1.add hc2).continuousWithinAt
  have hdQ_cont : ContinuousOn dQ_t (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) := by
    intro q hq
    have hv2 := hv_sm q.1 hq.1 q.2 hq.2
    have hlam1 := hlam_sm (v q) (hv_mem q.1 hq.1 q.2 hq.2)
    have hc_v : ContinuousAt v q := hv2.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ v) q := (hv2.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hc_d2v : ContinuousAt (fderiv ℝ (fderiv ℝ v)) q :=
      ((hv2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hc_lam : ContinuousAt (fun q' => lam (v q')) q := hlam1.continuousAt.comp hc_v
    have hc_dlam : ContinuousAt (fun q' => fderiv ℝ lam (v q')) q :=
      ((hlam1.fderiv_right (m := 0) (by norm_num)).continuousAt).comp hc_v
    have hc1 : ContinuousAt (fun q' => fderiv ℝ lam (v q') (fderiv ℝ v q' (0, 1)) (fderiv ℝ v q' (1, 0))) q :=
      ca_apply (ca_apply hc_dlam (ca_apply hc_dv continuousAt_const)) (ca_apply hc_dv continuousAt_const)
    have hc2 : ContinuousAt (fun q' => lam (v q') (fderiv ℝ (fun q'' => fderiv ℝ v q'' (1, 0)) q' (0, 1))) q := by
      have hev : (fun q' => fderiv ℝ (fun q'' => fderiv ℝ v q'' (1, 0)) q' (0, 1)) =ᶠ[𝓝 q]
          fun q' => fderiv ℝ (fderiv ℝ v) q' (0, 1) (1, 0) := by
        have hopen_v : ∀ᶠ q' in 𝓝 q, ContDiffAt ℝ 2 v q' := hv2.eventually (by simp)
        filter_upwards [hopen_v] with q' hq'
        have h2 := ((hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
        rw [(h2.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) q')).fderiv]; simp
      have hc_arg : ContinuousAt (fun q' => fderiv ℝ (fun q'' => fderiv ℝ v q'' (1, 0)) q' (0, 1)) q :=
        (ca_apply (ca_apply hc_d2v continuousAt_const) continuousAt_const).congr hev.symm
      exact ca_apply hc_lam hc_arg
    exact (hc1.add hc2).continuousWithinAt
  -- Rewrite LHS as `∫ s, ∫ t, (dP_s (s, t) - dQ_t (s, t))` and apply Fubini + FTC!
  have hmeas_box : MeasurableSet (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂) := measurableSet_Ioc.prod measurableSet_Ioc
  have hdP_int : IntegrableOn dP_s (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hdP_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hdQ_int : IntegrableOn dQ_t (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hdQ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hdP_ind : Integrable ((Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hmeas_box).2 hdP_int
  have hdQ_ind : Integrable ((Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dQ_t)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hmeas_box).2 hdQ_int
  have hdP_s_int : ∀ s ∈ Set.Icc a₁ a₂, IntervalIntegrable (fun t => dP_s (s, t)) volume b₁ b₂ :=
    fun s hs => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hb]
      exact hdP_cont.comp (f := fun t => (s, t)) (continuous_const.prod_mk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩)
  have hdQ_s_int : ∀ s ∈ Set.Icc a₁ a₂, IntervalIntegrable (fun t => dQ_t (s, t)) volume b₁ b₂ :=
    fun s hs => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hb]
      exact hdQ_cont.comp (f := fun t => (s, t)) (continuous_const.prod_mk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩)
  have hdP_t_int : ∀ t ∈ Set.Icc b₁ b₂, IntervalIntegrable (fun s => dP_s (s, t)) volume a₁ a₂ :=
    fun t ht => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le ha]
      exact hdP_cont.comp (f := fun s => (s, t)) (continuous_id.prod_mk continuous_const).continuousOn fun s hs => ⟨hs, ht⟩)
  have hdQ_t_int : ∀ t ∈ Set.Icc b₁ b₂, IntervalIntegrable (fun s => dQ_t (s, t)) volume a₁ a₂ :=
    fun t ht => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le ha]
      exact hdQ_cont.comp (f := fun s => (s, t)) (continuous_id.prod_mk continuous_const).continuousOn fun s hs => ⟨hs, ht⟩)
  have hQ_eval : ∀ s ∈ Set.Icc a₁ a₂, ∫ t in b₁..b₂, dQ_t (s, t) = Q (s, b₂) - Q (s, b₁) := fun s hs =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le hb] at ht; exact hdQ s hs t ht) (hdQ_s_int s hs)
  have hP_eval : ∀ t ∈ Set.Icc b₁ b₂, ∫ s in a₁..a₂, dP_s (s, t) = P (a₂, t) - P (a₁, t) := fun t ht =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [Set.uIcc_of_le ha] at hs; exact hdP t ht s hs) (hdP_t_int t ht)
  have hP_cont : ContinuousOn P (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) := by
    intro q hq
    have hv2 := hv_sm q.1 hq.1 q.2 hq.2
    have hlam1 := hlam_sm (v q) (hv_mem q.1 hq.1 q.2 hq.2)
    exact (ca_apply (hlam1.continuousAt.comp hv2.continuousAt)
      (ca_apply (hv2.fderiv_right (m := 1) (by norm_num)).continuousAt continuousAt_const)).continuousWithinAt
  have hQ_cont : ContinuousOn Q (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) := by
    intro q hq
    have hv2 := hv_sm q.1 hq.1 q.2 hq.2
    have hlam1 := hlam_sm (v q) (hv_mem q.1 hq.1 q.2 hq.2)
    exact (ca_apply (hlam1.continuousAt.comp hv2.continuousAt)
      (ca_apply (hv2.fderiv_right (m := 1) (by norm_num)).continuousAt continuousAt_const)).continuousWithinAt
  have hFubP : ∫ s in a₁..a₂, ∫ t in b₁..b₂, dP_s (s, t) = ∫ t in b₁..b₂, ∫ s in a₁..a₂, dP_s (s, t) := by
    have hlhs : ∫ s in a₁..a₂, ∫ t in b₁..b₂, dP_s (s, t) =
        ∫ p : ℝ × ℝ, (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s p
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [MeasureTheory.integral_prod _ hdP_ind, intervalIntegral.integral_of_le ha,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Ioc a₁ a₂
      · simp only [Set.indicator_of_mem hs, intervalIntegral.integral_of_le hb,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; funext t; by_cases ht : t ∈ Set.Ioc b₁ b₂ <;> simp [hs, ht]
      · simp only [Set.indicator_of_not_mem hs]
        have h0 : (fun t => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s (s, t)) = fun _ => 0 := by
          funext t; simp [hs]
        rw [h0, MeasureTheory.integral_zero]
    have hrhs : ∫ t in b₁..b₂, ∫ s in a₁..a₂, dP_s (s, t) =
        ∫ p : ℝ × ℝ, (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s p
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [MeasureTheory.integral_prod_symm _ hdP_ind, intervalIntegral.integral_of_le hb,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Set.Ioc b₁ b₂
      · simp only [Set.indicator_of_mem ht, intervalIntegral.integral_of_le ha,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; funext s; by_cases hs : s ∈ Set.Ioc a₁ a₂ <;> simp [hs, ht]
      · simp only [Set.indicator_of_not_mem ht]
        have h0 : (fun s => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s (s, t)) = fun _ => 0 := by
          funext s; simp [ht]
        rw [h0, MeasureTheory.integral_zero]
    exact hlhs.trans hrhs.symm
  have hIntP_outer : IntervalIntegrable (fun s => ∫ t in b₁..b₂, dP_s (s, t)) volume a₁ a₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha, ← MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    have h1 := hdP_ind.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioc a₁ a₂
    · simp only [Set.indicator_of_mem hs, intervalIntegral.integral_of_le hb,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext t; by_cases ht : t ∈ Set.Ioc b₁ b₂ <;> simp [hs, ht]
    · simp only [Set.indicator_of_not_mem hs]
      have h0 : (fun t => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dP_s (s, t)) = fun _ => 0 := by
        funext t; simp [hs]
      rw [h0, MeasureTheory.integral_zero]
  have hIntQ_outer : IntervalIntegrable (fun s => ∫ t in b₁..b₂, dQ_t (s, t)) volume a₁ a₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha, ← MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    have h1 := hdQ_ind.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Ioc a₁ a₂
    · simp only [Set.indicator_of_mem hs, intervalIntegral.integral_of_le hb,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext t; by_cases ht : t ∈ Set.Ioc b₁ b₂ <;> simp [hs, ht]
    · simp only [Set.indicator_of_not_mem hs]
      have h0 : (fun t => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator dQ_t (s, t)) = fun _ => 0 := by
        funext t; simp [hs]
      rw [h0, MeasureTheory.integral_zero]
  have hsplit : ∫ s in a₁..a₂, ∫ t in b₁..b₂,
        om (v (s, t)) (fderiv ℝ v (s, t) (1, 0)) (fderiv ℝ v (s, t) (0, 1)) =
      (∫ s in a₁..a₂, ∫ t in b₁..b₂, dP_s (s, t)) -
      (∫ s in a₁..a₂, ∫ t in b₁..b₂, dQ_t (s, t)) := by
    have hinner : ∀ s ∈ Set.uIcc a₁ a₂,
        ∫ t in b₁..b₂, om (v (s, t)) (fderiv ℝ v (s, t) (1, 0)) (fderiv ℝ v (s, t) (0, 1)) =
        (∫ t in b₁..b₂, dP_s (s, t)) - (∫ t in b₁..b₂, dQ_t (s, t)) := by
      intro s hs
      rw [Set.uIcc_of_le ha] at hs
      have hcon : ∫ t in b₁..b₂, om (v (s, t)) (fderiv ℝ v (s, t) (1, 0)) (fderiv ℝ v (s, t) (0, 1)) =
          ∫ t in b₁..b₂, (dP_s (s, t) - dQ_t (s, t)) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hb] at ht; exact (hdiff_eq (s, t) ⟨hs, ht⟩).symm
      rw [hcon]
      exact intervalIntegral.integral_sub (hdP_s_int s hs) (hdQ_s_int s hs)
    rw [intervalIntegral.integral_congr hinner]
    exact intervalIntegral.integral_sub hIntP_outer hIntQ_outer
  rw [hsplit, hFubP]
  have hterm1 : ∫ t in b₁..b₂, ∫ s in a₁..a₂, dP_s (s, t) =
      (∫ t in b₁..b₂, P (a₂, t)) - (∫ t in b₁..b₂, P (a₁, t)) := by
    rw [intervalIntegral.integral_congr fun t ht => hP_eval t (by rwa [Set.uIcc_of_le hb] at ht)]
    refine intervalIntegral.integral_sub ?_ ?_
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hb]
        exact hP_cont.comp (continuous_const.prod_mk continuous_id).continuousOn fun t ht => ⟨⟨ha, le_rfl⟩, ht⟩)
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hb]
        exact hP_cont.comp (continuous_const.prod_mk continuous_id).continuousOn fun t ht => ⟨⟨le_rfl, ha⟩, ht⟩)
  have hterm2 : ∫ s in a₁..a₂, ∫ t in b₁..b₂, dQ_t (s, t) =
      (∫ s in a₁..a₂, Q (s, b₂)) - (∫ s in a₁..a₂, Q (s, b₁)) := by
    rw [intervalIntegral.integral_congr fun s hs => hQ_eval s (by rwa [Set.uIcc_of_le ha] at hs)]
    refine intervalIntegral.integral_sub ?_ ?_
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le ha]
        exact hQ_cont.comp (continuous_id.prod_mk continuous_const).continuousOn fun s hs => ⟨hs, ⟨hb, le_rfl⟩⟩)
    · exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le ha]
        exact hQ_cont.comp (continuous_id.prod_mk continuous_const).continuousOn fun s hs => ⟨hs, ⟨le_rfl, hb⟩⟩)
  rw [hterm1, hterm2]

omit [FiniteDimensional ℝ E] in
/-- Operator norm bound on the radial Poincaré primitive `prim w v₀ x`:
if `‖w y‖ ≤ B` on the convex open set `W`, then `‖prim w v₀ x‖ ≤ B * ‖x - v₀‖`! -/
lemma norm_prim_le {W : Set E} (hW : Convex ℝ W) {w : E → E →L[ℝ] E →L[ℝ] ℝ}
    (_hw_cont : ContinuousOn w W) {B : ℝ} (_hB : 0 ≤ B) (hBw : ∀ y ∈ W, ‖w y‖ ≤ B)
    {v₀ x : E} (hv₀ : v₀ ∈ W) (hx : x ∈ W) :
    ‖prim w v₀ x‖ ≤ B * ‖x - v₀‖ := by
  unfold prim
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖t • w (v₀ + t • (x - v₀)) (x - v₀)‖ ≤ B * ‖x - v₀‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : v₀ + t • (x - v₀) ∈ W := seg_mem hW hv₀ hx ⟨ht.1.le, ht.2⟩
    rw [norm_smul t _, Real.norm_of_nonneg ht.1.le]
    have h1 : ‖w (v₀ + t • (x - v₀)) (x - v₀)‖ ≤ B * ‖x - v₀‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hBw _ hmem) (norm_nonneg _))
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h1
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [sub_zero] using hle

/-- Annulus Stokes bound in a convex chart ball `W ⊆ (chartAt E p).target`:
if `u : ℂ → X` is `C^∞` on an open neighborhood of `{R₁ ≤ ‖z‖ ≤ R₂}` (`0 < R₁ ≤ R₂`), maps
`{R₁ ≤ ‖z‖ ≤ R₂}` into `(chartAt E p).source` with `chartAt E p (u z) ∈ W` and
`‖chartAt E p (u z) - v₀‖ ≤ ε`, and `‖fderiv (chartAt E p ∘ u) z‖ ≤ M₁` on `‖z‖ = R₁`,
`≤ M₂` on `‖z‖ = R₂`, then
`∫_{R₁ < ‖z‖ < R₂} ω(u z)(∂_s u, ∂_t u) ≤ 2π * B_ω * ε * (M₁ * R₁ + M₂ * R₂)`! -/
theorem symp_integral_annulus_le (p : X) {W : Set E} (hW : Convex ℝ W) (hWo : IsOpen W)
    (hW_sub : W ⊆ (chartAt E p).target) {B_ω : ℝ} (hB_nn : 0 ≤ B_ω)
    (hB_ω : ∀ y ∈ W, ‖Target.form M p y‖ ≤ B_ω) {v₀ : E} (hv₀ : v₀ ∈ W)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    {u : ℂ → X} {U : Set ℂ} (hUo : IsOpen U) (hsubU : {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} ⊆ U)
    (hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U)
    (hu_src : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → u z ∈ (chartAt E p).source)
    (hu_W : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → chartAt E p (u z) ∈ W)
    {ε M₁ M₂ : ℝ} (hε : 0 ≤ ε) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hosc : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → ‖chartAt E p (u z) - v₀‖ ≤ ε)
    (hM₁ : ∀ z : ℂ, ‖z‖ = R₁ → ‖fderiv ℝ (fun w => chartAt E p (u w)) z‖ ≤ M₁)
    (hM₂ : ∀ z : ℂ, ‖z‖ = R₂ → ‖fderiv ℝ (fun w => chartAt E p (u w)) z‖ ≤ M₂) :
    ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ρ * M.symp.omega (u ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Complex.I) ≤
      2 * Real.pi * B_ω * ε * (M₁ * R₁ + M₂ * R₂) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let f : ℂ → E := fun z => chartAt E p (u z)
  let pol : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
  let v : ℝ × ℝ → E := f ∘ pol
  have hf_sm : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → ContDiffAt ℝ 2 f z := by
    intro z hz1 hz2
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u z := hu_sm.contMDiffAt (hUo.mem_nhds (hsubU ⟨hz1, hz2⟩))
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p) (u z) :=
      contMDiffAt_extChartAt' (hu_src z hz1 hz2)
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp z h1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hpol_sm : ContDiff ℝ 2 pol := by
    have h1 : ContDiff ℝ ∞ pol :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
    exact h1.of_le (WithTop.coe_le_coe.2 le_top)
  have hv_sm : ∀ ρ ∈ Set.Icc R₁ R₂, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ 2 v (ρ, θ) := by
    intro ρ hρ θ _
    have hnorm : ‖pol (ρ, θ)‖ = ρ := by
      simp only [pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR₁.le.trans hρ.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hf_sm (pol (ρ, θ)) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).comp (ρ, θ) hpol_sm.contDiffAt
  have hv_W : ∀ ρ ∈ Set.Icc R₁ R₂, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), v (ρ, θ) ∈ W := by
    intro ρ hρ θ _
    have hnorm : ‖pol (ρ, θ)‖ = ρ := by
      simp only [pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR₁.le.trans hρ.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hu_W (pol (ρ, θ)) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)
  have hcl : Closed2 (Target.form M p) W := Target.form_closed M p hW_sub
  let lam : E → E →L[ℝ] ℝ := prim (Target.form M p) v₀
  have hgreen := green_rect hWo
    (fun x hx => prim_smooth hcl hW hWo hv₀ hx)
    (fun x hx u₁ u₂ => prim_d hcl hW hWo hv₀ hx u₁ u₂)
    hR₁₂ (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hv_W hv_sm
  -- Compute `fderiv ℝ pol (ρ, θ)` on `(1, 0)` and `(0, 1)`!
  have hpol_d1 : ∀ ρ θ : ℝ, fderiv ℝ pol (ρ, θ) (1, 0) = Complex.exp ((θ : ℂ) * Complex.I) := by
    intro ρ θ
    have hd : HasDerivAt (fun ρ' : ℝ => pol (ρ', θ)) (Complex.exp ((θ : ℂ) * Complex.I)) ρ := by
      have h1 : HasDerivAt (fun ρ' : ℝ => (ρ' : ℂ)) 1 ρ := Complex.ofRealCLM.hasDerivAt
      simpa [pol] using h1.mul_const (Complex.exp ((θ : ℂ) * Complex.I))
    have h2 : HasDerivAt (fun ρ' : ℝ => pol (ρ', θ)) (fderiv ℝ pol (ρ, θ) (1, 0)) ρ :=
      hpol_sm.contDiffAt.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt ρ
        ((hasDerivAt_id ρ).prod (hasDerivAt_const ρ θ))
    exact h2.unique hd
  have hpol_d2 : ∀ ρ θ : ℝ, fderiv ℝ pol (ρ, θ) (0, 1) = (ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro ρ θ
    have hd : HasDerivAt (fun θ' : ℝ => pol (ρ, θ'))
        ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
      have h1 : HasDerivAt (fun θ' : ℝ => (θ' : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      have h2 := h1.cexp
      have h3 := h2.const_mul (ρ : ℂ)
      refine h3.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun θ' : ℝ => pol (ρ, θ')) (fderiv ℝ pol (ρ, θ) (0, 1)) θ :=
      hpol_sm.contDiffAt.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ ρ).prod (hasDerivAt_id θ))
    exact h2.unique hd
  -- Verify `Target.form M p (v (ρ, θ)) (∂_ρ v) (∂_θ v) = ρ * M.symp.omega (u z) (∂_s u) (∂_t u)`!
  have hintegrand : ∀ ρ ∈ Set.Icc R₁ R₂, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Target.form M p (v (ρ, θ)) (fderiv ℝ v (ρ, θ) (1, 0)) (fderiv ℝ v (ρ, θ) (0, 1)) =
      ρ * M.symp.omega (u (pol (ρ, θ)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) Complex.I) := by
    intro ρ hρ θ _
    set z := pol (ρ, θ)
    have hnorm : ‖z‖ = ρ := by
      simp only [z, pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR₁.le.trans hρ.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz1 : R₁ ≤ ‖z‖ := hnorm ▸ hρ.1
    have hz2 : ‖z‖ ≤ R₂ := hnorm ▸ hρ.2
    have hfd_v : fderiv ℝ v (ρ, θ) = (fderiv ℝ f z).comp (fderiv ℝ pol (ρ, θ)) :=
      ((hf_sm z hz1 hz2).differentiableAt (by norm_num)).hasFDerivAt.comp (ρ, θ)
        (hpol_sm.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
    rw [hfd_v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpol_d1, hpol_d2]
    -- Rotation invariance: `e^{iθ} = cos θ • 1 + sin θ • I`, `i e^{iθ} = (-sin θ) • 1 + cos θ • I`!
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
      rw [Complex.exp_mul_I]; simp [Complex.real_smul]
    have hiexp : (ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
        ρ • ((-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I) := by
      rw [Complex.exp_mul_I]; simp only [Complex.real_smul]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hskew : ∀ a b : E, Target.form M p (f z) a b = -Target.form M p (f z) b a :=
      Target.form_skew M p (hW_sub (hu_W z hz1 hz2))
    have hself : ∀ a : E, Target.form M p (f z) a a = 0 := fun a => by
      have := hskew a a; linarith only [this]
    change Target.form M p (f z) (fderiv ℝ f z (Complex.exp ((θ : ℂ) * Complex.I)))
      (fderiv ℝ f z ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))) = _
    rw [hiexp, hexp]
    set a₁ := fderiv ℝ f z (1 : ℂ)
    set a₂ := fderiv ℝ f z Complex.I
    have harg1 : fderiv ℝ f z (Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I) =
        Real.cos θ • a₁ + Real.sin θ • a₂ := by
      simp only [map_add, _root_.map_smul, a₁, a₂]
    have harg2 : fderiv ℝ f z (ρ • ((-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I)) =
        ρ • ((-Real.sin θ) • a₁ + Real.cos θ • a₂) := by
      simp only [map_add, _root_.map_smul, a₁, a₂]
    have hrot : Target.form M p (f z) (Real.cos θ • a₁ + Real.sin θ • a₂)
        (ρ • ((-Real.sin θ) • a₁ + Real.cos θ • a₂)) =
        ρ * Target.form M p (f z) a₁ a₂ := by
      simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, hself, mul_zero, add_zero, zero_add]
      rw [hskew a₂ a₁]
      linear_combination ρ * Target.form M p (f z) a₁ a₂ * Real.cos_sq_add_sin_sq θ
    rw [harg1, harg2, hrot]
    -- Identify `Target.form M p (f z) (fderiv f z 1) (fderiv f z I)` with `M.symp.omega (u z) (mfderiv u z 1) (mfderiv u z I)`!
    congr 1
    rw [Target.form_apply, Target.chart_form M p (hW_sub (hu_W z hz1 hz2))]
    have hus : u z ∈ (chartAt E p).source := hu_src z hz1 hz2
    have hinv_pt : (chartAt E p).symm (f z) = u z := (chartAt E p).left_inv hus
    have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z :=
      (hu_sm.contMDiffAt (hUo.mem_nhds (hsubU ⟨hz1, hz2⟩))).mdifferentiableAt (by simp)
    have hdc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (u z) :=
      (contMDiffAt_extChartAt' (n := ∞) hus).mdifferentiableAt (by simp)
    have hds : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z) :=
      (contMDiffAt_chart_symm p (by rw [Target.ext_target]; exact hW_sub (hu_W z hz1 hz2))).mdifferentiableAt (by simp)
    have hcomp_id : ∀ w : ℂ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z) (fderiv ℝ f z w) =
        cast (congrArg (TangentSpace 𝓘(ℝ, E)) hinv_pt.symm) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z w) := by
      intro w
      -- `((chartAt E p).symm ∘ f) =ᶠ[𝓝 z] u`!
      have hev : ((chartAt E p).symm ∘ f) =ᶠ[𝓝 z] u := by
        have hopen_pre : u ⁻¹' (chartAt E p).source ∈ 𝓝 z :=
          hdu.continuousAt.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds hus)
        filter_upwards [hopen_pre] with z' hz'
        exact (chartAt E p).left_inv hz'
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E p).symm ∘ f) z =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z) :=
        mfderiv_comp z hds (hdc.comp z hdu)
      have h2 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
      rw [h1, mfderiv_eq_fderiv] at h2
      have h3 := DFunLike.congr_fun h2 w
      simpa [hinv_pt] using h3
    -- Since `TangentSpace 𝓘(ℝ, E) x = E` definitionally, `hcomp_id` is literal equality in `E`!
    have h_eq1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z) a₁ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ) := by
      simpa [a₁] using hcomp_id 1
    have h_eq2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z) a₂ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I := by
      simpa [a₂] using hcomp_id Complex.I
    rw [h_eq1, h_eq2, hinv_pt]
  -- Periodicity in `θ`: `v (ρ, 2π) = v (ρ, 0)` and `∂_ρ v (ρ, 2π) = ∂_ρ v (ρ, 0)`, so the `θ`-boundary terms cancel!
  have hper : ∀ ρ ∈ Set.Icc R₁ R₂,
      lam (v (ρ, 2 * Real.pi)) (fderiv ℝ v (ρ, 2 * Real.pi) (1, 0)) =
      lam (v (ρ, 0)) (fderiv ℝ v (ρ, 0) (1, 0)) := by
    intro ρ hρ
    have hpol2pi : pol (ρ, 2 * Real.pi) = pol (ρ, 0) := by
      simp [pol, Complex.exp_two_pi_mul_I]
    have hnorm : ‖pol (ρ, 0)‖ = ρ := by
      simp [pol, Real.norm_of_nonneg (hR₁.le.trans hρ.1)]
    have hnorm2 : ‖pol (ρ, 2 * Real.pi)‖ = ρ := by rw [hpol2pi, hnorm]
    have hd2pi : fderiv ℝ v (ρ, 2 * Real.pi) (1, 0) = fderiv ℝ v (ρ, 0) (1, 0) := by
      have hfd1 : fderiv ℝ v (ρ, 2 * Real.pi) = (fderiv ℝ f (pol (ρ, 2 * Real.pi))).comp (fderiv ℝ pol (ρ, 2 * Real.pi)) :=
        ((hf_sm _ (by rw [hnorm2]; exact hρ.1) (by rw [hnorm2]; exact hρ.2)).differentiableAt (by norm_num)).hasFDerivAt.comp _
          (hpol_sm.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
      have hfd2 : fderiv ℝ v (ρ, 0) = (fderiv ℝ f (pol (ρ, 0))).comp (fderiv ℝ pol (ρ, 0)) :=
        ((hf_sm _ (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).differentiableAt (by norm_num)).hasFDerivAt.comp _
          (hpol_sm.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
      rw [hfd1, hfd2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hpol_d1, hpol_d1, hpol2pi]
      simp [Complex.exp_two_pi_mul_I]
    simp only [v, Function.comp_apply, hpol2pi]
    rw [hd2pi]
  have hcancel : (∫ ρ in R₁..R₂, lam (v (ρ, 2 * Real.pi)) (fderiv ℝ v (ρ, 2 * Real.pi) (1, 0))) -
      (∫ ρ in R₁..R₂, lam (v (ρ, 0)) (fderiv ℝ v (ρ, 0) (1, 0))) = 0 := by
    rw [intervalIntegral.integral_congr fun ρ hρ => hper ρ (by rwa [Set.uIcc_of_le hR₁₂] at hρ), sub_self]
  -- Rewrite LHS using `hintegrand`, `hgreen`, `hcancel`, then bound the two circle integrals!
  have hlhs : ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ρ * M.symp.omega (u (pol (ρ, θ)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) Complex.I) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₂, θ)) (fderiv ℝ v (R₂, θ) (0, 1))) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₁, θ)) (fderiv ℝ v (R₁, θ) (0, 1))) := by
    have hcon : ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * M.symp.omega (u (pol (ρ, θ)))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) (1 : ℂ))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (pol (ρ, θ)) Complex.I) =
        ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Target.form M p (v (ρ, θ)) (fderiv ℝ v (ρ, θ) (1, 0)) (fderiv ℝ v (ρ, θ) (0, 1)) := by
      refine intervalIntegral.integral_congr fun ρ hρ => intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hR₁₂] at hρ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      exact (hintegrand ρ hρ θ hθ).symm
    rw [hcon, hgreen, hcancel, sub_zero]
  rw [hlhs]
  -- Bound `|∫_0^{2π} lam (v (R, θ)) (∂_θ v)| ≤ 2π * B_ω * ε * (M_R * R)` for `R = R₁` and `R = R₂`!
  have hcircle_bound : ∀ (R M_R : ℝ), R₁ ≤ R → R ≤ R₂ → 0 ≤ M_R →
      (∀ z : ℂ, ‖z‖ = R → ‖fderiv ℝ f z‖ ≤ M_R) →
      |∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R, θ)) (fderiv ℝ v (R, θ) (0, 1))| ≤
        2 * Real.pi * B_ω * ε * (M_R * R) := by
    intro R M_R hR_ge hR_le hMR_nn hMR
    have hR_pos : 0 < R := hR₁.trans_le hR_ge
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖lam (v (R, θ)) (fderiv ℝ v (R, θ) (0, 1))‖ ≤ B_ω * ε * (M_R * R) := by
      intro θ _
      set z := pol (R, θ)
      have hznorm : ‖z‖ = R := by
        simp only [z, pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlam_le : ‖lam (f z)‖ ≤ B_ω * ε :=
        (norm_prim_le hW ((Target.form_smooth M p).continuousOn.mono hW_sub) hB_nn hB_ω hv₀
          (hu_W z (hznorm ▸ hR_ge) (hznorm ▸ hR_le))).trans
          (mul_le_mul_of_nonneg_left (hosc z (hznorm ▸ hR_ge) (hznorm ▸ hR_le)) hB_nn)
      have hfd_v : fderiv ℝ v (R, θ) (0, 1) = fderiv ℝ f z ((R : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) := by
        have h1 : fderiv ℝ v (R, θ) = (fderiv ℝ f z).comp (fderiv ℝ pol (R, θ)) :=
          ((hf_sm z (hznorm ▸ hR_ge) (hznorm ▸ hR_le)).differentiableAt (by norm_num)).hasFDerivAt.comp (R, θ)
            (hpol_sm.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
        rw [h1, ContinuousLinearMap.comp_apply, hpol_d2]
      have hvec_norm : ‖(R : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ = R := by
        simp [Real.norm_of_nonneg hR_pos.le]
      have hdv_le : ‖fderiv ℝ v (R, θ) (0, 1)‖ ≤ M_R * R := by
        rw [hfd_v]
        calc ‖fderiv ℝ f z ((R : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))‖
            ≤ ‖fderiv ℝ f z‖ * ‖(R : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_R * R := by rw [hvec_norm]; exact mul_le_mul_of_nonneg_right (hMR z hznorm) hR_pos.le
      calc ‖lam (v (R, θ)) (fderiv ℝ v (R, θ) (0, 1))‖
          ≤ ‖lam (f z)‖ * ‖fderiv ℝ v (R, θ) (0, 1)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B_ω * ε) * (M_R * R) := mul_le_mul hlam_le hdv_le (norm_nonneg _) (mul_nonneg hB_nn hε)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    linarith only [h1]
  have hb1 := hcircle_bound R₁ M₁ le_rfl hR₁₂ hM₁_nn hM₁
  have hb2 := hcircle_bound R₂ M₂ hR₁₂ le_rfl hM₂_nn hM₂
  have htri := abs_sub (∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₂, θ)) (fderiv ℝ v (R₂, θ) (0, 1)))
    (∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₁, θ)) (fderiv ℝ v (R₁, θ) (0, 1)))
  have hle := le_abs_self ((∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₂, θ)) (fderiv ℝ v (R₂, θ) (0, 1))) -
    (∫ θ in (0 : ℝ)..(2 * Real.pi), lam (v (R₁, θ)) (fderiv ℝ v (R₁, θ) (0, 1))))
  nlinarith only [hle, htri, hb1, hb2]

/-- Straight-line homotopy bound for the difference of `lam` path integrals along two `ε`-close
`C^2` curves `α, β : ℝ → E` in a convex open set `W ⊆ (chartAt E p).target`! -/
theorem pathInt_diff_homotopy_le (p : X) {W : Set E} (hW : Convex ℝ W) (hWo : IsOpen W)
    (_hW_sub : W ⊆ (chartAt E p).target) {lam : E → E →L[ℝ] ℝ}
    (hlam_sm : ∀ x ∈ W, ContDiffAt ℝ 1 lam x)
    (hlam_d : ∀ x ∈ W, ∀ u v : E, fderiv ℝ lam x u v - fderiv ℝ lam x v u = Target.form M p x u v)
    {B_lam B_ω : ℝ} (hBlam_nn : 0 ≤ B_lam) (hBω_nn : 0 ≤ B_ω)
    (hBlam : ∀ x ∈ W, ‖lam x‖ ≤ B_lam) (hBω : ∀ x ∈ W, ‖Target.form M p x‖ ≤ B_ω)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) {α β : ℝ → E}
    (hα_mem : ∀ t ∈ Set.Icc t₁ t₂, α t ∈ W) (hβ_mem : ∀ t ∈ Set.Icc t₁ t₂, β t ∈ W)
    (hα_sm : ∀ t ∈ Set.Icc t₁ t₂, ContDiffAt ℝ 2 α t) (hβ_sm : ∀ t ∈ Set.Icc t₁ t₂, ContDiffAt ℝ 2 β t)
    {ε M_d : ℝ} (_hε : 0 ≤ ε) (hMd_nn : 0 ≤ M_d)
    (hclose : ∀ t ∈ Set.Icc t₁ t₂, ‖β t - α t‖ ≤ ε)
    (hMd_α : ∀ t ∈ Set.Icc t₁ t₂, ‖deriv α t‖ ≤ M_d)
    (hMd_β : ∀ t ∈ Set.Icc t₁ t₂, ‖deriv β t‖ ≤ M_d) :
    |(∫ t in t₁..t₂, lam (β t) (deriv β t)) - (∫ t in t₁..t₂, lam (α t) (deriv α t))| ≤
      (2 * B_lam + B_ω * M_d * (t₂ - t₁)) * ε := by
  let h : ℝ × ℝ → E := fun q => (1 - q.1) • α q.2 + q.1 • β q.2
  have hh_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc t₁ t₂, h (τ, t) ∈ W := fun τ hτ t ht =>
    hW (hα_mem t ht) (hβ_mem t ht) (by linarith only [hτ.2]) hτ.1 (by ring)
  have hh_sm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc t₁ t₂, ContDiffAt ℝ 2 h (τ, t) := by
    intro τ _ t ht
    exact ((contDiffAt_const.sub contDiffAt_fst).smul ((hα_sm t ht).comp (τ, t) contDiffAt_snd)).add
      (contDiffAt_fst.smul ((hβ_sm t ht).comp (τ, t) contDiffAt_snd))
  have hgreen := green_rect hWo hlam_sm hlam_d zero_le_one ht₁₂ hh_mem hh_sm
  have hd1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc t₁ t₂,
      fderiv ℝ h (τ, t) (1, 0) = β t - α t := by
    intro τ hτ t ht
    have h1 : HasDerivAt (fun τ' : ℝ => h (τ', t)) (β t - α t) τ := by
      have ha : HasDerivAt (fun τ' : ℝ => (1 - τ') • α t) ((-1 : ℝ) • α t) τ :=
        (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const (α t)).congr_deriv (by simp)
      have hb : HasDerivAt (fun τ' : ℝ => τ' • β t) ((1 : ℝ) • β t) τ :=
        (hasDerivAt_id τ).smul_const (β t)
      exact (ha.add hb).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have h2 : HasDerivAt (fun τ' : ℝ => h (τ', t)) (fderiv ℝ h (τ, t) (1, 0)) τ := by
      have hc := ((hh_sm τ hτ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prod (hasDerivAt_const τ t))
      exact hc
    exact h2.unique h1
  have hd2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc t₁ t₂,
      fderiv ℝ h (τ, t) (0, 1) = (1 - τ) • deriv α t + τ • deriv β t := by
    intro τ hτ t ht
    have h1 : HasDerivAt (fun t' : ℝ => h (τ, t')) ((1 - τ) • deriv α t + τ • deriv β t) t :=
      (((hα_sm t ht).differentiableAt (by norm_num)).hasDerivAt.const_smul (1 - τ)).add
        (((hβ_sm t ht).differentiableAt (by norm_num)).hasDerivAt.const_smul τ)
    have h2 : HasDerivAt (fun t' : ℝ => h (τ, t')) (fderiv ℝ h (τ, t) (0, 1)) t := by
      have hc := ((hh_sm τ hτ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t τ).prod (hasDerivAt_id t))
      exact hc
    exact h2.unique h1
  have htop : ∫ t in t₁..t₂, lam (h (1, t)) (fderiv ℝ h (1, t) (0, 1)) = ∫ t in t₁..t₂, lam (β t) (deriv β t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le ht₁₂] at ht
      rw [hd2 1 ⟨zero_le_one, le_rfl⟩ t ht]; simp [h]
  have hbot : ∫ t in t₁..t₂, lam (h (0, t)) (fderiv ℝ h (0, t) (0, 1)) = ∫ t in t₁..t₂, lam (α t) (deriv α t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le ht₁₂] at ht
      rw [hd2 0 ⟨le_rfl, zero_le_one⟩ t ht]; simp [h]
  have heq : (∫ t in t₁..t₂, lam (β t) (deriv β t)) - (∫ t in t₁..t₂, lam (α t) (deriv α t)) =
      (∫ τ in (0 : ℝ)..1, ∫ t in t₁..t₂, Target.form M p (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0)) (fderiv ℝ h (τ, t) (0, 1))) +
      ((∫ τ in (0 : ℝ)..1, lam (h (τ, t₂)) (fderiv ℝ h (τ, t₂) (1, 0))) -
       (∫ τ in (0 : ℝ)..1, lam (h (τ, t₁)) (fderiv ℝ h (τ, t₁) (1, 0)))) := by
    rw [← htop, ← hbot, hgreen]; ring
  rw [heq]
  have hside : ∀ t ∈ Set.Icc t₁ t₂, |∫ τ in (0 : ℝ)..1, lam (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0))| ≤ B_lam * ε := by
    intro t ht
    have hpt : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖lam (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0))‖ ≤ B_lam * ε := by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      rw [hd1 τ ⟨hτ.1.le, hτ.2⟩ t ht]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hBlam _ (hh_mem τ ⟨hτ.1.le, hτ.2⟩ t ht)) (hclose t ht) (norm_nonneg _) hBlam_nn)
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbulk : |∫ τ in (0 : ℝ)..1, ∫ t in t₁..t₂,
      Target.form M p (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0)) (fderiv ℝ h (τ, t) (0, 1))| ≤
      B_ω * M_d * (t₂ - t₁) * ε := by
    have houter : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖∫ t in t₁..t₂, Target.form M p (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0)) (fderiv ℝ h (τ, t) (0, 1))‖ ≤
          B_ω * M_d * (t₂ - t₁) * ε := by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hinner : ∀ t ∈ Set.uIoc t₁ t₂,
          ‖Target.form M p (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0)) (fderiv ℝ h (τ, t) (0, 1))‖ ≤ B_ω * ε * M_d := by
        intro t ht
        rw [Set.uIoc_of_le ht₁₂] at ht
        have ht' : t ∈ Set.Icc t₁ t₂ := ⟨ht.1.le, ht.2⟩
        rw [hd1 τ ⟨hτ.1.le, hτ.2⟩ t ht', hd2 τ ⟨hτ.1.le, hτ.2⟩ t ht']
        have hdv : ‖(1 - τ) • deriv α t + τ • deriv β t‖ ≤ M_d := by
          calc ‖(1 - τ) • deriv α t + τ • deriv β t‖
              ≤ ‖(1 - τ) • deriv α t‖ + ‖τ • deriv β t‖ := norm_add_le _ _
            _ = (1 - τ) * ‖deriv α t‖ + τ * ‖deriv β t‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hτ.2]),
                  Real.norm_of_nonneg hτ.1.le]
            _ ≤ (1 - τ) * M_d + τ * M_d := add_le_add
                (mul_le_mul_of_nonneg_left (hMd_α t ht') (by linarith only [hτ.2]))
                (mul_le_mul_of_nonneg_left (hMd_β t ht') hτ.1.le)
            _ = M_d := by ring
        calc ‖Target.form M p (h (τ, t)) (β t - α t) ((1 - τ) • deriv α t + τ • deriv β t)‖
            ≤ ‖Target.form M p (h (τ, t)) (β t - α t)‖ * ‖(1 - τ) • deriv α t + τ • deriv β t‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖Target.form M p (h (τ, t))‖ * ‖β t - α t‖) * M_d :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hdv (norm_nonneg _) (by positivity)
          _ ≤ (B_ω * ε) * M_d := mul_le_mul_of_nonneg_right
              (mul_le_mul (hBω _ (hh_mem τ ⟨hτ.1.le, hτ.2⟩ t ht')) (hclose t ht') (norm_nonneg _) hBω_nn) hMd_nn
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hinner
      rw [abs_of_nonneg (sub_nonneg.2 ht₁₂)] at h1
      linarith only [h1]
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const houter
  have hs1 := hside t₁ ⟨le_rfl, ht₁₂⟩
  have hs2 := hside t₂ ⟨ht₁₂, le_rfl⟩
  have h1 := abs_add_le
    (∫ τ in (0 : ℝ)..1, ∫ t in t₁..t₂, Target.form M p (h (τ, t)) (fderiv ℝ h (τ, t) (1, 0)) (fderiv ℝ h (τ, t) (0, 1)))
    ((∫ τ in (0 : ℝ)..1, lam (h (τ, t₂)) (fderiv ℝ h (τ, t₂) (1, 0))) -
     (∫ τ in (0 : ℝ)..1, lam (h (τ, t₁)) (fderiv ℝ h (τ, t₁) (1, 0))))
  have h2 := abs_sub (∫ τ in (0 : ℝ)..1, lam (h (τ, t₂)) (fderiv ℝ h (τ, t₂) (1, 0)))
    (∫ τ in (0 : ℝ)..1, lam (h (τ, t₁)) (fderiv ℝ h (τ, t₁) (1, 0)))
  linarith only [h1, h2, hbulk, hs1, hs2]

end GreenStokes

/-! ### Section 3: Morse velocity gap away from vertices -/

section MorseGap

/-- Total Morse variation along a rescaled-1 Morse path `ℓ` on `[a, b]` equals
`∑ j, ((ℓ b).val j - (ℓ a).val j)`. -/
lemma morseVariation_interval_eq {n : ℕ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath 1 ℓ) {a b : ℝ} (_hab : a ≤ b) :
    ∫ s in a..b, morseVelocityNorm ℓ s =
      ∑ j : Fin n, ((ℓ b).val j - (ℓ a).val j) := by
  unfold morseVelocityNorm
  have hcont : ∀ j : Fin n, Continuous (fun s : ℝ => AN.FloerSimplex.velocity (ℓ s).val j) := by
    intro j
    unfold AN.FloerSimplex.velocity
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      ((continuous_apply j).comp hℓ.2.2.1.continuous)))
  rw [intervalIntegral.integral_finset_sum fun j _ => (hcont j).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s' => (ℓ s').val j)
      (AN.FloerSimplex.velocity (ℓ s).val j) s := fun s _ => by
    simpa only [one_mul] using hℓ.2.2.2 s j
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont j).intervalIntegrable a b)

/-- A point `p : AN.FloerSimplex n` has `morseVelocityNorm (fun _ => p) 0 = 0` iff `p` is a vertex. -/
lemma eq_vertex_of_velocity_sum_zero {n : ℕ} (p : AN.FloerSimplex n)
    (h0 : ∑ j : Fin n, AN.FloerSimplex.velocity p.val j = 0) :
    ∃ v : Fin (n + 1), p = AN.FloerSimplex.vertex v := by
  have hall : ∀ j : Fin n, AN.FloerSimplex.velocity p.val j = 0 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ AN.FloerSimplex.velocity p.val j := by
      intro j _
      unfold AN.FloerSimplex.velocity
      have ⟨h1, h2⟩ := p.property.2 j
      exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    exact fun j => (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 j (Finset.mem_univ j)
  have h01 : ∀ j : Fin n, p.val j = 0 ∨ p.val j = 1 := by
    intro j
    have hv := hall j
    unfold AN.FloerSimplex.velocity at hv
    have hsin : Real.sin (Real.pi * p.val j) = 0 := (mul_eq_zero.1 hv).resolve_left Real.pi_ne_zero
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hpk : p.val j = (k : ℝ) := by
      have : (k : ℝ) * Real.pi = Real.pi * p.val j := hk
      have h1 : (k : ℝ) = p.val j := mul_right_cancel₀ Real.pi_ne_zero (by linarith only [this])
      exact h1.symm
    have ⟨hge0, hle1⟩ := p.property.2 j
    rw [hpk] at hge0 hle1
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hge0
    have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hle1
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left; simpa using hpk
    · right; simpa using hpk
  -- Count how many coordinates equal `1` (the prefix `0`s then suffix `1`s since `p.val` is monotone!).
  let ones : Finset (Fin n) := Finset.univ.filter fun j => p.val j = 1
  have hcard_le : ones.card ≤ n := by
    calc ones.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  let v : Fin (n + 1) := ⟨ones.card, Nat.lt_succ_of_le hcard_le⟩
  refine ⟨v, Subtype.ext (funext fun j => ?_)⟩
  simp only [AN.FloerSimplex.vertex]
  -- If `p.val j = 1`, then every `i ≥ j` has `p.val i = 1`, so `n - j ≤ ones.card`, i.e., `n ≤ j + v`.
  -- If `p.val j = 0`, then every `i ≤ j` has `p.val i = 0`, so `ones.card ≤ n - 1 - j`, i.e., `j + v < n`.
  rcases h01 j with hj0 | hj1
  · have hsub : ones ⊆ Finset.univ.filter fun i : Fin n => j.val < i.val := by
      intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
      by_contra hle; push_neg at hle
      have hmono : p.val i ≤ p.val j := p.property.1 (Fin.le_def.2 hle)
      have hi1 : p.val i = 1 := (Finset.mem_filter.1 hi).2
      linarith only [hmono, hi1, hj0]
    have hcard_lt : ones.card ≤ n - 1 - j.val := by
      have h1 := Finset.card_le_card hsub
      have h2 : (Finset.univ.filter fun i : Fin n => j.val < i.val).card ≤ n - 1 - j.val := by
        have hbij : (Finset.univ.filter fun i : Fin n => j.val < i.val).card =
            (Finset.Ioo j.val n).card := by
          refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
          · exact Finset.mem_Ioo.2 ⟨(Finset.mem_filter.1 hi).2, i.isLt⟩
          · exact ⟨⟨m, (Finset.mem_Ioo.1 hm).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ioo.1 hm).1⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]
        omega
      exact h1.trans h2
    have hnot : ¬ n ≤ j.val + v.val := by show ¬ n ≤ j.val + ones.card; omega
    rw [if_neg hnot, hj0]
  · have hsup : (Finset.univ.filter fun i : Fin n => j.val ≤ i.val) ⊆ ones := by
      intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
      have hmono : p.val j ≤ p.val i := p.property.1 (Fin.le_def.2 (Finset.mem_filter.1 hi).2)
      have hle1 := (p.property.2 i).2
      linarith only [hmono, hj1, hle1]
    have hcard_ge : n - j.val ≤ ones.card := by
      have h1 := Finset.card_le_card hsup
      have h2 : (Finset.univ.filter fun i : Fin n => j.val ≤ i.val).card = n - j.val := by
        have hbij : (Finset.univ.filter fun i : Fin n => j.val ≤ i.val).card =
            (Finset.Ico j.val n).card := by
          refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
          · exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hi).2, i.isLt⟩
          · exact ⟨⟨m, (Finset.mem_Ico.1 hm).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ico.1 hm).1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      exact h2 ▸ h1
    have hge : n ≤ j.val + v.val := by show n ≤ j.val + ones.card; omega
    rw [if_pos hge, hj1]

/-- Morse velocity gap theorem: for every `ε ∈ (0, 1/4]`, there exists `T_M > 0` such that
for any rescaled-1 Morse path `ℓ` on `[a, b]` with `∫_a^b morseVelocityNorm ℓ ≤ 1/4` and
`a + T_M < b - T_M`, there is a vertex `v : Fin (n + 1)` such that:
1. `∀ s ∈ [a + T_M, b - T_M], ∀ j : Fin n, |(ℓ s).val j - (vertex v).val j| < ε`, and
2. `∫_{a + T_M}^{b - T_M} morseVelocityNorm ℓ ≤ 2 * n * ε`. -/
theorem morse_velocity_gap (n : ℕ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ T_M : ℝ, 0 < T_M ∧
      ∀ {ℓ : ℝ → AN.FloerSimplex n}, IsRescaledMorsePath 1 ℓ →
        ∀ {a b : ℝ}, a + T_M < b - T_M →
        (∫ s in a..b, morseVelocityNorm ℓ s ≤ 1 / 4) →
        ∃ v : Fin (n + 1),
          (∀ s ∈ Set.Icc (a + T_M) (b - T_M), ∀ j : Fin n,
            |(ℓ s).val j - (AN.FloerSimplex.vertex v).val j| < ε) ∧
          ∫ s in (a + T_M)..(b - T_M), morseVelocityNorm ℓ s ≤ 2 * (n : ℝ) * ε := by
  let K : Set (Fin n → ℝ) := AN.floerSimplex n \
    ⋃ v : Fin (n + 1), {q : Fin n → ℝ | ∀ j : Fin n, |q j - (AN.FloerSimplex.vertex v).val j| < ε}
  have hU_open : IsOpen (⋃ v : Fin (n + 1),
      {q : Fin n → ℝ | ∀ j : Fin n, |q j - (AN.FloerSimplex.vertex v).val j| < ε}) := by
    refine isOpen_iUnion fun v => ?_
    have heq : {q : Fin n → ℝ | ∀ j : Fin n, |q j - (AN.FloerSimplex.vertex v).val j| < ε} =
        ⋂ j : Fin n, {q : Fin n → ℝ | |q j - (AN.FloerSimplex.vertex v).val j| < ε} := by
      ext q; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (continuous_abs.comp ((continuous_apply j).sub continuous_const)) continuous_const
  have hK_comp : IsCompact K := (isCompact_floerSimplex n).diff hU_open
  let vel : (Fin n → ℝ) → ℝ := fun q => ∑ j : Fin n, AN.FloerSimplex.velocity q j
  have hvel_cont : Continuous vel := continuous_finset_sum _ fun j _ =>
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_apply j)))
  obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ > 0, ∀ q ∈ K, c₀ ≤ vel q := by
    by_cases hKne : K.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hK_comp.exists_isMinOn hKne hvel_cont.continuousOn
      have hpos : 0 < vel q₀ := by
        have hnn : 0 ≤ vel q₀ := Finset.sum_nonneg fun j _ => by
          unfold AN.FloerSimplex.velocity
          have ⟨h1, h2⟩ := hq₀.1.2 j
          exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
        refine lt_of_le_of_ne hnn fun h0 => ?_
        obtain ⟨v, hv⟩ := eq_vertex_of_velocity_sum_zero ⟨q₀, hq₀.1⟩ h0.symm
        have hmem : q₀ ∈ ⋃ v' : Fin (n + 1), {q : Fin n → ℝ | ∀ j, |q j - (AN.FloerSimplex.vertex v').val j| < ε} := by
          refine Set.mem_iUnion.2 ⟨v, fun j => ?_⟩
          have hq : q₀ j = (AN.FloerSimplex.vertex v).val j := congrFun (congrArg Subtype.val hv) j
          rw [hq, sub_self, abs_zero]; exact hε_pos
        exact hq₀.2 hmem
      exact ⟨vel q₀, hpos, fun q hq => hmin hq⟩
    · exact ⟨1, zero_lt_one, fun q hq => absurd ⟨q, hq⟩ hKne⟩
  let T_M : ℝ := 1 / (2 * c₀)
  have hTM_pos : 0 < T_M := by positivity
  refine ⟨T_M, hTM_pos, fun {ℓ} hℓ {a b} hab hvar => ?_⟩
  have hle_ab : a ≤ b := by linarith only [hab, hTM_pos]
  have hvel_nn : ∀ s : ℝ, 0 ≤ morseVelocityNorm ℓ s := fun s =>
    Finset.sum_nonneg fun j _ => by
      unfold AN.FloerSimplex.velocity
      have ⟨h1, h2⟩ := (ℓ s).property.2 j
      exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  have hvel_cont_s : Continuous (morseVelocityNorm ℓ) :=
    hvel_cont.comp hℓ.2.2.1.continuous
  -- Helper: on any subinterval `[u, w] ⊆ [a, b]` of length `w - u ≥ T_M`, there is `s ∈ [u, w]` with `ℓ s ∉ K`!
  have hex_in : ∀ u w : ℝ, a ≤ u → u + T_M ≤ w → w ≤ b →
      ∃ s ∈ Set.Icc u w, ∃ v : Fin (n + 1), ∀ j : Fin n, |(ℓ s).val j - (AN.FloerSimplex.vertex v).val j| < ε := by
    intro u w hau huw hwb
    by_contra hno
    push_neg at hno
    have hge : ∀ s ∈ Set.Icc u w, c₀ ≤ morseVelocityNorm ℓ s := by
      intro s hs
      refine hc₀ (ℓ s).val ⟨(ℓ s).property, ?_⟩
      intro hmem
      obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hmem
      obtain ⟨j, hj⟩ := hno s hs v
      exact not_lt.2 hj (hv j)
    have hint_ge : c₀ * (w - u) ≤ ∫ s in u..w, morseVelocityNorm ℓ s := by
      have h1 : ∫ _ in u..w, c₀ = c₀ * (w - u) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← h1]
      exact intervalIntegral.integral_mono_on (by linarith only [huw, hTM_pos])
        intervalIntegrable_const (hvel_cont_s.intervalIntegrable u w) hge
    have hint_le : ∫ s in u..w, morseVelocityNorm ℓ s ≤ ∫ s in a..b, morseVelocityNorm ℓ s := by
      have h1 : ∫ s in a..b, morseVelocityNorm ℓ s =
          (∫ s in a..u, morseVelocityNorm ℓ s) + (∫ s in u..w, morseVelocityNorm ℓ s) +
          (∫ s in w..b, morseVelocityNorm ℓ s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hvel_cont_s.intervalIntegrable a u)
            (hvel_cont_s.intervalIntegrable u w),
          intervalIntegral.integral_add_adjacent_intervals (hvel_cont_s.intervalIntegrable a w)
            (hvel_cont_s.intervalIntegrable w b)]
      have hn1 : 0 ≤ ∫ s in a..u, morseVelocityNorm ℓ s :=
        intervalIntegral.integral_nonneg hau fun s _ => hvel_nn s
      have hn2 : 0 ≤ ∫ s in w..b, morseVelocityNorm ℓ s :=
        intervalIntegral.integral_nonneg hwb fun s _ => hvel_nn s
      linarith only [h1, hn1, hn2]
    have hprod : 1 / 2 ≤ c₀ * (w - u) := by
      have hlen : T_M ≤ w - u := by linarith only [huw]
      have hmul : c₀ * T_M ≤ c₀ * (w - u) := mul_le_mul_of_nonneg_left hlen hc₀_pos.le
      have hct : c₀ * T_M = 1 / 2 := by simp only [T_M]; field_simp [hc₀_pos.ne']; ring
      linarith only [hmul, hct]
    linarith only [hprod, hint_ge, hint_le, hvar]
  obtain ⟨s₁, hs₁, v₁, hv₁⟩ := hex_in a (a + T_M) le_rfl le_rfl (by linarith only [hab, hTM_pos])
  obtain ⟨s₂, hs₂, v₂, hv₂⟩ := hex_in (b - T_M) b (by linarith only [hab, hTM_pos]) (by linarith only [hTM_pos]) le_rfl
  -- Monotonicity of each coordinate `s ↦ (ℓ s).val j`.
  have hmono : ∀ j : Fin n, Monotone (fun s : ℝ => (ℓ s).val j) := fun j =>
    monotone_of_deriv_nonneg (fun s => (hℓ.2.2.2 s j).differentiableAt) fun s => by
      rw [(hℓ.2.2.2 s j).deriv, one_mul]
      unfold AN.FloerSimplex.velocity
      have ⟨h1, h2⟩ := (ℓ s).property.2 j
      exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  -- Show `v₁ = v₂` (since `∫_a^b ≤ 1/4 < 1 - 2ε`!).
  have hv_eq : v₁ = v₂ := by
    by_contra hne
    -- For distinct vertices `v₁ ≠ v₂`, there is a coordinate `j` where their values differ by `1`.
    have hex_j : ∃ j : Fin n, |(AN.FloerSimplex.vertex v₂).val j - (AN.FloerSimplex.vertex v₁).val j| = 1 := by
      have hval_ne : v₁.val ≠ v₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · let j : Fin n := ⟨n - v₂.val, by omega⟩
        refine ⟨j, ?_⟩
        simp only [AN.FloerSimplex.vertex, j]
        rw [if_pos (by omega), if_neg (by omega)]; norm_num
      · let j : Fin n := ⟨n - v₁.val, by omega⟩
        refine ⟨j, ?_⟩
        simp only [AN.FloerSimplex.vertex, j]
        rw [if_neg (by omega), if_pos (by omega)]; norm_num
    obtain ⟨j, hj⟩ := hex_j
    have hdiff_le : |(ℓ s₂).val j - (ℓ s₁).val j| ≤ 1 / 4 := by
      have hs12 : s₁ ≤ s₂ := by linarith only [hs₁.2, hs₂.1, hab]
      have hnn : 0 ≤ (ℓ s₂).val j - (ℓ s₁).val j := sub_nonneg.2 (hmono j hs12)
      rw [abs_of_nonneg hnn]
      have h1 : (ℓ s₂).val j - (ℓ s₁).val j ≤ (ℓ b).val j - (ℓ a).val j := by
        have h_a : (ℓ a).val j ≤ (ℓ s₁).val j := hmono j hs₁.1
        have h_b : (ℓ s₂).val j ≤ (ℓ b).val j := hmono j hs₂.2
        linarith only [h_a, h_b]
      have h2 : (ℓ b).val j - (ℓ a).val j ≤ ∑ i : Fin n, ((ℓ b).val i - (ℓ a).val i) :=
        Finset.single_le_sum (fun i _ => sub_nonneg.2 (hmono i hle_ab)) (Finset.mem_univ j)
      rw [morseVariation_interval_eq hℓ hle_ab] at hvar
      linarith only [h1, h2, hvar]
    have htri : |(AN.FloerSimplex.vertex v₂).val j - (AN.FloerSimplex.vertex v₁).val j| ≤
        |(AN.FloerSimplex.vertex v₂).val j - (ℓ s₂).val j| +
        |(ℓ s₂).val j - (ℓ s₁).val j| +
        |(ℓ s₁).val j - (AN.FloerSimplex.vertex v₁).val j| := by
      have : (AN.FloerSimplex.vertex v₂).val j - (AN.FloerSimplex.vertex v₁).val j =
          ((AN.FloerSimplex.vertex v₂).val j - (ℓ s₂).val j) +
          ((ℓ s₂).val j - (ℓ s₁).val j) +
          ((ℓ s₁).val j - (AN.FloerSimplex.vertex v₁).val j) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    have h1 := hv₁ j
    have h2 : |(AN.FloerSimplex.vertex v₂).val j - (ℓ s₂).val j| < ε := by
      rw [abs_sub_comm]; exact hv₂ j
    linarith only [hj, htri, h1, h2, hdiff_le, hε_le]
  subst hv_eq
  refine ⟨v₁, fun s hs j => ?_, ?_⟩
  · have hlo : (ℓ s₁).val j ≤ (ℓ s).val j := hmono j (hs₁.2.trans hs.1)
    have hhi : (ℓ s).val j ≤ (ℓ s₂).val j := hmono j (hs.2.trans hs₂.1)
    have h1 := abs_lt.1 (hv₁ j)
    have h2 := abs_lt.1 (hv₂ j)
    rw [abs_lt]
    constructor <;> linarith only [hlo, hhi, h1.1, h2.2]
  · rw [morseVariation_interval_eq hℓ hab.le]
    calc ∑ j : Fin n, ((ℓ (b - T_M)).val j - (ℓ (a + T_M)).val j)
        ≤ ∑ j : Fin n, (2 * ε) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hlo : (ℓ s₁).val j ≤ (ℓ (a + T_M)).val j := hmono j hs₁.2
          have hhi : (ℓ (b - T_M)).val j ≤ (ℓ s₂).val j := hmono j hs₂.1
          have h1 := abs_lt.1 (hv₁ j)
          have h2 := abs_lt.1 (hv₂ j)
          linarith only [hlo, hhi, h1.1, h2.2]
      _ = 2 * (n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end MorseGap

/-! ### Section 4: Breaking-neck Floer energy bound on long cylinders near a vertex -/

section BreakingNeck

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Uniform simplex-derivative bound for `σ.hamiltonian`: there is `C_Δ ≥ 0` such that along any
rescaled-1 Morse path `ℓ` and smooth curve `u(t, s)` on `[a, b]`,
`|(H(ℓ(b), u(t, b), τ) - H(ℓ(a), u(t, a), τ)) - ∫_a^b d_X H(ℓ(s), u(t, s), τ)(∂_s u) ds| ≤ C_Δ * ∫_a^b morseVelocityNorm ℓ`. -/
theorem ham_time_variation_bound (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ C_Δ : ℝ, 0 ≤ C_Δ ∧
      ∀ (ℓ : ℝ → AN.FloerSimplex n) (hℓ : IsRescaledMorsePath 1 ℓ)
        (u : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hu : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u (Set.Ioo (a - 1) (b + 1)))
        (τ : AN.FloerTime),
        |(σ.hamiltonian (ℓ b) (u b) τ - σ.hamiltonian (ℓ a) (u a) τ) -
          ∫ s in a..b, @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y τ) (u s)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)))| ≤
          C_Δ * ∫ s in a..b, morseVelocityNorm ℓ s := by
  haveI : CompactSpace X := M.compact
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨FH, hFH_sm, hFH_eq⟩ := σ.hamiltonian_smooth
  -- Local bound on `|d_Δ FH|` on each chart ball `K_x ⊆ (chartAt E x).target`, then finite subcover of `X`!
  have hloc : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ B ≥ 0,
      ∀ (p : AN.FloerSimplex n) (x : X), x ∈ U → ∀ (t : ℝ),
        ∀ (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ), IsRescaledMorsePath 1 ℓ → ℓ s = p →
          ∀ (u : ℝ → X), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u s → u s = x →
            ∃ d : ℝ, HasDerivAt (fun s' => FH ((ℓ s').val, u s', t)) d s ∧
              |d - @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t : AN.FloerTime)) x
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)))| ≤
                B * morseVelocityNorm ℓ s := by
    intro x₀
    set φ := extChartAt 𝓘(ℝ, E) x₀
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 (chartAt E x₀).open_target
      (chartAt E x₀ x₀) (mem_chart_target E x₀)
    let K := Metric.closedBall (chartAt E x₀ x₀) (ρ / 2)
    have hK_sub : K ⊆ (chartAt E x₀).target := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub
    have hK_tgt : K ⊆ φ.target := by
      intro a ha
      simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
        modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using hK_sub ha
    let H_chart : (Fin n → ℝ) × E × ℝ → ℝ := fun q => FH (q.1, φ.symm q.2.1, q.2.2)
    let S_dom : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (φ.target ×ˢ Set.univ)
    have hH_sm : ContDiffOn ℝ ∞ H_chart S_dom := contDiffOn_H_chart hFH_sm x₀
    -- Local bound at each `q₀ ∈ floerSimplex n ×ˢ K ×ˢ Icc 0 1` using `hH_sm q₀ _ 1`!
    have hloc_q : ∀ q₀ ∈ AN.floerSimplex n ×ˢ (K ×ˢ Set.Icc (0 : ℝ) 1),
        ∃ V : Set ((Fin n → ℝ) × E × ℝ), IsOpen V ∧ q₀ ∈ V ∧ ∃ B ≥ 0,
          ∀ (p : AN.FloerSimplex n) (x : X) (t' : ℝ),
            x ∈ (chartAt E x₀).source → (p.val, φ x, t') ∈ V →
            ∀ (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ), IsRescaledMorsePath 1 ℓ → ℓ s = p →
            ∀ (u : ℝ → X), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u s → u s = x →
              ∃ d : ℝ, HasDerivAt (fun s' => FH ((ℓ s').val, u s', t')) d s ∧
                |d - @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) x
                  (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)))| ≤
                  B * morseVelocityNorm ℓ s := by
      intro q₀ hq₀
      obtain ⟨u_nb, hu_nhds, ft, hft⟩ := hH_sm q₀ ⟨hq₀.1, hK_tgt hq₀.2.1, trivial⟩ 1 (by simp)
      rw [mem_nhdsWithin] at hu_nhds
      obtain ⟨V₁, hV₁o, hq₀V₁, hV₁u⟩ := hu_nhds
      have hft1_cont : ContinuousWithinAt (fun q => ‖ft q 1‖) u_nb q₀ :=
        continuous_norm.continuousAt.comp_continuousWithinAt
          ((hft.cont 1 (by simp)) q₀ (hV₁u ⟨hq₀V₁, Or.inl rfl⟩))
      have hlt_nhds : {q | ‖ft q 1‖ < ‖ft q₀ 1‖ + 1} ∈ 𝓝[u_nb] q₀ :=
        hft1_cont (isOpen_Iio.mem_nhds (lt_add_one _))
      rw [mem_nhdsWithin] at hlt_nhds
      obtain ⟨V₂, hV₂o, hq₀V₂, hV₂u⟩ := hlt_nhds
      refine ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hq₀V₁, hq₀V₂⟩, ‖ft q₀ 1‖ + 1, by positivity,
        fun p x t' hx_src hqV ℓ s hℓ hℓs u hu hus => ?_⟩
      have hat : φ x ∈ φ.target := by
        simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
          modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using (chartAt E x₀).map_source hx_src
      have hmem_u : (p.val, φ x, t') ∈ u_nb := hV₁u ⟨hqV.1, Or.inr ⟨p.property, hat, trivial⟩⟩
      have hft_le : ‖ft (p.val, φ x, t') 1‖ ≤ ‖ft q₀ 1‖ + 1 := (hV₂u ⟨hqV.2, hmem_u⟩).le
      have hfd_within := hft.hasFDerivWithinAt (by simp) hmem_u
      let γ : ℝ → (Fin n → ℝ) × E × ℝ := fun s' => ((ℓ s').val, φ (u s'), t')
      have hℓ_deriv : HasDerivAt (fun s' => (ℓ s').val) (fun j => AN.FloerSimplex.velocity p.val j) s := by
        rw [hasDerivAt_pi]; intro j; simpa only [one_mul, hℓs] using hℓ.2.2.2 s j
      have hφu_sm : ContDiffAt ℝ ∞ (fun s' => φ (u s')) s := by
        have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (u s) := contMDiffAt_extChartAt' (hus.symm ▸ hx_src)
        exact contMDiffAt_iff_contDiffAt.1 (h1.comp s hu)
      have hφu_deriv : HasDerivAt (fun s' => φ (u s')) (deriv (fun s' => φ (u s')) s) s :=
        (hφu_sm.differentiableAt (by simp)).hasDerivAt
      have hγ_deriv : HasDerivAt γ (fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, 0) s :=
        hℓ_deriv.prod (hφu_deriv.prod (hasDerivAt_const s t'))
      have hγ_maps : ∀ᶠ s' in 𝓝 s, γ s' ∈ u_nb := by
        have h1 : ∀ᶠ s' in 𝓝 s, u s' ∈ (chartAt E x₀).source :=
          hu.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds (hus ▸ hx_src))
        have h2 : ∀ᶠ s' in 𝓝 s, γ s' ∈ V₁ :=
          hγ_deriv.continuousAt.preimage_mem_nhds (hV₁o.mem_nhds (by simpa only [γ, hℓs, hus] using hqV.1))
        filter_upwards [h1, h2] with s' hs' hV'
        refine hV₁u ⟨hV', Or.inr ⟨(ℓ s').property, ?_, trivial⟩⟩
        simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
          modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using (chartAt E x₀).map_source hs'
      have hcomp_deriv : HasDerivAt (H_chart ∘ γ)
          ((ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, 0))) s := by
        have h1 : HasFDerivWithinAt H_chart
            ((continuousMultilinearCurryFin1 ℝ ((Fin n → ℝ) × E × ℝ) ℝ) (ft (p.val, φ x, t') 1)) u_nb (γ s) := by
          simpa only [γ, hℓs, hus] using hfd_within
        have h2 := (h1.comp_hasDerivWithinAt s (hγ_deriv.hasDerivWithinAt (s := {s' | γ s' ∈ u_nb}))
          (fun _ h => h)).hasDerivAt hγ_maps
        simpa only [ContinuousLinearMap.comp_apply, continuousMultilinearCurryFin1_apply] using h2
      have hcomp_eq : (fun s' => FH ((ℓ s').val, u s', t')) =ᶠ[𝓝 s] H_chart ∘ γ := by
        have hu_open : ∀ᶠ s' in 𝓝 s, u s' ∈ (chartAt E x₀).source :=
          hu.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds (hus ▸ hx_src))
        filter_upwards [hu_open] with s' hs'
        show FH ((ℓ s').val, u s', t') = FH ((ℓ s').val, φ.symm (φ (u s')), t')
        rw [φ.left_inv (by rw [extChartAt_source]; exact hs')]
      refine ⟨_, hcomp_deriv.congr_of_eventuallyEq hcomp_eq, ?_⟩
      let L : ((Fin n → ℝ) × E × ℝ) →L[ℝ] ℝ :=
        (continuousMultilinearCurryFin1 ℝ ((Fin n → ℝ) × E × ℝ) ℝ) (ft (p.val, φ x, t') 1)
      have hsplit_vec : ((fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, (0 : ℝ)) :
            (Fin n → ℝ) × E × ℝ) =
          (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ)) +
          ((0 : Fin n → ℝ), deriv (fun s' => φ (u s')) s, (0 : ℝ)) := by ext <;> simp
      have hL_val : (ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, 0)) =
          L (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ)) +
          L ((0 : Fin n → ℝ), deriv (fun s' => φ (u s')) s, (0 : ℝ)) := by
        have h1 : (ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, 0)) =
            L (fun j => AN.FloerSimplex.velocity p.val j, deriv (fun s' => φ (u s')) s, 0) :=
          (continuousMultilinearCurryFin1_apply (ft (p.val, φ x, t') 1) _).symm
        rw [h1, hsplit_vec, map_add]
      have hsecond : L ((0 : Fin n → ℝ), deriv (fun s' => φ (u s')) s, (0 : ℝ)) =
          @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) x
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ))) := by
        let ι : E → (Fin n → ℝ) × E × ℝ := fun a' => (p.val, a', t')
        have hι_deriv : HasFDerivAt ι ((0 : E →L[ℝ] Fin n → ℝ).prod
            ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) (φ x) :=
          (hasFDerivAt_const p.val (φ x)).prod ((hasFDerivAt_id (φ x)).prod (hasFDerivAt_const t' (φ x)))
        have hopen_sl : IsOpen (φ.target ∩ ι ⁻¹' V₁) :=
          (isOpen_extChartAt_target x₀).inter (hV₁o.preimage (continuous_const.prod_mk (continuous_id.prod_mk continuous_const)))
        have hslice : HasFDerivAt (H_chart ∘ ι)
            (L.comp ((0 : E →L[ℝ] Fin n → ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)))) (φ x) :=
          (hfd_within.comp (φ x) (hι_deriv.hasFDerivWithinAt (s := φ.target ∩ ι ⁻¹' V₁))
            fun a' ⟨ha'1, ha'2⟩ => hV₁u ⟨ha'2, Or.inr ⟨p.property, ha'1, trivial⟩⟩).hasFDerivAt (hopen_sl.mem_nhds ⟨hat, hqV.1⟩)
        have hfun_eq : (H_chart ∘ ι) =ᶠ[𝓝 (φ x)] (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) ∘ φ.symm := by
          filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hat] with a' _
          exact hFH_eq p (φ.symm a') t'
        have hH_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) x := by
          have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => FH (p.val, y, t')) x :=
            (hFH_sm.comp_contMDiff (ContMDiff.prod_mk contMDiff_const (ContMDiff.prod_mk contMDiff_id contMDiff_const))
              (fun y => ⟨p.property, trivial⟩)) x
          exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hFH_eq p y t').symm)).mdifferentiableAt (by simp)
        have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) :=
          (contMDiffAt_chart_symm x₀ hat).mdifferentiableAt (by simp)
        have hphi_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
          (contMDiffAt_extChartAt' (n := ∞) hx_src).mdifferentiableAt (by simp)
        have hchain1 : fderiv ℝ (H_chart ∘ ι) (φ x) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) x).comp
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)) := by
          rw [hfun_eq.fderiv_eq, ← mfderiv_eq_fderiv]
          have hinv : φ.symm (φ x) = x := φ.left_inv (by rw [extChartAt_source]; exact hx_src)
          have hc := mfderiv_comp (φ x) (hinv.symm ▸ hH_md) hsymm_md
          rw [hinv] at hc; exact hc
        have hderiv_φu : deriv (fun s' => φ (u s')) s =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)) := by
          have h1 := DFunLike.congr_fun (mfderiv_comp s (hus.symm ▸ hphi_md) (hu.mdifferentiableAt (by simp))) (1 : ℝ)
          rw [mfderiv_eq_fderiv] at h1
          change fderiv ℝ (fun s' => φ (u s')) s (1 : ℝ) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)) at h1
          rw [fderiv_deriv, hus] at h1
          exact h1
        have hinv_d : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ))) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ) :=
          (chartEquiv 𝓘(ℝ, E) x₀ (by rw [extChartAt_source]; exact hx_src)).symm_apply_apply
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ))
        have heval := DFunLike.congr_fun (hslice.fderiv.symm.trans hchain1) (deriv (fun s' => φ (u s')) s)
        change L ((0 : Fin n → ℝ), deriv (fun s' => φ (u s')) s, (0 : ℝ)) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian p y (t' : AN.FloerTime)) x
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) (deriv (fun s' => φ (u s')) s)) at heval
        have hinv_d' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) (deriv (fun s' => φ (u s')) s) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ) := by
          rw [hderiv_φu]; exact hinv_d
        rw [hinv_d'] at heval
        exact heval
      rw [hL_val, hsecond, add_sub_cancel_right]
      have hvel_nn : ∀ j : Fin n, 0 ≤ AN.FloerSimplex.velocity p.val j := fun j => by
        unfold AN.FloerSimplex.velocity
        have ⟨h1, h2⟩ := p.property.2 j
        exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
      have hnorm_v : ‖((fun j => AN.FloerSimplex.velocity p.val j), (0 : E), (0 : ℝ))‖ ≤ morseVelocityNorm ℓ s := by
        rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_self, max_eq_left (norm_nonneg _)]
        rw [pi_norm_le_iff_of_nonneg (by unfold morseVelocityNorm; rw [hℓs]; exact Finset.sum_nonneg fun j _ => hvel_nn j)]
        intro j
        rw [Real.norm_of_nonneg (hvel_nn j)]
        unfold morseVelocityNorm; rw [hℓs]
        exact Finset.single_le_sum (fun i _ => hvel_nn i) (Finset.mem_univ j)
      have hLv_eq : L (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ)) =
          (ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ))) :=
        continuousMultilinearCurryFin1_apply (ft (p.val, φ x, t') 1) _
      rw [hLv_eq]
      calc |(ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ)))|
          = ‖(ft (p.val, φ x, t') 1) (fun _ => (fun j => AN.FloerSimplex.velocity p.val j, (0 : E), (0 : ℝ)))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖ft (p.val, φ x, t') 1‖ * ∏ _i : Fin 1, ‖((fun j => AN.FloerSimplex.velocity p.val j), (0 : E), (0 : ℝ))‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖ft (p.val, φ x, t') 1‖ * ‖((fun j => AN.FloerSimplex.velocity p.val j), (0 : E), (0 : ℝ))‖ := by simp
        _ ≤ (‖ft q₀ 1‖ + 1) * morseVelocityNorm ℓ s :=
            mul_le_mul hft_le hnorm_v (norm_nonneg _) (by positivity)
    let S_comp : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (K ×ˢ Set.Icc (0 : ℝ) 1)
    have hS_comp : IsCompact S_comp :=
      (isCompact_floerSimplex n).prod ((isCompact_closedBall (chartAt E x₀ x₀) (ρ / 2)).prod isCompact_Icc)
    choose V hVo hqV Bq hBq_nn hBq using fun q : S_comp => hloc_q q.1 q.2
    obtain ⟨t_q, ht_q⟩ := hS_comp.elim_finite_subcover V hVo fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, hqV ⟨q, hq⟩⟩
    let B : ℝ := ∑ q ∈ t_q, Bq q
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun q _ => hBq_nn q
    let U : Set X := (chartAt E x₀).source ∩ (chartAt E x₀) ⁻¹' Metric.ball (chartAt E x₀ x₀) (ρ / 2)
    refine ⟨U, (chartAt E x₀).isOpen_inter_preimage isOpen_ball,
      ⟨mem_chart_source E x₀, Metric.mem_ball_self (half_pos hρ)⟩, B, hB_nn,
      fun p x hx t ℓ s hℓ hℓs u hu hus => ?_⟩
    obtain ⟨t', ht'_mem, ht'_eq⟩ : ∃ t' ∈ Set.Icc (0 : ℝ) 1, (t' : AN.FloerTime) = (t : AN.FloerTime) := by
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨Int.floor t, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩
    have ha_mem : φ x ∈ K := Metric.ball_subset_closedBall hx.2
    obtain ⟨q, hqt, hqmem⟩ := Set.mem_iUnion₂.1 (ht_q (show (p.val, φ x, t') ∈ S_comp from ⟨p.property, ha_mem, ht'_mem⟩))
    obtain ⟨d, hd, hbd⟩ := hBq q p x t' hx.1 hqmem ℓ s hℓ hℓs u hu hus
    have hFH_shift : (fun s' => FH ((ℓ s').val, u s', t)) = fun s' => FH ((ℓ s').val, u s', t') :=
      funext fun s' => by rw [hFH_eq (ℓ s') (u s') t, hFH_eq (ℓ s') (u s') t', ht'_eq]
    refine ⟨d, hFH_shift ▸ hd, ?_⟩
    rw [← ht'_eq]
    have hvel_nn : 0 ≤ morseVelocityNorm ℓ s := Finset.sum_nonneg fun j _ => by
      unfold AN.FloerSimplex.velocity
      have ⟨h1, h2⟩ := (ℓ s).property.2 j
      exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    exact hbd.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun z _ => hBq_nn z) hqt) hvel_nn)
  choose U hUo hxU B hB_nn hB using hloc
  obtain ⟨t_cov, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  let C_Δ : ℝ := ∑ x₀ ∈ t_cov, B x₀
  have hCΔ_nn : 0 ≤ C_Δ := Finset.sum_nonneg fun x₀ _ => hB_nn x₀
  refine ⟨C_Δ, hCΔ_nn, fun ℓ hℓ u {a b} hab hu τ => ?_⟩
  obtain ⟨t, ht_eq⟩ := QuotientAddGroup.mk_surjective τ
  subst ht_eq
  -- For every `s ∈ [a, b]`, `f(s) := FH ((ℓ s).val, u s, t)` has derivative `d(s)` with `|d(s) - g(s)| ≤ C_Δ * morseVelocityNorm ℓ s`!
  let f : ℝ → ℝ := fun s => FH ((ℓ s).val, u s, t)
  let g : ℝ → ℝ := fun s => @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s) y (t : AN.FloerTime)) (u s)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)))
  have hf_diff : ∀ s ∈ Set.Icc a b, ∃ d : ℝ, HasDerivAt f d s ∧ |d - g s| ≤ C_Δ * morseVelocityNorm ℓ s := by
    intro s hs
    obtain ⟨x₀, hx₀t, hux₀⟩ := Set.mem_iUnion₂.1 (ht_cov (Set.mem_univ (u s)))
    have hu_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u s :=
      hu.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    obtain ⟨d, hd, hbd⟩ := hB x₀ (ℓ s) (u s) hux₀ t ℓ s hℓ rfl u hu_at rfl
    have hB_le : B x₀ ≤ C_Δ := Finset.single_le_sum (fun y _ => hB_nn y) hx₀t
    have hvel_nn : 0 ≤ morseVelocityNorm ℓ s := Finset.sum_nonneg fun j _ => by
      unfold AN.FloerSimplex.velocity
      have ⟨h1, h2⟩ := (ℓ s).property.2 j
      exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    exact ⟨d, hd, hbd.trans (mul_le_mul_of_nonneg_right hB_le hvel_nn)⟩
  -- Note `f` is `C^∞` on `(a - 1, b + 1)`, so `deriv f` is continuous on `[a, b]`!
  have hf_sm : ContDiffOn ℝ ∞ f (Set.Ioo (a - 1) (b + 1)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f (Set.Ioo (a - 1) (b + 1)) :=
      hFH_sm.comp ((contMDiffOn_iff_contDiffOn.2 (hℓ.2.2.1.contDiffOn.of_le le_top)).prod_mk
        (hu.prod_mk contMDiffOn_const)) (fun s _ => ⟨(ℓ s).property, trivial⟩)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hdf_cont : ContinuousOn (deriv f) (Set.Icc a b) := by
    intro s hs
    have hsm : ContDiffAt ℝ ∞ f s := hf_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    have h1 : ContinuousAt (fun s' => fderiv ℝ f s' (1 : ℝ)) s :=
      ca_apply ((hsm.fderiv_right (m := 0) (by simp)).continuousAt) continuousAt_const
    simpa only [fderiv_deriv] using h1.continuousWithinAt
  -- `g` is also continuous on `[a, b]` (using local `ft` at `((ℓ s).val, φ (u s), t)`!).
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro s hs
    have hu_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u s :=
      hu.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    set x₀ := u s
    set φ := extChartAt 𝓘(ℝ, E) x₀
    let H_chart : (Fin n → ℝ) × E × ℝ → ℝ := fun q => FH (q.1, φ.symm q.2.1, q.2.2)
    let S_dom : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (φ.target ×ˢ Set.univ)
    have hH_sm : ContDiffOn ℝ ∞ H_chart S_dom := contDiffOn_H_chart hFH_sm x₀
    have hφx₀ : φ x₀ ∈ φ.target := by
      simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
        modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using mem_chart_target E x₀
    obtain ⟨u_nb, hu_nhds, ft, hft⟩ := hH_sm ((ℓ s).val, φ x₀, t) ⟨(ℓ s).property, hφx₀, trivial⟩ 1 (by simp)
    rw [mem_nhdsWithin] at hu_nhds
    obtain ⟨V₁, hV₁o, hqV₁, hV₁u⟩ := hu_nhds
    have hφu_sm : ContDiffAt ℝ ∞ (fun s' => φ (u s')) s :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp s hu_at)
    have hmap_cont : ContinuousAt (fun s' => ((ℓ s').val, φ (u s'), t)) s :=
      hℓ.2.2.1.continuous.continuousAt.prod (hφu_sm.continuousAt.prod continuousAt_const)
    have hopen_src : ∀ᶠ s' in 𝓝 s, (u s' ∈ (chartAt E x₀).source ∧ s' ∈ Set.Ioo (a - 1) (b + 1)) ∧
        ((ℓ s').val, φ (u s'), t) ∈ V₁ :=
      Filter.inter_mem
        (Filter.inter_mem
          (hu_at.continuousAt.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)))
          (isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1], by linarith only [hs.2]⟩))
        (hmap_cont.preimage_mem_nhds (hV₁o.mem_nhds hqV₁))
    have hev : g =ᶠ[𝓝 s] fun s' => (ft ((ℓ s').val, φ (u s'), t) 1) (fun _ => ((0 : Fin n → ℝ), deriv (fun r => φ (u r)) s', (0 : ℝ))) := by
      filter_upwards [hopen_src] with s' ⟨⟨hs'_src, hs'_ioo⟩, hs'_V₁⟩
      have hat : φ (u s') ∈ φ.target := by
        simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
          modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using (chartAt E x₀).map_source hs'_src
      have hfd_w := hft.hasFDerivWithinAt (by simp) (hV₁u ⟨hs'_V₁, Or.inr ⟨(ℓ s').property, hat, trivial⟩⟩)
      let ι : E → (Fin n → ℝ) × E × ℝ := fun a' => ((ℓ s').val, a', t)
      have hι_d : HasFDerivAt ι ((0 : E →L[ℝ] Fin n → ℝ).prod
          ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) (φ (u s')) :=
        (hasFDerivAt_const _ _).prod ((hasFDerivAt_id _).prod (hasFDerivAt_const _ _))
      have hopen_sl : IsOpen (φ.target ∩ ι ⁻¹' V₁) :=
        (isOpen_extChartAt_target x₀).inter (hV₁o.preimage (continuous_const.prod_mk (continuous_id.prod_mk continuous_const)))
      have hslice : HasFDerivAt (H_chart ∘ ι)
          (((continuousMultilinearCurryFin1 ℝ ((Fin n → ℝ) × E × ℝ) ℝ) (ft ((ℓ s').val, φ (u s'), t) 1)).comp
            ((0 : E →L[ℝ] Fin n → ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)))) (φ (u s')) :=
        (hfd_w.comp (φ (u s')) (hι_d.hasFDerivWithinAt (s := φ.target ∩ ι ⁻¹' V₁))
          fun a' ⟨ha'1, ha'2⟩ => hV₁u ⟨ha'2, Or.inr ⟨(ℓ s').property, ha'1, trivial⟩⟩).hasFDerivAt (hopen_sl.mem_nhds ⟨hat, hs'_V₁⟩)
      have hfun_eq : (H_chart ∘ ι) =ᶠ[𝓝 (φ (u s'))] (fun y => σ.hamiltonian (ℓ s') y (t : AN.FloerTime)) ∘ φ.symm := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hat] with a' _
        exact hFH_eq (ℓ s') (φ.symm a') t
      have hu_s' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u s' := hu.contMDiffAt (isOpen_Ioo.mem_nhds hs'_ioo)
      have hH_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s') y (t : AN.FloerTime)) (u s') :=
        ((hFH_sm.comp_contMDiff (ContMDiff.prod_mk contMDiff_const (ContMDiff.prod_mk contMDiff_id contMDiff_const))
          (fun y => ⟨(ℓ s').property, trivial⟩)) (u s') |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => (hFH_eq (ℓ s') y t).symm)).mdifferentiableAt (by simp)
      have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (u s')) :=
        (contMDiffAt_chart_symm x₀ hat).mdifferentiableAt (by simp)
      have hphi_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u s') :=
        (contMDiffAt_extChartAt' (n := ∞) hs'_src).mdifferentiableAt (by simp)
      have hinv : φ.symm (φ (u s')) = u s' := φ.left_inv (by rw [extChartAt_source]; exact hs'_src)
      have hchain1 : fderiv ℝ (H_chart ∘ ι) (φ (u s')) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s') y (t : AN.FloerTime)) (u s')).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (u s'))) := by
        rw [hfun_eq.fderiv_eq, ← mfderiv_eq_fderiv]
        have hc := mfderiv_comp (φ (u s')) (hinv.symm ▸ hH_md) hsymm_md
        rw [hinv] at hc; exact hc
      have hderiv_φu : deriv (fun r => φ (u r)) s' =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u s') (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ)) := by
        have h1 := DFunLike.congr_fun (mfderiv_comp s' hphi_md (hu_s'.mdifferentiableAt (by simp))) (1 : ℝ)
        rw [mfderiv_eq_fderiv] at h1
        change fderiv ℝ (fun r => φ (u r)) s' (1 : ℝ) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u s') (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ)) at h1
        rw [fderiv_deriv] at h1
        exact h1
      have hinv_d : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (u s'))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u s') (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ))) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ) :=
        (chartEquiv 𝓘(ℝ, E) x₀ (by rw [extChartAt_source]; exact hs'_src)).symm_apply_apply
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ))
      have heval := DFunLike.congr_fun (hslice.fderiv.symm.trans hchain1) (deriv (fun r => φ (u r)) s')
      change (ft ((ℓ s').val, φ (u s'), t) 1) (fun _ => ((0 : Fin n → ℝ), deriv (fun r => φ (u r)) s', (0 : ℝ))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ.hamiltonian (ℓ s') y (t : AN.FloerTime)) (u s')
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (u s')) (deriv (fun r => φ (u r)) s')) at heval
      have hinv_d' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ (u s')) (deriv (fun r => φ (u r)) s') =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s' (1 : ℝ) := by
        rw [hderiv_φu]; exact hinv_d
      rw [hinv_d'] at heval
      exact heval.symm
    have hcont_rhs : ContinuousAt (fun s' => (ft ((ℓ s').val, φ (u s'), t) 1)
        (fun _ => ((0 : Fin n → ℝ), deriv (fun r => φ (u r)) s', (0 : ℝ)))) s := by
      have hft1 : ContinuousAt (fun s' => ft ((ℓ s').val, φ (u s'), t) 1) s := by
        have h1 := (hft.cont 1 (by simp)).continuousWithinAt (hV₁u ⟨hqV₁, Or.inl rfl⟩)
        have hmem_ev : ∀ᶠ s' in 𝓝 s, ((ℓ s').val, φ (u s'), t) ∈ u_nb := by
          filter_upwards [hopen_src] with s' ⟨⟨hs'_src, _⟩, hs'_V₁⟩
          refine hV₁u ⟨hs'_V₁, Or.inr ⟨(ℓ s').property, ?_, trivial⟩⟩
          simpa only [φ, extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq,
            modelWithCornersSelf_coe, Set.range_id, Set.inter_univ] using (chartAt E x₀).map_source hs'_src
        exact h1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmap_cont.tendsto hmem_ev)
      have hd_cont : ContinuousAt (fun s' => deriv (fun r => φ (u r)) s') s :=
        ca_apply ((hφu_sm.fderiv_right (m := 0) (by simp)).continuousAt) continuousAt_const
      exact ContinuousEval.continuous_eval.continuousAt.comp
        (hft1.prod (continuousAt_pi.2 fun _ => continuousAt_const.prod (hd_cont.prod continuousAt_const)))
    exact (hcont_rhs.congr hev.symm).continuousWithinAt
  have hftc : f b - f a = ∫ s in a..b, deriv f s := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab]))
    rw [Set.uIcc_of_le hab] at hs
    obtain ⟨d, hd, _⟩ := hf_diff s hs
    rwa [hd.deriv]
  have hfb : f b = σ.hamiltonian (ℓ b) (u b) (t : AN.FloerTime) := hFH_eq (ℓ b) (u b) t
  have hfa : f a = σ.hamiltonian (ℓ a) (u a) (t : AN.FloerTime) := hFH_eq (ℓ a) (u a) t
  rw [← hfb, ← hfa, hftc, ← intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab]))
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab]))]
  have hvel_cont : Continuous (fun s => C_Δ * morseVelocityNorm ℓ s) :=
    continuous_const.mul (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_apply j).comp hℓ.2.2.1.continuous))))
  have hsub_int : IntervalIntegrable (fun s => deriv f s - g s) MeasureTheory.volume a b :=
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])).sub
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab]))
  have hvel_int : IntervalIntegrable (fun s => C_Δ * morseVelocityNorm ℓ s) MeasureTheory.volume a b :=
    hvel_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_const_mul, abs_le]
  constructor
  · rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hab hvel_int.neg hsub_int fun s hs => ?_
    obtain ⟨d, hd, hbd⟩ := hf_diff s hs
    rw [← hd.deriv] at hbd
    linarith only [(abs_le.1 hbd).1]
  · refine intervalIntegral.integral_mono_on hab hsub_int hvel_int fun s hs => ?_
    obtain ⟨d, hd, hbd⟩ := hf_diff s hs
    rw [← hd.deriv] at hbd
    exact (abs_le.1 hbd).2

end BreakingNeck

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes
end