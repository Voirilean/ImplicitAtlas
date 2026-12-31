import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.TubeStokes

/-!
# Breaking-cylinder long-neck orbit approximation and main assembly (`Basic.lean`)

Proves Part 1 of `BreakingNeckProp` (long small-energy neck stays uniformly close to a single
`UncappedOrbit σ v`) by contradiction via:
- `small_energy_slice_close` + `connected_single_orbit` (locks every slice in `(a+2, b-2)` into a
  single orbit's `r₀`-tube),
- finite-orbit pigeonhole (`exists_finite_uncappedOrbits`),
- `MeanValueProp` + Cantor diagonalization with `CompactnessProp` to extract a finite-energy
  whole-line autonomous Floer limit `v_*` in the `r_tube`-tube of `γ₀`,
- `halfLine_asymptotic_pos` / `halfLine_asymptotic_neg` + `TubeStokes.wholeLine_in_tube_eq_orbit`
  forcing `v_* (t, s) = γ₀.angleLoop t` everywhere, contradicting separation at `s = 0`.

Assembles `Basic.proved : TrajCompactLocalBreakingNeckStep`.
-/

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 8000000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.SliceClose
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.TubeStokes

section Assembly

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Every open neighborhood `N ⊇ diagonal X` of a compact metric space contains a metric
entourage `{(x, y) | dist x y < ε}`. -/
private theorem exists_metric_entourage
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    [CompactSpace X]
    {N : Set (X × X)} (hN_open : IsOpen N) (hdiag : Set.diagonal X ⊆ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, @dist X d.toDist x y < ε → (x, y) ∈ N := by
  cases hd
  letI : MetricSpace X := d
  by_cases hne : Nᶜ.Nonempty
  · have hcomp_Nc : IsCompact Nᶜ := hN_open.isClosed_compl.isCompact
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp_Nc.exists_isMinOn hne continuous_dist.continuousOn
    have hp₀_pos : 0 < dist p₀.1 p₀.2 := by
      rw [dist_pos]
      intro heq
      have hmem : p₀ ∈ Set.diagonal X := heq
      exact hp₀_mem (hdiag hmem)
    refine ⟨dist p₀.1 p₀.2, hp₀_pos, fun x y hxy => ?_⟩
    by_contra hnot
    have hle : dist p₀.1 p₀.2 ≤ dist x y := hp₀_min hnot
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    exact ⟨1, zero_lt_one, fun x y _ => by rw [hne]; trivial⟩

/-- Convert `AN.TendstoLoopUniformly` to uniform metric convergence in a compatible metric. -/
private theorem dist_of_tendstoLoopUniformly
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {u : AN.Cylinder → X} {γ : AN.AngleCircle → X} (hγ_cont : Continuous γ)
    {l : Filter ℝ} (hlim : AN.TendstoLoopUniformly u γ l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, ∀ t : AN.AngleCircle, @dist X d.toDist (u (t, s)) (γ t) < ε := by
  cases hd
  letI : MetricSpace X := d
  intro ε hε
  let W : Set (X × AN.AngleCircle) := {p | dist p.1 (γ p.2) < ε}
  have hW_open : IsOpen W :=
    isOpen_lt (continuous_dist.comp (continuous_fst.prod_mk (hγ_cont.comp continuous_snd)))
      continuous_const
  have hW_mem : ∀ t : AN.AngleCircle, (γ t, t) ∈ W := fun t => by simp [W, hε]
  exact hlim W hW_open hW_mem

/-- Continuity of `γ.angleLoop` for an `UncappedOrbit σ v`. -/
private theorem continuous_angleLoop {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (γ : UncappedOrbit σ v) : Continuous γ.angleLoop := by
  rw [continuous_coinduced_dom]
  change Continuous (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle))
  have h1 : Continuous (fun t : ℝ => γ.loop (t : AN.FloerTime)) := γ.smooth.continuous
  have h2 : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
      fun t : ℝ => γ.loop ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    funext t; dsimp only [UncappedOrbit.angleLoop]; congr 1
    apply AN.unitCircleToAngle.injective; rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk]
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  rw [h2]
  exact h1.comp (continuous_id.div_const _)

private lemma volume_im_eq_zero (c : ℝ) : volume {w : ℂ | w.im = c} = 0 := by
  let imLM : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.im
      map_add' := Complex.add_im
      map_smul' := fun r z => by simp }
  have hsub : ({w : ℂ | w.im = c} : Set ℂ) =
      ((· + (-(c : ℂ) * Complex.I)) ⁻¹' (LinearMap.ker imLM : Set ℂ)) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      imLM, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im, Complex.mul_im,
      Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one, Complex.neg_im,
      Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero, add_zero]
    constructor <;> intro h <;> linarith
  rw [hsub, MeasureTheory.measure_preimage_add_right]
  refine MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker imLM) (fun htop => ?_)
  have hmem : Complex.I ∈ LinearMap.ker imLM := by rw [htop]; trivial
  rw [LinearMap.mem_ker] at hmem
  simp [imLM] at hmem

private lemma lintegral_iUnion_of_monotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (f : α → ℝ≥0∞) {C : ℝ≥0∞} (hC : ∀ n, ∫⁻ x in A n, f x ∂μ ≤ C) :
    ∫⁻ x in ⋃ n, A n, f x ∂μ ≤ C := by
  rw [← iUnion_disjointed, lintegral_iUnion (MeasurableSet.disjointed hA) (disjoint_disjointed A),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hsum : ∀ M : ℕ, ∑ n ∈ Finset.range M, ∫⁻ x in disjointed A n, f x ∂μ =
      ∫⁻ x in ⋃ n ∈ Finset.range M, disjointed A n, f x ∂μ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hunion : (⋃ n ∈ Finset.range (M + 1), disjointed A n) =
          (⋃ n ∈ Finset.range M, disjointed A n) ∪ disjointed A M := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨n, hn | rfl, hx⟩
          · exact Or.inl ⟨n, hn, hx⟩
          · exact Or.inr hx
        · rintro (⟨n, hn, hx⟩ | hx)
          · exact ⟨n, Or.inl hn, hx⟩
          · exact ⟨M, Or.inr rfl, hx⟩
      rw [Finset.sum_range_succ, ih, hunion,
        lintegral_union (MeasurableSet.disjointed hA M) ?_]
      rw [Set.disjoint_iUnion_left]
      intro i; rw [Set.disjoint_iUnion_left]; intro hi
      exact disjoint_disjointed A (ne_of_lt (Finset.mem_range.mp hi))
  rw [hsum N]
  have hsub : (⋃ n ∈ Finset.range N, disjointed A n) ⊆ A N :=
    Set.iUnion₂_subset fun n hn =>
      (disjointed_subset A n).trans (hmono (Nat.le_of_lt (Finset.mem_range.mp hn)))
  exact (lintegral_mono_set hsub).trans (hC N)

private lemma rescaledFloerEnergy_congr_of_eqOn_open
    {σ : AN.FloerHamiltonianSimplex M.symp n} {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ}
    {u₁ u₂ : ℂ → X} {U K : Set ℂ} (hU : IsOpen U) (hKU : K ⊆ U) (hK : MeasurableSet K)
    (heq : ∀ z ∈ U, u₁ z = u₂ z) :
    rescaledFloerEnergy σ ℓ t₀ r u₁ K = rescaledFloerEnergy σ ℓ t₀ r u₂ K := by
  unfold rescaledFloerEnergy
  refine setLIntegral_congr_fun hK (ae_of_all _ fun w hw => ?_)
  have hev : u₁ =ᶠ[𝓝 w] u₂ := Filter.eventually_of_mem (hU.mem_nhds (hKU hw)) heq
  have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u₁ w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u₂ w := hev.mfderiv_eq
  have hpt : u₁ w = u₂ w := heq w (hKU hw)
  unfold rescaledFloerDensity
  dsimp only
  rw [hmd, hpt]

/-- Part 1 of `BreakingNeckProp`: long small-energy neck stays `N`-close to a single uncapped orbit. -/
theorem long_neck_close
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (hMV : MeanValueProp σ) (hComp : CompactnessProp σ)
    {W : Set (AN.FloerSimplex n)}
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    (hW_open : IsOpen W) (hvW : AN.FloerSimplex.vertex v ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
        ∃ T : ℝ, 0 < T ∧
          ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
            (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
            IsRescaledMorsePath 1 ℓ →
            IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
              {w : ℂ | a < w.re ∧ w.re < b} →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ →
            a + T < b - T →
            ∃ γ : UncappedOrbit σ v, ∀ s ∈ Set.Ioo (a + T) (b - T), ∀ t : AN.AngleCircle,
              (u (t, s), γ.angleLoop t) ∈ N := by
  obtain ⟨d, hd⟩ := exists_metricSpace_of_closedSymplectic M
  cases hd
  have hd : d.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace := rfl
  letI := M.compact
  letI := M.hausdorff
  letI := M.symp.manifold
  letI : MetricSpace X := d
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨sep, hsep_pos, hsep⟩ := exists_orbit_sep σ v d hd
  obtain ⟨r_tube, hr_tube_pos, htube_rig⟩ := wholeLine_in_tube_eq_orbit (σ := σ) (v_idx := v) hMV d hd
  set r₀ : ℝ := min (sep / 3) (r_tube / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  obtain ⟨δ_slice, hδ_slice_pos, hslice⟩ := small_energy_slice_close (σ := σ) (v := v) hMV hComp d hd hr₀_pos
  have ⟨δ_mv, C_mv, hδ_mv, hC_mv, hmv⟩ := hMV
  set δ : ℝ := min δ_slice (δ_mv / 2)
  have hδ_pos : 0 < δ := lt_min hδ_slice_pos (by positivity)
  refine ⟨δ, hδ_pos, fun N hN_open hdiag => ?_⟩
  obtain ⟨ε_N, hε_N_pos, hε_N⟩ := exists_metric_entourage d hd hN_open hdiag
  -- Prove `∃ T > 0` by contradiction: if no `T = m + 3` works, extract a whole-line counterexample.
  by_contra hno
  push_neg at hno
  have hbad : ∀ m : ℕ, ∃ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
      (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) ∧
      IsRescaledMorsePath 1 ℓ ∧
      IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
        {w : ℂ | a < w.re ∧ w.re < b} ∧
      (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
        ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
          (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ ∧
      a + ((m : ℝ) + 3) < b - ((m : ℝ) + 3) ∧
      ∀ γ : UncappedOrbit σ v, ∃ s ∈ Set.Ioo (a + ((m : ℝ) + 3)) (b - ((m : ℝ) + 3)),
        ∃ t : AN.AngleCircle, ε_N ≤ dist (u (t, s)) (γ.angleLoop t) := by
    intro m
    obtain ⟨a, b, ℓ, u, hℓW, hℓM, hFl, hEn, hab, hfail⟩ := hno ((m : ℝ) + 3) (by positivity)
    refine ⟨a, b, ℓ, u, hℓW, hℓM, hFl, hEn, hab, fun γ => ?_⟩
    obtain ⟨s, hs, t, hnotN⟩ := hfail γ
    refine ⟨s, hs, t, ?_⟩
    by_contra hlt
    push_neg at hlt
    exact hnotN (hε_N _ _ hlt)
  choose a b ℓ u hℓW hℓM hFl hEn hab hfail using hbad
  -- For each `m`, lock every slice `s ∈ Ioo (a m + 2) (b m - 2)` into the `r₀`-tube of a single orbit `γ_m`.
  have hlock : ∀ m : ℕ, ∃ γ : UncappedOrbit σ v,
      ∀ s ∈ Set.Ioo (a m + 2) (b m - 2), ∀ t : AN.AngleCircle,
        dist (u m (t, s)) (γ.angleLoop t) < r₀ := by
    intro m
    let uC : ℂ → X := fun w => u m ((w.im : AN.AngleCircle), w.re)
    have hU : IsOpen {w : ℂ | a m < w.re ∧ w.re < b m} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hFl_v : IsRescaledFloerOn σ (vertexPath v) 0 1 uC {w : ℂ | a m < w.re ∧ w.re < b m} :=
      isRescaledFloerOn_vertexPath_of_mem_W hW (fun w hw => hℓW m w.re hw) (hFl m)
    -- Every slice `s ∈ Ioo (a m + 2) (b m - 2)` is `r₀`-close to some orbit `γs`.
    have hsl : ∀ s ∈ Set.Ioo (a m + 2) (b m - 2),
        ∃ γs : UncappedOrbit σ v, ∀ t : AN.AngleCircle, dist (u m (t, s)) (γs.angleLoop t) < r₀ := by
      intro s hs
      let us : AN.Cylinder → X := fun q => u m (q.1, q.2 + s)
      have hfun : (fun w : ℂ => us ((w.im : AN.AngleCircle), w.re)) = fun w => uC (w + (s : ℂ)) := by
        funext w; simp [us, uC]
      have hfl_s : IsRescaledFloerOn σ (vertexPath v) 0 1
          (fun w => us ((w.im : AN.AngleCircle), w.re)) {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} := by
        have hsh := isRescaledFloerOn_shift hU s hFl_v
        have hsub : {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} ⊆
            {w : ℂ | w + (s : ℂ) ∈ {z : ℂ | a m < z.re ∧ z.re < b m}} := by
          intro w hw; simp; constructor <;> linarith [hw.1, hw.2, hs.1, hs.2]
        rw [hfun]
        exact ⟨hsh.1.mono hsub, fun w hw => hsh.2 w (hsub hw)⟩
      have hen_s : rescaledFloerEnergy σ (vertexPath v) 0 1
          (fun w => us ((w.im : AN.AngleCircle), w.re)) (fundStrip (Set.Ioo (-2) 2)) ≤
          ENNReal.ofReal δ_slice := by
        rw [hfun, rescaledFloerEnergy_shift_re hU s hFl_v.1 (measurableSet_fundStrip measurableSet_Ioo)
          (fun w hw => by simp; constructor <;> linarith [hw.1.1, hw.1.2, hs.1, hs.2])]
        have himg : (fun w : ℂ => w + (s : ℂ)) '' fundStrip (Set.Ioo (-2) 2) =
            fundStrip (Set.Ioo (s - 2) (s + 2)) := by
          ext w; constructor
          · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
            exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact ⟨w - (s : ℂ), ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩,
              by simp⟩
        rw [himg]
        have hcyl := cylinderEnergy_eq_fundStrip (u := u m) (S := Set.Ioo (s - 2) (s + 2))
          hW measurableSet_Ioo hU
          (fun w hw => ⟨by linarith [hw.1.1, hs.1], by linarith [hw.1.2, hs.2]⟩)
          (fun s' hs' => hℓW m s' ⟨by linarith [hs'.1, hs.1], by linarith [hs'.2, hs.2]⟩) hFl_v.1
        dsimp only [uC]
        rw [← hcyl]
        have hsub : Set.Ioo (s - 2) (s + 2) ⊆ Set.Ioo (a m) (b m) :=
          fun s' hs' => ⟨by linarith [hs'.1, hs.1], by linarith [hs'.2, hs.2]⟩
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (min_le_left δ_slice (δ_mv / 2)))
        exact (lintegral_mono_set (Set.prod_mono_right hsub)).trans (hEn m)
      obtain ⟨γs, hγs⟩ := hslice us hfl_s hen_s
      refine ⟨γs, fun t => ?_⟩
      simpa [us] using hγs t
    have hne : (Set.Ioo (a m + 2) (b m - 2)).Nonempty :=
      ⟨(a m + b m) / 2, by linarith [hab m], by linarith [hab m]⟩
    have huC_cont : ContinuousOn uC {w : ℂ | w.re ∈ Set.Ioo (a m + 2) (b m - 2)} :=
      hFl_v.1.continuousOn.mono (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    obtain ⟨γ, hγ⟩ := connected_single_orbit d hd hsep_pos hsep isOpen_Ioo isPreconnected_Ioo hne
      huC_cont (fun s hs => by
        obtain ⟨γs, hγs⟩ := hsl s hs
        exact ⟨γs, fun t => (hγs t).trans_le (min_le_left _ _)⟩)
    refine ⟨γ, fun s hs t => ?_⟩
    obtain ⟨γs, hγs⟩ := hsl s hs
    have heq : γs.angleLoop = γ.angleLoop := by
      apply hsep γs γ
      intro t'
      calc dist (γs.angleLoop t') (γ.angleLoop t')
          ≤ dist (γs.angleLoop t') (u m (t', s)) + dist (u m (t', s)) (γ.angleLoop t') :=
            dist_triangle _ _ _
        _ = dist (u m (t', s)) (γs.angleLoop t') + dist (u m (t', s)) (γ.angleLoop t') := by
            rw [dist_comm]
        _ < r₀ + sep / 3 := add_lt_add (hγs t') (hγ s hs t')
        _ ≤ sep / 3 + sep / 3 := add_le_add_right (min_le_left _ _) _
        _ < sep := by linarith
    rw [← heq]
    exact hγs t
  choose γm hγm using hlock
  -- For each `m`, pick the violating slice `sm ∈ Ioo (a m + (m + 3)) (b m - (m + 3))` and `tm`.
  have hpick : ∀ m : ℕ, ∃ s ∈ Set.Ioo (a m + ((m : ℝ) + 3)) (b m - ((m : ℝ) + 3)),
      ∃ t : AN.AngleCircle, ε_N ≤ dist (u m (t, s)) ((γm m).angleLoop t) :=
    fun m => hfail m (γm m)
  choose sm hsm tm htm using hpick
  -- Pigeonhole a strictly increasing subsequence `ψ : ℕ → ℕ` with constant `(γm (ψ k)).angleLoop = γ₀.angleLoop`.
  obtain ⟨Sfin, hSfin⟩ := exists_finite_uncappedOrbits σ v
  have hrep : ∀ m : ℕ, ∃ g : Sfin, (γm m).angleLoop = g.1.angleLoop := by
    intro m
    obtain ⟨g, hg, heq⟩ := hSfin (γm m)
    exact ⟨⟨g, hg⟩, heq⟩
  choose gfun hgfun using hrep
  obtain ⟨g₀, hg₀_inf⟩ := Finite.exists_infinite_fiber gfun
  have hψ_ex : ∀ k : ℕ, ∃ n > k, gfun n = g₀ := by
    intro k
    have hinf : (gfun ⁻¹' {g₀}).Infinite := Set.infinite_coe_iff.mp hg₀_inf
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt k
    exact ⟨n, hn_gt, hn_mem⟩
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hψ_ex 0))
    (fun _ prev => Classical.choose (hψ_ex prev))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hψ_ex (ψ k))).1
  have hψ_eq : ∀ k : ℕ, (γm (ψ k)).angleLoop = g₀.1.angleLoop := by
    intro k
    cases k with
    | zero =>
      have h := (Classical.choose_spec (hψ_ex 0)).2
      change (γm (Classical.choose (hψ_ex 0))).angleLoop = g₀.1.angleLoop
      rw [hgfun, h]
    | succ k =>
      have h := (Classical.choose_spec (hψ_ex (ψ k))).2
      change (γm (Classical.choose (hψ_ex (ψ k)))).angleLoop = g₀.1.angleLoop
      rw [hgfun, h]
  set γ₀ : UncappedOrbit σ v := g₀.1
  -- Define shifted cylinders `vm k (t, s) := u (ψ k) (t, s + sm (ψ k))`.
  let vm : ℕ → AN.Cylinder → X := fun k q => u (ψ k) (q.1, q.2 + sm (ψ k))
  let vCm : ℕ → ℂ → X := fun k w => vm k ((w.im : AN.AngleCircle), w.re)
  have hvCm_per : ∀ k w, vCm k (w + (2 * Real.pi : ℝ) * Complex.I) = vCm k w := by
    intro k w
    simp only [vCm, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    congr 2
    exact AddCircle.coe_add_period (2 * Real.pi) w.im
  -- Properties of `vCm k` on `U_k := {w | -((k : ℝ) + 1) < w.re ∧ w.re < (k : ℝ) + 1}`.
  let strip : ℕ → Set ℂ := fun R => {w : ℂ | -((R : ℝ) + 1) < w.re ∧ w.re < (R : ℝ) + 1}
  have hstrip_open : ∀ R : ℕ, IsOpen (strip R) := fun R =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hvCm_fl : ∀ k : ℕ, IsRescaledFloerOn σ (vertexPath v) 0 1 (vCm k) (strip k) := by
    intro k
    have hk_le : (Nat.cast k : ℝ) ≤ (Nat.cast (ψ k) : ℝ) :=
      Nat.cast_le.mpr (show k ≤ ψ k from hψ_mono.id_le k)
    have hU : IsOpen {w : ℂ | a (ψ k) < w.re ∧ w.re < b (ψ k)} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hFl_v : IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u (ψ k) ((w.im : AN.AngleCircle), w.re)) {w : ℂ | a (ψ k) < w.re ∧ w.re < b (ψ k)} :=
      isRescaledFloerOn_vertexPath_of_mem_W hW (fun w hw => hℓW (ψ k) w.re hw) (hFl (ψ k))
    have hsh := isRescaledFloerOn_shift hU (sm (ψ k)) hFl_v
    have hsub : strip k ⊆ {w : ℂ | w + (sm (ψ k) : ℂ) ∈ {z : ℂ | a (ψ k) < z.re ∧ z.re < b (ψ k)}} := by
      intro w hw
      simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re]
      constructor <;> linarith [hw.1, hw.2, (hsm (ψ k)).1, (hsm (ψ k)).2, hk_le]
    have hfun : vCm k = fun w => u (ψ k) (((w + (sm (ψ k) : ℂ)).im : AN.AngleCircle), (w + (sm (ψ k) : ℂ)).re) := by
      funext w; simp [vCm, vm]
    rw [hfun]
    exact ⟨hsh.1.mono hsub, fun w hw => hsh.2 w (hsub hw)⟩
  have hvCm_tube : ∀ k : ℕ, ∀ s : ℝ, -((k : ℝ) + 1) < s → s < (k : ℝ) + 1 →
      ∀ t : AN.AngleCircle, dist (vm k (t, s)) (γ₀.angleLoop t) < r₀ := by
    intro k s h1 h2 t
    have hk_le : (Nat.cast k : ℝ) ≤ (Nat.cast (ψ k) : ℝ) :=
      Nat.cast_le.mpr (show k ≤ ψ k from hψ_mono.id_le k)
    rw [← hψ_eq k]
    exact hγm (ψ k) (s + sm (ψ k)) ⟨by linarith [(hsm (ψ k)).1, hk_le], by linarith [(hsm (ψ k)).2, hk_le]⟩ t
  have hvCm_en : ∀ k : ℕ, rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm k)
      (fundStrip (Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1))) ≤ ENNReal.ofReal δ := by
    intro k
    have hk_le : (Nat.cast k : ℝ) ≤ (Nat.cast (ψ k) : ℝ) :=
      Nat.cast_le.mpr (show k ≤ ψ k from hψ_mono.id_le k)
    have hU : IsOpen {w : ℂ | a (ψ k) < w.re ∧ w.re < b (ψ k)} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hFl_v : IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u (ψ k) ((w.im : AN.AngleCircle), w.re)) {w : ℂ | a (ψ k) < w.re ∧ w.re < b (ψ k)} :=
      isRescaledFloerOn_vertexPath_of_mem_W hW (fun w hw => hℓW (ψ k) w.re hw) (hFl (ψ k))
    have hfun : vCm k = fun w => u (ψ k) (((w + (sm (ψ k) : ℂ)).im : AN.AngleCircle), (w + (sm (ψ k) : ℂ)).re) := by
      funext w; simp [vCm, vm]
    rw [hfun, rescaledFloerEnergy_shift_re hU (sm (ψ k)) hFl_v.1
      (measurableSet_fundStrip measurableSet_Ioo)
      (fun w hw => by
        simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re]
        constructor <;> linarith [hw.1.1, hw.1.2, (hsm (ψ k)).1, (hsm (ψ k)).2, hk_le])]
    have himg : (fun w : ℂ => w + (sm (ψ k) : ℂ)) '' fundStrip (Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)) =
        fundStrip (Set.Ioo (sm (ψ k) - ((k : ℝ) + 1)) (sm (ψ k) + ((k : ℝ) + 1))) := by
      ext w; constructor
      · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨w - (sm (ψ k) : ℂ),
          ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩, by simp⟩
    rw [himg, ← cylinderEnergy_eq_fundStrip hW measurableSet_Ioo hU
      (fun w hw => ⟨by linarith [hw.1.1, (hsm (ψ k)).1, hk_le], by linarith [hw.1.2, (hsm (ψ k)).2, hk_le]⟩)
      (fun s' hs' => hℓW (ψ k) s' ⟨by linarith [hs'.1, (hsm (ψ k)).1, hk_le],
        by linarith [hs'.2, (hsm (ψ k)).2, hk_le]⟩) hFl_v.1]
    have hsub : Set.Ioo (sm (ψ k) - ((k : ℝ) + 1)) (sm (ψ k) + ((k : ℝ) + 1)) ⊆ Set.Ioo (a (ψ k)) (b (ψ k)) :=
      fun s' hs' => ⟨by linarith [hs'.1, (hsm (ψ k)).1, hk_le], by linarith [hs'.2, (hsm (ψ k)).2, hk_le]⟩
    exact (lintegral_mono_set (Set.prod_mono_right hsub)).trans (hEn (ψ k))
  -- Uniform density bound `B_mv` on `strip R` for all `k ≥ R + 1` via `MeanValueProp`.
  set B_mv : ℝ := C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2)
  have hvCm_dens : ∀ R k : ℕ, R + 1 ≤ k → ∀ z ∈ strip R,
      rescaledFloerDensity σ (vertexPath v) 0 1 (vCm k) z ≤ B_mv := by
    intro R k hk z hz
    have hRk : (R : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hball_sub : Metric.ball z (1 / 2) ⊆ strip k := by
      intro w hw
      have hre : |w.re - z.re| < 1 / 2 :=
        lt_of_le_of_lt (Complex.abs_re_le_abs (w - z)) (by simpa [Complex.dist_eq] using hw)
      have ⟨h1, h2⟩ := abs_lt.mp hre
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hfl_b : IsRescaledFloerOn σ (vertexPath v) 0 1 (vCm k) (Metric.ball z (1 / 2)) :=
      ⟨(hvCm_fl k).1.mono hball_sub, fun w hw => (hvCm_fl k).2 w (hball_sub hw)⟩
    have hen_b : rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm k) (Metric.ball z (1 / 2)) ≤
        ENNReal.ofReal δ_mv := by
      have h1 := rescaledFloerEnergy_ball_le_two_fundStrip (M := M) (σ := σ) (v := v)
        (hvCm_per k) (hvCm_fl k).1
        (a := -((k : ℝ) + 1)) (b := (k : ℝ) + 1) (z := z) (ρ := 1 / 2)
        (by norm_num) (by norm_num) (by linarith [hz.1, hRk]) (by linarith [hz.2, hRk])
      calc rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm k) (Metric.ball z (1 / 2))
          ≤ 2 * ENNReal.ofReal δ := h1.trans (mul_le_mul_left' (hvCm_en k) 2)
        _ ≤ 2 * ENNReal.ofReal (δ_mv / 2) := mul_le_mul_left' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) 2
        _ = ENNReal.ofReal δ_mv := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have hbd := hmv (vertexPath v) 0 1 (isRescaledMorsePath_vertexPath v) (vCm k) z (1 / 2)
      (by norm_num) (by norm_num) hfl_b hen_b
    have htr : (rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm k) (Metric.ball z (1 / 2))).toReal ≤ δ_mv :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_b).trans (le_of_eq (ENNReal.toReal_ofReal hδ_mv.le))
    calc rescaledFloerDensity σ (vertexPath v) 0 1 (vCm k) z
        ≤ C_mv * ((rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm k) (Metric.ball z (1 / 2))).toReal /
            (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := hbd
      _ ≤ B_mv := by
          dsimp only [B_mv]
          apply mul_le_mul_of_nonneg_left _ hC_mv.le
          have := div_le_div_of_nonneg_right htr (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)
          linarith
  -- Cantor diagonalization: recursively build `φ R : ℕ → ℕ` (strictly mono, `φ R k ≥ R + 1`) and `w R : ℂ → X` on `strip R`.
  have hstep : ∀ (R : ℕ) (ρ : ℕ → ℕ), StrictMono ρ → (∀ k, R + 1 ≤ ρ k) →
      ∃ (α : ℕ → ℕ) (w : ℂ → X), StrictMono α ∧ IsRescaledFloerOn σ (vertexPath v) 0 1 w (strip R) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ strip R → ∀ N' : Set (X × X), IsOpen N' → Set.diagonal X ⊆ N' →
          ∀ᶠ k in atTop, ∀ z ∈ K, (vCm (ρ (α k)) z, w z) ∈ N') ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ strip R →
          Tendsto (fun k => rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm (ρ (α k))) K)
            atTop (𝓝 (rescaledFloerEnergy σ (vertexPath v) 0 1 w K))) := by
    intro R ρ _ hρ_ge
    refine hComp (strip R) (hstrip_open R)
      (fun _ => vertexPath v) (vertexPath v) (fun _ => 0) 0 (fun _ => 1) 1
      (fun k => vCm (ρ k)) B_mv
      (fun _ => isRescaledMorsePath_vertexPath v) (isRescaledMorsePath_vertexPath v)
      tendsto_const_nhds tendsto_const_nhds
      (fun _ _ ε hε => Filter.Eventually.of_forall fun _ _ _ => by simp [hε])
      (fun k => by
        have hsub : strip R ⊆ strip (ρ k) := fun z hz => by
          have hk : (R : ℝ) + 1 ≤ (ρ k : ℝ) := by exact_mod_cast hρ_ge k
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact ⟨(hvCm_fl (ρ k)).1.mono hsub, fun z hz => (hvCm_fl (ρ k)).2 z (hsub hz)⟩)
      (fun k z hz => hvCm_dens R (ρ k) (hρ_ge k) z hz)
  -- Recursive construction of `(φ R, w R)` packaged as a subtype for clean `Nat.rec`.
  let BuildType (R : ℕ) :=
      { p : (ℕ → ℕ) × (ℂ → X) //
        StrictMono p.1 ∧ (∀ k, R + 1 ≤ p.1 k) ∧
        IsRescaledFloerOn σ (vertexPath v) 0 1 p.2 (strip R) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ strip R → ∀ N' : Set (X × X), IsOpen N' → Set.diagonal X ⊆ N' →
          ∀ᶠ k in atTop, ∀ z ∈ K, (vCm (p.1 k) z, p.2 z) ∈ N') ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ strip R →
          Tendsto (fun k => rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm (p.1 k)) K)
            atTop (𝓝 (rescaledFloerEnergy σ (vertexPath v) 0 1 p.2 K))) }
  let build0 : BuildType 0 :=
    let h0 := hstep 0 (fun k => k + 1) (fun _ _ h => Nat.add_lt_add_right h 1)
      (fun k => Nat.succ_le_succ (Nat.zero_le k))
    let α := Classical.choose h0
    let h0' := Classical.choose_spec h0
    let w := Classical.choose h0'
    let hw := Classical.choose_spec h0'
    ⟨(fun k => α k + 1, w),
      fun _ _ h => Nat.add_lt_add_right (hw.1 h) 1,
      fun _ => Nat.succ_le_succ (Nat.zero_le _), hw.2.1, hw.2.2.1, hw.2.2.2⟩
  let stepBuild : (R : ℕ) → BuildType R → BuildType (R + 1) := fun R prev =>
    let ρ : ℕ → ℕ := fun k => prev.1.1 (k + (R + 2))
    have hρ_mono : StrictMono ρ := fun _ _ h => prev.2.1 (Nat.add_lt_add_right h (R + 2))
    have hρ_ge : ∀ k, (R + 1) + 1 ≤ ρ k := fun k => by
      dsimp only [ρ]
      have h1 : k + (R + 2) ≤ prev.1.1 (k + (R + 2)) := prev.2.1.id_le _
      omega
    let hR := hstep (R + 1) ρ hρ_mono hρ_ge
    let α := Classical.choose hR
    let hR' := Classical.choose_spec hR
    let w := Classical.choose hR'
    let hw := Classical.choose_spec hR'
    ⟨(fun k => ρ (α k), w),
      hρ_mono.comp hw.1,
      fun k => hρ_ge (α k),
      hw.2.1, hw.2.2.1, hw.2.2.2⟩
  let build : (R : ℕ) → BuildType R := Nat.rec build0 stepBuild
  -- For any `R₁ ≤ R₂`, `build R₂` is a subsequence of `build R₁` (via a strictly mono `β`).
  have hsubseq_succ : ∀ R : ℕ, ∃ β : ℕ → ℕ, StrictMono β ∧
      ∀ k, (build (R + 1)).1.1 k = (build R).1.1 (β k) := by
    intro R
    let ρ : ℕ → ℕ := fun j => (build R).1.1 (j + (R + 2))
    have hρ_mono : StrictMono ρ := fun _ _ h => (build R).2.1 (Nat.add_lt_add_right h (R + 2))
    have hρ_ge : ∀ k, (R + 1) + 1 ≤ ρ k := fun k => by
      dsimp only [ρ]
      have h1 : k + (R + 2) ≤ (build R).1.1 (k + (R + 2)) := (build R).2.1.id_le _
      omega
    let α := Classical.choose (hstep (R + 1) ρ hρ_mono hρ_ge)
    have hα_mono : StrictMono α := (Classical.choose_spec (Classical.choose_spec (hstep (R + 1) ρ hρ_mono hρ_ge))).1
    exact ⟨fun k => α k + (R + 2), fun _ _ h => Nat.add_lt_add_right (hα_mono h) (R + 2), fun _ => rfl⟩
  have hsubseq : ∀ {R₁ R₂ : ℕ}, R₁ ≤ R₂ → ∃ β : ℕ → ℕ, StrictMono β ∧
      ∀ k, (build R₂).1.1 k = (build R₁).1.1 (β k) := by
    intro R₁ R₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | step _ ih =>
      obtain ⟨β₁, hβ₁_m, hβ₁⟩ := ih
      obtain ⟨β₂, hβ₂_m, hβ₂⟩ := hsubseq_succ _
      exact ⟨β₁ ∘ β₂, hβ₁_m.comp hβ₂_m, fun k => by rw [hβ₂, hβ₁]; rfl⟩
  -- For any `R₁ ≤ R₂`, `(build R₂).1.2` agrees with `(build R₁).1.2` on `strip R₁`.
  have hw_agree : ∀ {R₁ R₂ : ℕ}, R₁ ≤ R₂ → ∀ z ∈ strip R₁, (build R₂).1.2 z = (build R₁).1.2 z := by
    intro R₁ R₂ hle z hz
    have hsub : strip R₁ ⊆ strip R₂ := fun w hw => by
      have hle' : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr hle
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    obtain ⟨β, hβ_m, hβ⟩ := hsubseq hle
    have hlim1 : Tendsto (fun k => vCm ((build R₁).1.1 k) z) atTop (𝓝 ((build R₁).1.2 z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hNopen : IsOpen {p : X × X | dist p.1 p.2 < ε} :=
        isOpen_lt continuous_dist continuous_const
      have hdiag' : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε} := by
        rintro ⟨x, y⟩ hxy; have hxy' : x = y := hxy; change dist x y < ε; rw [hxy', dist_self]; exact hε
      have hev := (build R₁).2.2.2.2.1 {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
        _ hNopen hdiag'
      filter_upwards [hev] with k hk
      exact hk z (Set.mem_singleton z)
    have hlim2 : Tendsto (fun k => vCm ((build R₂).1.1 k) z) atTop (𝓝 ((build R₂).1.2 z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hNopen : IsOpen {p : X × X | dist p.1 p.2 < ε} :=
        isOpen_lt continuous_dist continuous_const
      have hdiag' : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε} := by
        rintro ⟨x, y⟩ hxy; have hxy' : x = y := hxy; change dist x y < ε; rw [hxy', dist_self]; exact hε
      have hev := (build R₂).2.2.2.2.1 {z} isCompact_singleton (Set.singleton_subset_iff.mpr (hsub hz))
        _ hNopen hdiag'
      filter_upwards [hev] with k hk
      exact hk z (Set.mem_singleton z)
    have hlim1' : Tendsto (fun k => vCm ((build R₂).1.1 k) z) atTop (𝓝 ((build R₁).1.2 z)) := by
      simp_rw [hβ]
      exact hlim1.comp hβ_m.tendsto_atTop
    exact tendsto_nhds_unique hlim2 hlim1'
  -- Define the global limit `wStar : ℂ → X` and diagonal subsequence `Φ k := (build k).1.1 k`.
  let wStar : ℂ → X := fun z => (build ⌊|z.re|⌋₊).1.2 z
  have hwStar_eq : ∀ R : ℕ, ∀ z ∈ strip R, wStar z = (build R).1.2 z := by
    intro R z hz
    dsimp only [wStar]
    set R₀ := ⌊|z.re|⌋₊
    have hz0 : z ∈ strip R₀ := by
      have hlt : |z.re| < (R₀ : ℝ) + 1 := Nat.lt_floor_add_one |z.re|
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      exact ⟨h1, h2⟩
    rcases le_total R₀ R with hle | hle
    · exact (hw_agree hle z hz0).symm
    · exact hw_agree hle z hz
  -- `wStar` is an autonomous Floer solution on `Set.univ`.
  have hwStar_fl : IsRescaledFloerOn σ (vertexPath v) 0 1 wStar Set.univ := by
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ wStar Set.univ := by
      rw [contMDiffOn_univ]
      intro z
      set R := ⌊|z.re|⌋₊
      have hzR : z ∈ strip R := by
        have ⟨h1, h2⟩ := abs_lt.mp (Nat.lt_floor_add_one |z.re|)
        exact ⟨h1, h2⟩
      have hev : wStar =ᶠ[𝓝 z] (build R).1.2 :=
        Filter.eventually_of_mem ((hstrip_open R).mem_nhds hzR) (fun w hw => hwStar_eq R w hw)
      exact ((build R).2.2.2.1.1.contMDiffAt ((hstrip_open R).mem_nhds hzR)).congr_of_eventuallyEq hev
    refine ⟨hsm, fun z _ => ?_⟩
    set R := ⌊|z.re|⌋₊
    have hzR : z ∈ strip R := by
      have ⟨h1, h2⟩ := abs_lt.mp (Nat.lt_floor_add_one |z.re|)
      exact ⟨h1, h2⟩
    have hev : wStar =ᶠ[𝓝 z] (build R).1.2 :=
      Filter.eventually_of_mem ((hstrip_open R).mem_nhds hzR) (fun w hw => hwStar_eq R w hw)
    have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) wStar z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (build R).1.2 z :=
      hev.mfderiv_eq
    have hpt : wStar z = (build R).1.2 z := hwStar_eq R z hzR
    have hEq := (build R).2.2.2.1.2 z hzR
    rw [hmd]
    cases hpt
    exact hEq
  -- `wStar` is `2π`-periodic in `im`.
  have hwStar_per : ∀ z : ℂ, wStar (z + (2 * Real.pi : ℝ) * Complex.I) = wStar z := by
    intro z
    set R := ⌊|z.re|⌋₊
    have hzR : z ∈ strip R := by
      have ⟨h1, h2⟩ := abs_lt.mp (Nat.lt_floor_add_one |z.re|)
      exact ⟨h1, h2⟩
    have hzR' : z + (2 * Real.pi : ℝ) * Complex.I ∈ strip R := by simpa [strip] using hzR
    rw [hwStar_eq R _ hzR', hwStar_eq R _ hzR]
    have hlim : ∀ w ∈ strip R, Tendsto (fun k => vCm ((build R).1.1 k) w) atTop (𝓝 ((build R).1.2 w)) := by
      intro w hw
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hNopen : IsOpen {p : X × X | dist p.1 p.2 < ε} :=
        isOpen_lt continuous_dist continuous_const
      have hdiag' : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε} := by
        rintro ⟨x, y⟩ hxy; have hxy' : x = y := hxy; change dist x y < ε; rw [hxy', dist_self]; exact hε
      have hev := (build R).2.2.2.2.1 {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw)
        _ hNopen hdiag'
      filter_upwards [hev] with k hk
      exact hk w (Set.mem_singleton w)
    have h1 := hlim _ hzR'
    have h2 := hlim _ hzR
    simp_rw [hvCm_per] at h1
    exact tendsto_nhds_unique h1 h2
  -- Package `wStar` as a cylinder map `vStar : AN.Cylinder → X`.
  let vStar : AN.Cylinder → X := fun q =>
    wStar ((q.2 : ℂ) + ((AddCircle.equivIco (2 * Real.pi) 0 q.1).val : ℂ) * Complex.I)
  have hvStar_eq : ∀ w : ℂ, vStar ((w.im : AN.AngleCircle), w.re) = wStar w := by
    intro w
    dsimp only [vStar]
    set r := (AddCircle.equivIco (2 * Real.pi) 0 (w.im : AN.AngleCircle)).val
    have hr_coe : (r : AN.AngleCircle) = (w.im : AN.AngleCircle) :=
      (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply _
    have hdiff : ∃ k : ℤ, w.im - r = k • (2 * Real.pi) := by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hr_coe)
      exact ⟨k, by linarith [hk]⟩
    obtain ⟨k, hk⟩ := hdiff
    have hw_eq : w = ((w.re : ℂ) + (r : ℂ) * Complex.I) + ((k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp [zsmul_eq_mul] at hk ⊢
        linarith
    have hper_z : ∀ m : ℤ, ∀ z : ℂ,
        wStar (z + (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = wStar z := by
      intro m
      induction m using Int.induction_on with
      | hz => intro z; simp
      | hp n ih =>
        intro z
        have hstep : z + ((↑n + 1 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (z + ((n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hstep, hwStar_per, ih]
      | hn n ih =>
        intro z
        have hstep : (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) +
            ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
            z + ((-(n : ℤ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [← hwStar_per, hstep, ih]
    conv_rhs => rw [hw_eq]
    rw [hper_z]
  -- `vStar` has finite energy `≤ 2 * ENNReal.ofReal δ < ⊤` on `fundStrip Set.univ`.
  have hvStar_en_fin : rescaledFloerEnergy σ (vertexPath v) 0 1 wStar (fundStrip Set.univ) < ⊤ := by
    have hR_en : ∀ R : ℕ, rescaledFloerEnergy σ (vertexPath v) 0 1 wStar
        (fundStrip (Set.Ioo (-(R : ℝ)) (R : ℝ))) ≤ 2 * ENNReal.ofReal δ := by
      intro R
      let KR : Set ℂ := {w : ℂ | -(R : ℝ) ≤ w.re ∧ w.re ≤ (R : ℝ) ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi}
      have hKR_comp : IsCompact KR := by
        have heq : KR = (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
            (Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          ext w; constructor
          · intro ⟨h1, h2, h3, h4⟩
            exact ⟨(w.re, w.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
          · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
            exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
        rw [heq]
        exact (isCompact_Icc.prod isCompact_Icc).image
          ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hKR_sub : KR ⊆ strip R := fun w ⟨h1, h2, _, _⟩ => ⟨by linarith, by linarith⟩
      have hE_eq_KR : rescaledFloerEnergy σ (vertexPath v) 0 1 wStar KR =
          rescaledFloerEnergy σ (vertexPath v) 0 1 (build R).1.2 KR :=
        rescaledFloerEnergy_congr_of_eqOn_open (hstrip_open R) hKR_sub hKR_comp.measurableSet
          (hwStar_eq R)
      have htend := (build R).2.2.2.2.2 KR hKR_comp hKR_sub
      have hle_k : ∀ k : ℕ, rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm ((build R).1.1 k)) KR ≤
          2 * ENNReal.ofReal δ := by
        intro k
        set j := (build R).1.1 k
        have hj_ge : (R : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (build R).2.2.1 k
        -- `KR ⊆ fundStrip (Ioo (-(j+1)) (j+1)) ∪ {w | im = 2π}` (measure-zero top edge!).
        have hbox : rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm j) KR ≤
            rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm j)
              (fundStrip (Set.Ioo (-((j : ℝ) + 1)) ((j : ℝ) + 1))) +
            rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm j)
              {w : ℂ | w.im = 2 * Real.pi} := by
          have hcov : KR ⊆ fundStrip (Set.Ioo (-((j : ℝ) + 1)) ((j : ℝ) + 1)) ∪ {w : ℂ | w.im = 2 * Real.pi} := by
            intro w ⟨h1, h2, h3, h4⟩
            by_cases hlt : w.im < 2 * Real.pi
            · exact Or.inl ⟨⟨by linarith, by linarith⟩, h3, hlt⟩
            · exact Or.inr (le_antisymm h4 (not_lt.mp hlt))
          exact (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
        have hline_zero : volume {w : ℂ | w.im = 2 * Real.pi} = 0 :=
          volume_im_eq_zero (2 * Real.pi)
        have hline_en : rescaledFloerEnergy σ (vertexPath v) 0 1 (vCm j) {w : ℂ | w.im = 2 * Real.pi} = 0 := by
          unfold rescaledFloerEnergy; rw [setLIntegral_measure_zero _ _ hline_zero]
        rw [hline_en, add_zero] at hbox
        exact (hbox.trans (hvCm_en j)).trans (le_mul_of_one_le_left (zero_le _) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      have hKR_le : rescaledFloerEnergy σ (vertexPath v) 0 1 wStar KR ≤ 2 * ENNReal.ofReal δ := by
        rw [hE_eq_KR]
        exact le_of_tendsto htend (Filter.Eventually.of_forall hle_k)
      have hsub_fs : fundStrip (Set.Ioo (-(R : ℝ)) (R : ℝ)) ⊆ KR :=
        fun w ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1.le, h2.le, h3, h4.le⟩
      exact (lintegral_mono_set hsub_fs).trans hKR_le
    -- Monotone convergence over `R : ℕ` via `disjointed` gives `energy (fundStrip Set.univ) ≤ 2 * ENNReal.ofReal δ < ⊤`.
    let A : ℕ → Set ℂ := fun R => fundStrip (Set.Ioo (-(R : ℝ)) (R : ℝ))
    have hA_meas : ∀ R : ℕ, MeasurableSet (A R) := fun R => measurableSet_fundStrip measurableSet_Ioo
    have hcov : fundStrip Set.univ = ⋃ R : ℕ, A R := by
      ext w; constructor
      · rintro ⟨_, h3, h4⟩
        obtain ⟨R, hR⟩ := exists_nat_gt |w.re|
        have ⟨h1, h2⟩ := abs_lt.mp hR
        exact Set.mem_iUnion.mpr ⟨R, ⟨h1, h2⟩, h3, h4⟩
      · rintro ⟨_, ⟨R, rfl⟩, ⟨_, h3, h4⟩⟩
        exact ⟨Set.mem_univ _, h3, h4⟩
    have hmono : Monotone A := by
      intro R₁ R₂ hle w ⟨⟨h1, h2⟩, h3, h4⟩
      have hle' : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr hle
      exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    have hle_tot : rescaledFloerEnergy σ (vertexPath v) 0 1 wStar (fundStrip Set.univ) ≤
        2 * ENNReal.ofReal δ := by
      unfold rescaledFloerEnergy
      rw [hcov]
      exact lintegral_iUnion_of_monotone hA_meas hmono _ hR_en
    exact lt_of_le_of_lt hle_tot (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
  -- `vStar` stays in the `r₀`-tube of `γ₀` (hence in the `r_tube`-tube).
  have hvStar_tube_le : ∀ (s : ℝ) (t : AN.AngleCircle), dist (vStar (t, s)) (γ₀.angleLoop t) ≤ r₀ := by
    intro s t
    set r := (AddCircle.equivIco (2 * Real.pi) 0 t).val
    have hr_t : (r : AN.AngleCircle) = t := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply t
    set w : ℂ := (s : ℂ) + (r : ℂ) * Complex.I
    set R := ⌊|s|⌋₊
    have hwR : w ∈ strip R := by
      have ⟨h1, h2⟩ := abs_lt.mp (Nat.lt_floor_add_one |s|)
      exact ⟨by simpa [w] using h1, by simpa [w] using h2⟩
    have hvStar_w : vStar (t, s) = (build R).1.2 w := by
      change wStar w = (build R).1.2 w
      exact hwStar_eq R w hwR
    have hlim : Tendsto (fun k => vCm ((build R).1.1 k) w) atTop (𝓝 ((build R).1.2 w)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hNopen : IsOpen {p : X × X | dist p.1 p.2 < ε} :=
        isOpen_lt continuous_dist continuous_const
      have hdiag' : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε} := by
        rintro ⟨x, y⟩ hxy; have hxy' : x = y := hxy; change dist x y < ε; rw [hxy', dist_self]; exact hε
      have hev := (build R).2.2.2.2.1 {w} isCompact_singleton (Set.singleton_subset_iff.mpr hwR)
        _ hNopen hdiag'
      filter_upwards [hev] with k hk
      exact hk w (Set.mem_singleton w)
    have hdist_lim : Tendsto (fun k => dist (vCm ((build R).1.1 k) w) (γ₀.angleLoop t))
        atTop (𝓝 (dist (vStar (t, s)) (γ₀.angleLoop t))) := by
      rw [hvStar_w]
      exact (continuous_dist.comp (continuous_id.prod_mk continuous_const)).continuousAt.tendsto.comp hlim
    refine le_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k => ?_)
    have hk_ge : (R : ℝ) + 1 ≤ ((build R).1.1 k : ℝ) := by exact_mod_cast (build R).2.2.1 k
    have hw_re : w.re = s := by simp [w]
    have hw1 : -(((build R).1.1 k : ℝ) + 1) < s := by linarith [hwR.1, hw_re, hk_ge]
    have hw2 : s < ((build R).1.1 k : ℝ) + 1 := by linarith [hwR.2, hw_re, hk_ge]
    have hvk : vCm ((build R).1.1 k) w = vm ((build R).1.1 k) (t, s) := by
      simp [vCm, w, hr_t]
    rw [hvk]
    exact (hvCm_tube _ s hw1 hw2 t).le
  have hvStar_tube : ∀ (s : ℝ) (t : AN.AngleCircle), dist (vStar (t, s)) (γ₀.angleLoop t) < r_tube := by
    intro s t
    have hr₀_lt : r₀ < r_tube := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_tube_pos)
    exact lt_of_le_of_lt (hvStar_tube_le s t) hr₀_lt
  -- By `halfLine_asymptotic_pos` and `halfLine_asymptotic_neg`, `vStar` converges uniformly to `γ₀` at `±∞`.
  have hvStar_fl_cyl : IsRescaledFloerOn σ (vertexPath v) 0 1
      (fun w => vStar ((w.im : AN.AngleCircle), w.re)) Set.univ := by
    have heq : (fun w : ℂ => vStar ((w.im : AN.AngleCircle), w.re)) = wStar := funext hvStar_eq
    rw [heq]; exact hwStar_fl
  have hvStar_lim_pos : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ t : AN.AngleCircle,
      dist (vStar (t, s)) (γ₀.angleLoop t) < ε := by
    have hEpos : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (vertexPath v)
          (fun r => vStar ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ := by
      have hcyl := cylinderEnergy_eq_fundStrip (u := vStar) (S := Set.Ioi (0 : ℝ)) hW measurableSet_Ioi
        isOpen_univ (fun _ _ => Set.mem_univ _) (fun _ _ => hvW) hvStar_fl_cyl.1
      change (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
          (fun r => vStar ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤
      rw [hcyl]
      have heq : (fun w : ℂ => vStar ((w.im : AN.AngleCircle), w.re)) = wStar := funext hvStar_eq
      rw [heq]
      have hsub : fundStrip (Set.Ioi (0 : ℝ)) ⊆ fundStrip Set.univ := fun w hw => ⟨Set.mem_univ _, hw.2⟩
      exact (lintegral_mono_set hsub).trans_lt hvStar_en_fin
    obtain ⟨γ_p, hγ_p⟩ := halfLine_asymptotic_pos hMV hComp hW_open hvW hW 0 (vertexPath v) vStar
      (isRescaledMorsePath_vertexPath v) tendsto_const_nhds
      ⟨hvStar_fl_cyl.1.mono (Set.subset_univ _), fun w _ => hvStar_fl_cyl.2 w (Set.mem_univ _)⟩ hEpos
    have hdist_p := dist_of_tendstoLoopUniformly d hd (continuous_angleLoop γ_p) hγ_p
    have hγp_eq : γ_p.angleLoop = γ₀.angleLoop := by
      apply hsep γ_p γ₀
      intro t
      obtain ⟨s, hs⟩ := (hdist_p (sep / 3) (by positivity)).exists
      have h1 := hs t
      have h2 : dist (vStar (t, s)) (γ₀.angleLoop t) ≤ sep / 3 :=
        (hvStar_tube_le s t).trans (min_le_left _ _)
      calc dist (γ_p.angleLoop t) (γ₀.angleLoop t)
          ≤ dist (γ_p.angleLoop t) (vStar (t, s)) + dist (vStar (t, s)) (γ₀.angleLoop t) := dist_triangle _ _ _
        _ = dist (vStar (t, s)) (γ_p.angleLoop t) + dist (vStar (t, s)) (γ₀.angleLoop t) := by rw [dist_comm]
        _ < sep / 3 + sep / 3 := add_lt_add_of_lt_of_le h1 h2
        _ < sep := by linarith
    simpa only [hγp_eq] using hdist_p
  have hvStar_lim_neg : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atBot, ∀ t : AN.AngleCircle,
      dist (vStar (t, s)) (γ₀.angleLoop t) < ε := by
    have hEneg : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio (0 : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (vertexPath v)
          (fun r => vStar ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ := by
      have hcyl := cylinderEnergy_eq_fundStrip (u := vStar) (S := Set.Iio (0 : ℝ)) hW measurableSet_Iio
        isOpen_univ (fun _ _ => Set.mem_univ _) (fun _ _ => hvW) hvStar_fl_cyl.1
      change (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio (0 : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
          (fun r => vStar ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤
      rw [hcyl]
      have heq : (fun w : ℂ => vStar ((w.im : AN.AngleCircle), w.re)) = wStar := funext hvStar_eq
      rw [heq]
      have hsub : fundStrip (Set.Iio (0 : ℝ)) ⊆ fundStrip Set.univ := fun w hw => ⟨Set.mem_univ _, hw.2⟩
      exact (lintegral_mono_set hsub).trans_lt hvStar_en_fin
    obtain ⟨γ_n, hγ_n⟩ := halfLine_asymptotic_neg hMV hComp hW_open hvW hW 0 (vertexPath v) vStar
      (isRescaledMorsePath_vertexPath v) tendsto_const_nhds
      ⟨hvStar_fl_cyl.1.mono (Set.subset_univ _), fun w _ => hvStar_fl_cyl.2 w (Set.mem_univ _)⟩ hEneg
    have hdist_n := dist_of_tendstoLoopUniformly d hd (continuous_angleLoop γ_n) hγ_n
    have hγn_eq : γ_n.angleLoop = γ₀.angleLoop := by
      apply hsep γ_n γ₀
      intro t
      obtain ⟨s, hs⟩ := (hdist_n (sep / 3) (by positivity)).exists
      have h1 := hs t
      have h2 : dist (vStar (t, s)) (γ₀.angleLoop t) ≤ sep / 3 :=
        (hvStar_tube_le s t).trans (min_le_left _ _)
      calc dist (γ_n.angleLoop t) (γ₀.angleLoop t)
          ≤ dist (γ_n.angleLoop t) (vStar (t, s)) + dist (vStar (t, s)) (γ₀.angleLoop t) := dist_triangle _ _ _
        _ = dist (vStar (t, s)) (γ_n.angleLoop t) + dist (vStar (t, s)) (γ₀.angleLoop t) := by rw [dist_comm]
        _ < sep / 3 + sep / 3 := add_lt_add_of_lt_of_le h1 h2
        _ < sep := by linarith
    simpa only [hγn_eq] using hdist_n
  -- Apply `wholeLine_in_tube_eq_orbit` to conclude `vStar (t, s) = γ₀.angleLoop t` everywhere!
  have hvStar_orbit : ∀ (s : ℝ) (t : AN.AngleCircle), vStar (t, s) = γ₀.angleLoop t :=
    htube_rig γ₀ vStar hvStar_fl_cyl
      (by
        have heq : (fun w : ℂ => vStar ((w.im : AN.AngleCircle), w.re)) = wStar := funext hvStar_eq
        rw [heq]; exact hvStar_en_fin)
      hvStar_tube hvStar_lim_pos hvStar_lim_neg
  -- Contradict `htm` using uniform convergence of `vCm ((build 0).1.1 k)` to `(build 0).1.2` on `Kseg ⊆ strip 0`.
  let Kseg : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi}
  have hKseg_comp : IsCompact Kseg := by
    have heq : Kseg = (fun t : ℝ => (t : ℂ) * Complex.I) '' Set.Icc 0 (2 * Real.pi) := by
      ext w; constructor
      · intro ⟨hre, h1, h2⟩
        exact ⟨w.im, ⟨h1, h2⟩, by apply Complex.ext <;> simp [hre]⟩
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simp, by simpa using h1, by simpa using h2⟩
    rw [heq]
    exact isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hKseg_sub : Kseg ⊆ strip 0 := fun w ⟨hre, _, _⟩ => ⟨by linarith, by linarith⟩
  have hNopen : IsOpen {p : X × X | dist p.1 p.2 < ε_N} :=
    isOpen_lt continuous_dist continuous_const
  have hdiag' : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε_N} := by
    rintro ⟨x, y⟩ hxy; have hxy' : x = y := hxy; change dist x y < ε_N; rw [hxy', dist_self]; exact hε_N_pos
  obtain ⟨k, hk⟩ := ((build 0).2.2.2.2.1 Kseg hKseg_comp hKseg_sub _ hNopen hdiag').exists
  set j := (build 0).1.1 k
  set t := tm (ψ j)
  set r := (AddCircle.equivIco (2 * Real.pi) 0 t).val
  have hr_ico : r ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 t).property
  have hr_t : (r : AN.AngleCircle) = t := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply t
  set w : ℂ := (r : ℂ) * Complex.I
  have hw_seg : w ∈ Kseg := ⟨by simp [w], by simpa [w] using hr_ico.1, by simp [w]; linarith [hr_ico.2]⟩
  have hclose : dist (vCm j w) ((build 0).1.2 w) < ε_N := hk w hw_seg
  have hlim_val : (build 0).1.2 w = γ₀.angleLoop t := by
    rw [← hwStar_eq 0 w (hKseg_sub hw_seg), ← hvStar_eq w]
    have hw_re : w.re = 0 := by simp [w]
    have hw_im : w.im = r := by simp [w]
    rw [hw_re, hw_im, hr_t]
    exact hvStar_orbit 0 t
  have hvm_val : vCm j w = u (ψ j) (t, sm (ψ j)) := by
    simp [vCm, vm, w, hr_t]
  rw [hvm_val, hlim_val, ← hψ_eq j] at hclose
  have hge := htm (ψ j)
  linarith

end Assembly

/-- Main theorem proving `TrajCompactLocalBreakingNeckStep`. -/
theorem proved : TrajCompactLocalBreakingNeckStep := by
  intro _hCont _hNeck E _ _ _ X _ _ M n σ hMV hComp v
  obtain ⟨W, hW_open, hvW, hW⟩ := exists_constantNear_open σ v
  obtain ⟨δ, hδ_pos, hlong⟩ := long_neck_close (σ := σ) (v := v) hMV hComp hW hW_open hvW
  exact ⟨δ, W, hδ_pos, hW_open, hvW, hlong,
    fun a ℓ u hℓ hℓ_lim hFl hEfin =>
      halfLine_asymptotic_pos hMV hComp hW_open hvW hW a ℓ u hℓ hℓ_lim hFl hEfin,
    fun b ℓ u hℓ hℓ_lim hFl hEfin =>
      halfLine_asymptotic_neg hMV hComp hW_open hvW hW b ℓ u hℓ hℓ_lim hFl hEfin⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Basic
end
