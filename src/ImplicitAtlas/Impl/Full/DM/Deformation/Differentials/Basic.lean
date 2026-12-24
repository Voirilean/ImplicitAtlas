import ImplicitAtlas.Impl.Full.DM.HodgeRep.Basic
import ImplicitAtlas.Impl.Full.DM.PeriodDual.Basic

/-! `H¹(M; ℝ)` is the space of holomorphic one-forms of a compact Riemann surface, taken as real
parts of periods (Forster, *Lectures on Riemann Surfaces*, §10, §15, §19).  Hence
`dim_ℚ H₁(M; ℚ) = 2 dim_ℂ H⁰(M, Ω)`. -/

open Set Filter CategoryTheory Metric
open scoped Manifold ContDiff Topology unitInterval
open VFC VFC.BarySubdiv
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods
open ImplicitAtlas.Full.DM.Impl.RiemannDipole (tr ov isOpen_ov differentiableOn_tr exists_primitive_ball)

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.Deformation

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- There are local primitives of `Re q` whose differences are the cocycle. -/
private def HasPrimitives (K : Cocycle M) (q : M → ℂ) : Prop :=
  ∃ G : K.ι → M → ℝ,
    (∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
        G i ((chartAt ℂ x).symm z) = (H z).re) ∧
    ∀ i j, ∀ x ∈ K.U i ∩ K.U j, G i x - G j x = K.b i j x

private theorem chartFactor_center (x : M) : chartFactor M x (chartAt ℂ x x) = 1 := by
  have h1 : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h2 : (fun w => chartAt ℂ x ((chartAt ℂ x).symm w)) =ᶠ[𝓝 (chartAt ℂ x x)] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
    exact (chartAt ℂ x).right_inv hw
  unfold chartFactor
  rw [h1, h2.deriv_eq, deriv_id]

private theorem eventually_const_of_re_le {H : ℂ → ℂ} {c : ℂ} (hH : AnalyticAt ℂ H c)
    (h : ∀ᶠ z in 𝓝 c, (H z).re ≤ (H c).re) : ∀ᶠ z in 𝓝 c, H z = H c := by
  rcases hH.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · exact h1
  · exfalso
    have h2 : ∀ᶠ w in 𝓝 (H c), w.re ≤ (H c).re := h1 h
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp h2
    have h4 := h3 (y := H c + ((ε / 2 : ℝ) : ℂ)) (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    rw [Complex.add_re, Complex.ofReal_re] at h4
    linarith

private theorem eventually_const_of_deriv {H : ℂ → ℂ} {c : ℂ}
    (hd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ H z ∧ deriv H z = 0) : ∀ᶠ z in 𝓝 c, H z = H c := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hd
  filter_upwards [Metric.ball_mem_nhds c hr] with z hz
  have := (convex_ball c r).norm_image_sub_le_of_norm_deriv_le (f := H) (C := 0)
    (fun x hx => (h x hx).1) (fun x hx => by rw [(h x hx).2, norm_zero]) (mem_ball_self hr) hz
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- Pull a property holding near the chart image back to the surface. -/
private theorem eventually_of_chart (x : M) {P : M → Prop}
    (h : ∀ᶠ z in 𝓝 (chartAt ℂ x x), P ((chartAt ℂ x).symm z)) : ∀ᶠ y in 𝓝 x, P y := by
  have h1 := ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually h
  filter_upwards [h1, (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hs
  rwa [(chartAt ℂ x).left_inv hs] at hy

private theorem eventually_chart_of (x : M) {P : M → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (chartAt ℂ x x), P ((chartAt ℂ x).symm z) := by
  have hxt : chartAt ℂ x x ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
  have h1 : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), P y := by
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  exact ((chartAt ℂ x).continuousAt_symm hxt).eventually h1

/-! ### Combining cocycles -/

@[reducible] private def comb (a : ℝ) (K₁ K₂ : Cocycle M) : Cocycle M where
  ι := K₁.ι × K₂.ι
  U p := K₁.U p.1 ∩ K₂.U p.2
  isOpen p := (K₁.isOpen _).inter (K₂.isOpen _)
  ix x := (K₁.ix x, K₂.ix x)
  mem_ix x := ⟨K₁.mem_ix x, K₂.mem_ix x⟩
  b p p' x := a * K₁.b p.1 p'.1 x + K₂.b p.2 p'.2 x
  lc p p' x hx := by
    filter_upwards [K₁.lc p.1 p'.1 x ⟨hx.1.1, hx.2.1⟩, K₂.lc p.2 p'.2 x ⟨hx.1.2, hx.2.2⟩]
      with y h1 h2
    rw [h1, h2]
  coc p p' p'' x hx := by
    have h1 := K₁.coc p.1 p'.1 p''.1 x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩
    have h2 := K₂.coc p.2 p'.2 p''.2 x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
    linear_combination a * h1 + h2

private theorem hasPrimitives_comb (a : ℝ) {K₁ K₂ : Cocycle M} {q₁ q₂ : M → ℂ}
    (h₁ : HasPrimitives K₁ q₁) (h₂ : HasPrimitives K₂ q₂) :
    HasPrimitives (comb a K₁ K₂) ((a : ℂ) • q₁ + q₂) := by
  obtain ⟨G₁, p₁, d₁⟩ := h₁
  obtain ⟨G₂, p₂, d₂⟩ := h₂
  refine ⟨fun p y => a * G₁ p.1 y + G₂ p.2 y, fun p x hx => ?_, fun p p' x hx => ?_⟩
  · obtain ⟨H₁, a₁, e₁⟩ := p₁ p.1 x hx.1
    obtain ⟨H₂, a₂, e₂⟩ := p₂ p.2 x hx.2
    refine ⟨fun z => (a : ℂ) * H₁ z + H₂ z, (analyticAt_const.mul a₁).add a₂, ?_⟩
    filter_upwards [e₁, e₂, a₁.eventually_analyticAt, a₂.eventually_analyticAt]
      with z h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · rw [deriv_add (h3.differentiableAt.const_mul _) h4.differentiableAt,
        deriv_const_mul _ h3.differentiableAt, h1.1, h2.1, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · rw [h1.2, h2.2, Complex.add_re, Complex.re_ofReal_mul]
  · have e1 := d₁ p.1 p'.1 x ⟨hx.1.1, hx.2.1⟩
    have e2 := d₂ p.2 p'.2 x ⟨hx.1.2, hx.2.2⟩
    show a * G₁ p.1 x + G₂ p.2 x - (a * G₁ p'.1 x + G₂ p'.2 x) =
      a * K₁.b p.1 p'.1 x + K₂.b p.2 p'.2 x
    linear_combination a * e1 + e2

private theorem integral_comb (a : ℝ) (K₁ K₂ : Cocycle M) (γ : C(I, M)) :
    (comb a K₁ K₂).integral γ = a * K₁.integral γ + K₂.integral γ := by
  obtain ⟨F₁, h₁⟩ := K₁.exists_lift_path γ
  obtain ⟨F₂, h₂⟩ := K₂.exists_lift_path γ
  have h : (comb a K₁ K₂).IsLiftOn γ (fun t => a * F₁ t + F₂ t) univ := by
    intro z₀ hz i hi
    filter_upwards [h₁ z₀ hz i.1 hi.1, h₂ z₀ hz i.2 hi.2] with z e1 e2
    simp only [Cocycle.val] at e1 e2
    show a * F₁ z + F₂ z + (a * K₁.b (K₁.ix (γ z)) i.1 (γ z) + K₂.b (K₂.ix (γ z)) i.2 (γ z)) =
      a * F₁ z₀ + F₂ z₀
        + (a * K₁.b (K₁.ix (γ z₀)) i.1 (γ z₀) + K₂.b (K₂.ix (γ z₀)) i.2 (γ z₀))
    linear_combination a * e1 + e2
  rw [(comb a K₁ K₂).integral_eq h, K₁.integral_eq h₁, K₂.integral_eq h₂]
  ring

private theorem period_comb (a : ℝ) (K₁ K₂ : Cocycle M) (z : (CQ M).X 1) :
    period (comb a K₁ K₂) z = a * period K₁ z + period K₂ z := by
  refine chain_induction 1
    (P := fun z => period (comb a K₁ K₂) z = a * period K₁ z + period K₂ z) ?_ ?_ ?_ z
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
    ring
  · intro s1 r
    have h : simplexChain s1 r = r • one s1 := simplexChain_eq_smul s1 r
    rw [h, map_smul, map_smul, map_smul, period_one, period_one, period_one, integral_comb]
    simp only [Rat.smul_def]
    ring

private theorem exists_cycle (z : (CQ M).X 1) (hz : (CQ M).d 1 0 z = 0) :
    ∃ c : (CQ M).cycles 1, (CQ M).iCycles 1 c = z := by
  let k : ModuleCat.of ℚ ℚ ⟶ (CQ M).X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z)
  have hk : k ≫ (CQ M).d 1 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    show (CQ M).d 1 0 (a • z) = 0
    rw [map_smul, hz, smul_zero]
  refine ⟨(CQ M).liftCycles k 0 (by simp) hk (1 : ℚ), ?_⟩
  have := ConcreteCategory.congr_hom ((CQ M).liftCycles_i k 0 (by simp) hk) (1 : ℚ)
  refine this.trans ?_
  show (1 : ℚ) • z = z
  rw [one_smul]

/-! ### A one-form with vanishing periods vanishes -/

private theorem eq_zero_of_loops [CompactSpace M] [ConnectedSpace M] {K : Cocycle M} {q : M → ℂ}
    (h : HasPrimitives K q) (hloop : ∀ (x : M) (γ : Path x x), K.integral γ.toContinuousMap = 0) :
    q = 0 := by
  obtain ⟨G, prim, diff⟩ := h
  have : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace ℂ M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨x0⟩ := (inferInstance : Nonempty M)
  set g : M → ℝ := fun x => G (K.ix x) x with hg
  set γ : ∀ x, Path x0 x := fun x => PathConnectedSpace.somePath x0 x with hγ
  set Φ : M → ℝ := fun x => K.integral (γ x).toContinuousMap + g x with hΦ
  have hrev : ∀ {x y : M} (δ : Path x y),
      K.integral δ.symm.toContinuousMap = -K.integral δ.toContinuousMap := by
    intro x y δ
    obtain ⟨F, hF⟩ := K.exists_lift_path δ.toContinuousMap
    have h2 : K.IsLiftOn δ.symm.toContinuousMap (F ∘ unitInterval.symm) univ :=
      hF.comp (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I))
    rw [K.integral_eq h2, K.integral_eq hF]
    simp only [Function.comp_apply, unitInterval.symm_one, unitInterval.symm_zero]
    ring
  have loc : ∀ x, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z) ∧
      ∀ᶠ y in 𝓝 x, Φ y = Φ x + ((H (chartAt ℂ x y)).re - (H (chartAt ℂ x x)).re) := by
    intro x
    obtain ⟨H, Ha, He⟩ := prim (K.ix x) x (K.mem_ix x)
    set i := K.ix x with hi
    refine ⟨H, Ha, He.mono fun z hz => hz.1, ?_⟩
    have hGH : ∀ᶠ y in 𝓝 x, G i y = (H (chartAt ℂ x y)).re := by
      refine eventually_of_chart x (P := fun y => G i y = (H (chartAt ℂ x y)).re) ?_
      filter_upwards [He, (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz ht
      rw [(chartAt ℂ x).right_inv ht]
      exact hz.2
    obtain ⟨W, ⟨hW, hWpc, hWU⟩, -⟩ := (pathConnected_subset_basis (K.isOpen i)
      (K.mem_ix x)).mem_iff.mp (univ_mem (f := 𝓝 x))
    filter_upwards [hW, hGH] with y hy hyG
    have J := hWpc.joinedIn x (mem_of_mem_nhds hW) y hy
    set δ : Path x y := J.somePath with hδ
    have hδW : ∀ t, δ t ∈ K.U i := fun t => hWU (J.somePath_mem t)
    have hlift := K.isLiftOn_chart δ.toContinuousMap univ i (fun t _ => hδW t) 0
    have hint : K.integral δ.toContinuousMap = -K.b (K.ix y) i y + K.b (K.ix x) i x := by
      rw [K.integral_eq hlift]
      have e0 : δ.toContinuousMap 0 = x := δ.source
      have e1 : δ.toContinuousMap 1 = y := δ.target
      simp only [e0, e1]
      ring
    have hl := hloop x0 (((γ x).trans δ).trans (γ y).symm)
    rw [K.integral_trans, K.integral_trans, hrev, hint] at hl
    have dy := diff (K.ix y) i y ⟨K.mem_ix y, hWU hy⟩
    have dx := diff (K.ix x) i x ⟨K.mem_ix x, K.mem_ix x⟩
    have hx0 : G i x = (H (chartAt ℂ x x)).re := hGH.self_of_nhds
    simp only [hΦ, hg]
    linarith
  have cont : Continuous Φ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨H, Ha, -, He⟩ := loc x
    have h1 : ContinuousAt (fun y => Φ x + ((H (chartAt ℂ x y)).re - (H (chartAt ℂ x x)).re)) x := by
      have h2 : ContinuousAt (fun y => H (chartAt ℂ x y)) x :=
        ContinuousAt.comp (f := fun y => chartAt ℂ x y) Ha.continuousAt
          ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))
      exact continuousAt_const.add
        ((Complex.continuous_re.continuousAt.comp h2).sub continuousAt_const)
    exact h1.congr (He.mono fun y hy => hy.symm)
  obtain ⟨xm, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x0, mem_univ _⟩ cont.continuousOn
  have hle : ∀ y, Φ y ≤ Φ xm := fun y => hmax (mem_univ y)
  have hconst : ∀ x, Φ x = Φ xm := by
    have hS : IsClopen {x | Φ x = Φ xm} := by
      refine ⟨isClosed_eq cont continuous_const, isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
      obtain ⟨H, Ha, -, He⟩ := loc x
      have h1 : ∀ᶠ y in 𝓝 x, (H (chartAt ℂ x y)).re ≤ (H (chartAt ℂ x x)).re := by
        filter_upwards [He] with y hy
        have := hle y
        rw [hy, show Φ x = Φ xm from hx] at this
        linarith
      have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (H z).re ≤ (H (chartAt ℂ x x)).re := by
        filter_upwards [eventually_chart_of x h1,
          (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz ht
        rwa [(chartAt ℂ x).right_inv ht] at hz
      have h3 := eventually_const_of_re_le Ha h2
      have h4 := ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually h3
      filter_upwards [He, h4] with y hy hy'
      show Φ y = Φ xm
      rw [hy, hy', sub_self, add_zero]
      exact hx
    have := hS.eq_univ ⟨xm, rfl⟩
    intro x
    have hx : x ∈ {x | Φ x = Φ xm} := this ▸ mem_univ x
    exact hx
  funext x
  obtain ⟨H, Ha, Hd, He⟩ := loc x
  have h1 : ∀ᶠ y in 𝓝 x, (H (chartAt ℂ x y)).re ≤ (H (chartAt ℂ x x)).re := by
    filter_upwards [He] with y hy
    rw [hconst y, hconst x] at hy
    linarith
  have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (H z).re ≤ (H (chartAt ℂ x x)).re := by
    filter_upwards [eventually_chart_of x h1,
      (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz ht
    rwa [(chartAt ℂ x).right_inv ht] at hz
  have h3 : H =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => H (chartAt ℂ x x) := eventually_const_of_re_le Ha h2
  have h4 := Hd.self_of_nhds
  rw [h3.deriv_eq, deriv_const, chartFactor_center,
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x), mul_one] at h4
  exact h4.symm

private theorem period_zero_of_hasPrimitives_zero {K : Cocycle M} (h : HasPrimitives K 0)
    (z : (CQ M).X 1) (hz : (CQ M).d 1 0 z = 0) : period K z = 0 := by
  obtain ⟨G, prim, diff⟩ := h
  set g : M → ℝ := fun x => G (K.ix x) x with hg
  have lc : ∀ i, ∀ x ∈ K.U i, ∀ᶠ y in 𝓝 x, G i y = G i x := by
    intro i x hx
    obtain ⟨H, Ha, He⟩ := prim i x hx
    have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ x x), H w = H (chartAt ℂ x x) := by
      refine eventually_const_of_deriv ?_
      filter_upwards [He, Ha.eventually_analyticAt] with w hw hw'
      refine ⟨hw'.differentiableAt, ?_⟩
      rw [hw.1, Pi.zero_apply, zero_mul]
    have h2 : G i x = (H (chartAt ℂ x x)).re := by
      have := He.self_of_nhds.2
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at this
    refine eventually_of_chart x (P := fun y => G i y = G i x) ?_
    filter_upwards [He, h1] with w hw hw'
    rw [hw.2, hw', h2]
  have hint : ∀ γ : C(I, M), K.integral γ = g (γ 0) - g (γ 1) := by
    intro γ
    obtain ⟨F, hF⟩ := K.exists_lift_path γ
    have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
    have hc : IsLocallyConstant (fun t => F t + g (γ t)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t₀
      set i := K.ix (γ t₀) with hi
      have h1 := hF t₀ (mem_univ _) i (K.mem_ix _)
      rw [nhdsWithin_univ] at h1
      have h2 : ∀ᶠ t in 𝓝 t₀, γ t ∈ K.U i :=
        γ.continuous.continuousAt.eventually ((K.isOpen i).mem_nhds (K.mem_ix _))
      have h3 : ∀ᶠ t in 𝓝 t₀, G i (γ t) = G i (γ t₀) :=
        γ.continuous.continuousAt.eventually (lc i (γ t₀) (K.mem_ix _))
      filter_upwards [h1, h2, h3] with t a b c
      have d1 := diff (K.ix (γ t)) i (γ t) ⟨K.mem_ix _, b⟩
      have d2 := diff (K.ix (γ t₀)) i (γ t₀) ⟨K.mem_ix _, K.mem_ix _⟩
      simp only [Cocycle.val] at a
      simp only [hg]
      linarith
    have := hc.apply_eq_of_preconnectedSpace 1 0
    rw [K.integral_eq hF]
    linarith
  let Hg : (CQ M).X 0 →ₗ[ℚ] ℝ :=
    (Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, M) => g (p (vertexPt 0))) :
      (C(DeltaQ 0, M) →₀ ℚ) →ₗ[ℚ] ℝ)
  have Hpt : ∀ x : M, Hg (pt x) = g x := fun x => by
    show Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, M) => g (p (vertexPt 0)))
      (Finsupp.single (ContinuousMap.const _ x) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have all : ∀ w : (CQ M).X 1, period K w = -Hg ((CQ M).d 1 0 w) := by
    intro w
    refine chain_induction 1 (P := fun w => period K w = -Hg ((CQ M).d 1 0 w)) ?_ ?_ ?_ w
    · simp
    · intro a b ha hb
      rw [map_add, map_add, map_add, ha, hb, neg_add]
    · intro τ a
      have h : simplexChain τ a = a • one τ := simplexChain_eq_smul τ a
      rw [h, map_smul, map_smul, map_smul, ← smul_neg]
      congr 1
      rw [d_one, map_sub, Hpt, Hpt, period_one, hint, neg_sub]
      rfl
  rw [all, hz, map_zero, neg_zero]

/-! ### Every holomorphic one-form has local primitives -/

private theorem exists_hasPrimitives [IsManifold 𝓘(ℂ, ℂ) ω M] {q : M → ℂ}
    (hq : q ∈ diffSpace M 1 0) : ∃ K : Cocycle M, HasPrimitives K q := by
  have loc : ∀ p : M, ∃ r > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (chartAt ℂ p p) r) ∧
      ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target ∧
      ∀ z ∈ ball (chartAt ℂ p p) r,
        HasDerivAt H (q ((chartAt ℂ p).symm z) * chartFactor M p z) z := by
    intro p
    obtain ⟨h, ha, he⟩ := hq p
    obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.mp
      ((he.and ha.eventually_analyticAt).and
        ((chartAt ℂ p).open_target.eventually_mem (mem_chart_target ℂ p)))
    have hd : DifferentiableOn ℂ h (ball (chartAt ℂ p p) R) := fun z hz =>
      (hb z hz).1.2.differentiableAt.differentiableWithinAt
    obtain ⟨H, hH⟩ := exists_primitive_ball (half_lt_self hR) hd
    have hsub : ball (chartAt ℂ p p) (R / 2) ⊆ ball (chartAt ℂ p p) R :=
      ball_subset_ball (by linarith)
    refine ⟨R / 2, half_pos hR, H,
      fun z hz => (hH z hz).differentiableAt.differentiableWithinAt,
      fun z hz => (hb z (hsub hz)).2, fun z hz => ?_⟩
    have e := (hb z (hsub hz)).1.1
    rw [pow_one, Pi.zero_apply, neg_zero, zpow_zero, one_mul] at e
    rw [e]
    exact hH z hz
  choose r hr H Hd Hsub HD using loc
  let U : M → Set M := fun p =>
    (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) (r p)
  have Uo : ∀ p, IsOpen (U p) := fun p => (chartAt ℂ p).isOpen_inter_preimage isOpen_ball
  let G : M → M → ℝ := fun p y => (H p (chartAt ℂ p y)).re
  have prim : ∀ p, ∀ x ∈ U p, ∃ Hx : ℂ → ℂ, AnalyticAt ℂ Hx (chartAt ℂ x x) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv Hx z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
        G p ((chartAt ℂ x).symm z) = (Hx z).re := by
    intro p x hx
    set c := chartAt ℂ x x with hc
    have hcov : c ∈ ov x p := by
      refine ⟨mem_chart_target ℂ x, ?_⟩
      show (chartAt ℂ x).symm c ∈ (chartAt ℂ p).source
      rw [hc, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hx.1
    have htr : tr x p c = chartAt ℂ p x := by
      show chartAt ℂ p ((chartAt ℂ x).symm c) = _
      rw [hc, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    have hτ : ∀ z ∈ ov x p, DifferentiableAt ℂ (tr x p) z := fun z hz =>
      (differentiableOn_tr x p).differentiableAt ((isOpen_ov x p).mem_nhds hz)
    have hV : ∀ᶠ z in 𝓝 c, z ∈ ov x p ∧ tr x p z ∈ ball (chartAt ℂ p p) (r p) := by
      refine Filter.Eventually.and ((isOpen_ov x p).eventually_mem hcov) ?_
      exact (hτ c hcov).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [htr]; exact hx.2))
    obtain ⟨V, hVsub, hVo, hcV⟩ := _root_.eventually_nhds_iff.mp hV
    have key : ∀ z ∈ V, HasDerivAt (H p ∘ tr x p)
        (q ((chartAt ℂ x).symm z) * chartFactor M x z) z := by
      intro z hz
      obtain ⟨hzov, hzball⟩ := hVsub z hz
      set y := (chartAt ℂ x).symm z with hy
      have hyp : y ∈ (chartAt ℂ p).source := hzov.2
      have hys : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
      have hback : (chartAt ℂ p).symm (tr x p z) = y := (chartAt ℂ p).left_inv hyp
      have hτov : tr x p z ∈ ov p y := by
        refine ⟨Hsub p hzball, ?_⟩
        show (chartAt ℂ p).symm (tr x p z) ∈ (chartAt ℂ y).source
        rw [hback]
        exact hys
      have h1 : HasDerivAt (tr p y) (deriv (tr p y) (tr x p z)) (tr x p z) :=
        ((differentiableOn_tr p y).differentiableAt
          ((isOpen_ov p y).mem_nhds hτov)).hasDerivAt
      have h2 : HasDerivAt (tr x p) (deriv (tr x p) z) z := (hτ z hzov).hasDerivAt
      have h3 : tr x y =ᶠ[𝓝 z] (tr p y ∘ tr x p) := by
        filter_upwards [(isOpen_ov x p).mem_nhds hzov] with w hw
        show chartAt ℂ y ((chartAt ℂ x).symm w) =
          chartAt ℂ y ((chartAt ℂ p).symm (chartAt ℂ p ((chartAt ℂ x).symm w)))
        rw [(chartAt ℂ p).left_inv hw.2]
      have h4 : chartFactor M x z = chartFactor M p (tr x p z) * deriv (tr x p) z := by
        have e1 : chartFactor M x z = deriv (tr x y) z := rfl
        have e2 : chartFactor M p (tr x p z) = deriv (tr p y) (tr x p z) := by
          show deriv (fun w => chartAt ℂ ((chartAt ℂ p).symm (tr x p z))
            ((chartAt ℂ p).symm w)) (tr x p z) = _
          rw [hback]
          rfl
        rw [e1, e2, h3.deriv_eq, (h1.comp z h2).deriv]
      have h5 := (HD p (tr x p z) hzball).comp z h2
      rw [hback] at h5
      rw [h4, ← mul_assoc]
      exact h5
    refine ⟨H p ∘ tr x p,
      DifferentiableOn.analyticAt
        (fun z hz => (key z hz).differentiableAt.differentiableWithinAt)
        (hVo.mem_nhds hcV), ?_⟩
    filter_upwards [hVo.mem_nhds hcV] with z hz
    exact ⟨(key z hz).deriv, rfl⟩
  have lc : ∀ p p', ∀ x ∈ U p ∩ U p', ∀ᶠ y in 𝓝 x, G p y - G p' y = G p x - G p' x := by
    intro p p' x hx
    obtain ⟨H₁, a₁, e₁⟩ := prim p x hx.1
    obtain ⟨H₂, a₂, e₂⟩ := prim p' x hx.2
    have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ x x), (H₁ - H₂) w = (H₁ - H₂) (chartAt ℂ x x) := by
      refine eventually_const_of_deriv ?_
      filter_upwards [e₁, e₂, a₁.eventually_analyticAt, a₂.eventually_analyticAt]
        with w h1 h2 h3 h4
      refine ⟨h3.differentiableAt.sub h4.differentiableAt, ?_⟩
      exact (h3.differentiableAt.hasDerivAt.sub h4.differentiableAt.hasDerivAt).deriv.trans
        (by rw [h1.1, h2.1, sub_self])
    have hx0 : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have h2 : G p x - G p' x = ((H₁ - H₂) (chartAt ℂ x x)).re := by
      have u1 := e₁.self_of_nhds.2
      have u2 := e₂.self_of_nhds.2
      rw [hx0] at u1 u2
      rw [u1, u2, Pi.sub_apply, Complex.sub_re]
    refine eventually_of_chart x (P := fun y => G p y - G p' y = G p x - G p' x) ?_
    filter_upwards [e₁, e₂, h1] with w u1 u2 u3
    rw [u1.2, u2.2, h2, ← u3, Pi.sub_apply, Complex.sub_re]
  let K : Cocycle M :=
    { ι := M
      U := U
      isOpen := Uo
      ix := fun x => x
      mem_ix := fun x => ⟨mem_chart_source ℂ x, mem_ball_self (hr x)⟩
      b := fun p p' y => G p y - G p' y
      lc := lc
      coc := fun p p' p'' x _ => by ring }
  exact ⟨K, G, prim, fun _ _ _ _ => rfl⟩

/-! ### The comparison -/

/-- Holomorphic one-forms of a compact Riemann surface: finite-dimensional, of dimension half the
first rational Betti number. -/
theorem holDiff_finrank (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] :
    FiniteDimensional ℂ (diffSpace M 1 0) ∧
      Module.finrank ℚ (VFC.HQ 1 M) = 2 * Module.finrank ℂ (diffSpace M 1 0) := by
  have hfin : Module.Finite ℚ ((CQ M).homology 1) := finite_H1
  have ex : ∀ f : (CQ M).homology 1 →ₗ[ℚ] ℝ, ∃ q, q ∈ diffSpace M 1 0 ∧ ∃ K : Cocycle M,
      HasPrimitives K q ∧ ∀ c : (CQ M).cycles 1,
        period K ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c) := by
    intro f
    obtain ⟨K, hK⟩ := ImplicitAtlas.Full.DM.Impl.PeriodDual.exists_cocycle_period M f
    obtain ⟨q, hq, G, h1, h2⟩ := ImplicitAtlas.Full.DM.Impl.HodgeRep.holomorphicRepresentative M K
    exact ⟨q, hq, K, ⟨G, h1, h2⟩, hK⟩
  choose Ψ hΨ K hrep hper using ex
  have uniq : ∀ (f : (CQ M).homology 1 →ₗ[ℚ] ℝ) (q : M → ℂ) (K' : Cocycle M),
      HasPrimitives K' q → (∀ c : (CQ M).cycles 1,
        period K' ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c)) → q = Ψ f := by
    intro f q K' h h'
    have hd := hasPrimitives_comb (-1) (hrep f) h
    have h0 := eq_zero_of_loops hd (fun x γ => by
      obtain ⟨c, hc⟩ := exists_cycle (ch γ.toContinuousMap) (by
        rw [d_ch]
        show pt (γ 1) - pt (γ 0) = 0
        rw [γ.source, γ.target, sub_self])
      rw [← period_ch, ← hc, period_comb, hper f c, h' c]
      ring)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_add_eq_zero] at h0
    exact h0.symm
  have hadd : ∀ f₁ f₂, Ψ (f₁ + f₂) = Ψ f₁ + Ψ f₂ := by
    intro f₁ f₂
    refine (uniq (f₁ + f₂) (Ψ f₁ + Ψ f₂) (comb 1 (K f₁) (K f₂)) ?_ ?_).symm
    · have := hasPrimitives_comb 1 (hrep f₁) (hrep f₂)
      rwa [Complex.ofReal_one, one_smul] at this
    · intro c
      rw [period_comb, hper f₁ c, hper f₂ c, one_mul, LinearMap.add_apply]
  have h0 : Ψ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact add_left_cancel (a := Ψ 0) (by rw [add_zero]; exact this.symm)
  have hsmul : ∀ (a : ℝ) f, Ψ (a • f) = (a : ℂ) • Ψ f := by
    intro a f
    refine (uniq (a • f) ((a : ℂ) • Ψ f) (comb a (K f) (K 0)) ?_ ?_).symm
    · have := hasPrimitives_comb a (hrep f) (hrep 0)
      rwa [h0, add_zero] at this
    · intro c
      rw [period_comb, hper f c, hper 0 c, LinearMap.zero_apply, add_zero, LinearMap.smul_apply,
        smul_eq_mul]
  let L : ((CQ M).homology 1 →ₗ[ℚ] ℝ) →ₗ[ℝ] (diffSpace M 1 0) :=
    { toFun := fun f => ⟨Ψ f, hΨ f⟩
      map_add' := fun f₁ f₂ => Subtype.ext (hadd f₁ f₂)
      map_smul' := fun a f => Subtype.ext ((hsmul a f).trans (Complex.coe_smul a (Ψ f))) }
  have hsur : Function.Surjective ((CQ M).homologyπ 1).hom := homologyπ_surjective (M := M)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf0 : Ψ f = 0 := congrArg Subtype.val hf
    refine LinearMap.ext fun y => ?_
    obtain ⟨c, hc⟩ := hsur y
    have h := period_zero_of_hasPrimitives_zero (hf0 ▸ hrep f) ((CQ M).iCycles 1 c) (d_iCycles c)
    rw [hper f c] at h
    rw [LinearMap.zero_apply, ← hc]
    exact h
  have surj : Function.Surjective L := by
    rintro ⟨q, hq⟩
    obtain ⟨K', hK'⟩ := exists_hasPrimitives hq
    obtain ⟨s, hs⟩ := ((CQ M).homologyπ 1).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hsur)
    set f : (CQ M).homology 1 →ₗ[ℚ] ℝ :=
      ((period K').comp ((CQ M).iCycles 1).hom).comp s with hf
    have hp : ∀ c : (CQ M).cycles 1,
        period K' ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c) := by
      intro c
      set c' := s ((CQ M).homologyπ 1 c) with hc'
      have h1 : (CQ M).homologyπ 1 c' = (CQ M).homologyπ 1 c :=
        LinearMap.congr_fun hs ((CQ M).homologyπ 1 c)
      have h2 : (CQ M).homologyπ 1 (c' - c) = 0 := by rw [map_sub, h1, sub_self]
      have h3 := boundary_of_homologyπ_zero (c' - c) h2
      have h4 : period K' ((CQ M).iCycles 1 (c' - c)) = 0 := by
        obtain ⟨w, hw⟩ := h3
        rw [← hw, iCycles_toCycles]
        exact period_d K' w
      rw [map_sub, map_sub, sub_eq_zero] at h4
      exact h4.symm
    exact ⟨f, Subtype.ext (uniq f q K' hK' hp).symm⟩
  let e := LinearEquiv.ofBijective L ⟨inj, surj⟩
  let bs := Module.finBasis ℚ ((CQ M).homology 1)
  let e₀ := bs.constr ℝ (M' := ℝ)
  have : Module.Finite ℝ ((CQ M).homology 1 →ₗ[ℚ] ℝ) := Module.Finite.equiv e₀
  have hreal : Module.Finite ℝ (diffSpace M 1 0) := Module.Finite.equiv e
  have hC : Module.Finite ℂ (diffSpace M 1 0) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (diffSpace M 1 0)
  refine ⟨hC, ?_⟩
  have h1 : Module.finrank ℝ (diffSpace M 1 0) = Module.finrank ℚ ((CQ M).homology 1) := by
    rw [← e.finrank_eq, ← e₀.finrank_eq, Module.finrank_fin_fun]
  have h2 : Module.finrank ℝ (diffSpace M 1 0) = 2 * Module.finrank ℂ (diffSpace M 1 0) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (diffSpace M 1 0), Complex.finrank_real_complex]
  show Module.finrank ℚ ((CQ M).homology 1) = _
  rw [← h1, h2]

end ImplicitAtlas.Full.DM.Impl.Deformation
