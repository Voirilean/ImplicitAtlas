import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.LocalFlow

/-!
# The gradient flow on a closed symplectic manifold

Pardon §10.5: the gradient of a smooth function has a global smooth flow, a Morse function has
finitely many critical points, and the rotation invariant cylinders are the gradient lines.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem t2_normed (E : Type) [NormedAddCommGroup E] : T2Space E := by
  refine ⟨fun x y h => ?_⟩
  have hd : 0 < dist x y := dist_pos.mpr h
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith)⟩

attribute [local instance 2000] t2_normed

/-! ### Flows of smooth vector fields on closed manifolds -/

section Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [CompactSpace X] [T2Space X]
  (V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x)
  (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)))

/-- The vector field in the chart at `x0`. -/
def chartField (x0 : X) (y : E) : E :=
  (extChartAt 𝓘(ℝ, E).tangent (⟨x0, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
    ⟨(extChartAt 𝓘(ℝ, E) x0).symm y, V ((extChartAt 𝓘(ℝ, E) x0).symm y)⟩).2

theorem chartField_eq (x0 : X) (y : E) :
    chartField V x0 y = tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x0).symm y) x0
      ((extChartAt 𝓘(ℝ, E) x0).symm y) (V ((extChartAt 𝓘(ℝ, E) x0).symm y)) := rfl

include hV in
theorem contDiffOn_chartField (x0 : X) :
    ContDiffOn ℝ ∞ (chartField V x0) (extChartAt 𝓘(ℝ, E) x0).target := by
  intro y hy
  have hp : (extChartAt 𝓘(ℝ, E) x0).symm y ∈ (chartAt E x0).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x0).map_target hy
  have hq : (⟨(extChartAt 𝓘(ℝ, E) x0).symm y, V ((extChartAt 𝓘(ℝ, E) x0).symm y)⟩ :
      TangentBundle 𝓘(ℝ, E) X) ∈
      (chartAt (ModelProd E E) (⟨x0, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).source := by
    rw [TangentBundle.mem_chart_source_iff]
    exact hp
  have h := ((contMDiffAt_iff_of_mem_source hp hq).mp (hV _)).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
    (extChartAt 𝓘(ℝ, E) x0).right_inv hy] at h
  exact h.snd.contDiffWithinAt

include hV in
/-- A globally smooth vector field on the model space agreeing with the chart field near the
base point. -/
theorem exists_cutoff (x0 : X) : ∃ (v : E → E) (r : ℝ), ContDiff ℝ ∞ v ∧ 0 < r ∧
    Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r ⊆ (extChartAt 𝓘(ℝ, E) x0).target ∧
    ∀ y ∈ Metric.ball (extChartAt 𝓘(ℝ, E) x0 x0) r, v y = chartField V x0 y := by
  set y0 := extChartAt 𝓘(ℝ, E) x0 x0 with hy0def
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x0).target := isOpen_extChartAt_target x0
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) x0).target := mem_extChartAt_target x0
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen y0 hy0
  let b : ContDiffBump y0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y • chartField V x0 y, ε / 4, ?_, by positivity, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall y0 (ε / 2)
    · have hyt := hsub (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
      exact b.contDiffAt.smul
        ((contDiffOn_chartField V hV x0).contDiffAt (hopen.mem_nhds hyt))
    · have h0 : (fun y => b y • chartField V x0 y) =ᶠ[𝓝 y] fun _ => (0 : E) := by
        filter_upwards [Metric.isClosed_ball.isOpen_compl.mem_nhds hy] with z hz
        have hbz : b z = 0 := by
          refine b.zero_of_le_dist ?_
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
          exact hz.le
        rw [hbz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact (Metric.ball_subset_ball (by linarith : ε / 4 ≤ ε)).trans hsub
  · intro y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    change b y • chartField V x0 y = chartField V x0 y
    rw [hb, one_smul]

/-- A solution of the chart equation is an integral curve of the vector field. -/
theorem hasMFDerivAt_chart (x0 : X) (f : ℝ → E) (t : ℝ)
    (ht : f t ∈ (extChartAt 𝓘(ℝ, E) x0).target)
    (h : HasDerivAt f (chartField V x0 (f t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x0).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V ((extChartAt 𝓘(ℝ, E) x0).symm (f t)))) := by
  set xt : X := (extChartAt 𝓘(ℝ, E) x0).symm (f t) with hxt
  have h' : HasDerivAt f (tangentCoordChange 𝓘(ℝ, E) xt x0 xt (V xt)) t := h
  have hft1 : xt ∈ (extChartAt 𝓘(ℝ, E) x0).source := (extChartAt 𝓘(ℝ, E) x0).map_target ht
  have hft2 := mem_extChartAt_source (I := 𝓘(ℝ, E)) xt
  refine ⟨(continuousAt_extChartAt_symm'' ht).comp h'.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  show HasDerivAt ((extChartAt 𝓘(ℝ, E) xt ∘ (extChartAt 𝓘(ℝ, E) x0).symm) ∘ f) (V xt) t
  rw [← tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := xt) (z := xt) (v := V xt) hft2,
    ← tangentCoordChange_comp (x := x0) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h'
  apply HasFDerivWithinAt.hasFDerivAt (s := range 𝓘(ℝ, E)) _
    (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  have hright : (extChartAt 𝓘(ℝ, E) x0) xt = f t := (extChartAt 𝓘(ℝ, E) x0).right_inv ht
  rw [← hright]
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

include hV in
/-- Smooth local integral curves around every point. -/
theorem exists_local (x0 : X) : ∃ (δ : ℝ) (U : Set X) (σ : ℝ × E → C(Time, E)), 0 < δ ∧
    IsOpen U ∧ x0 ∈ U ∧ U ⊆ (chartAt E x0).source ∧
    ∀ (τ : ℝ) (x : X), |τ| < δ → x ∈ U →
      ContDiffAt ℝ ∞ σ (τ, extChartAt 𝓘(ℝ, E) x0 x) ∧
      (∀ s : Time, σ (τ, extChartAt 𝓘(ℝ, E) x0 x) s ∈ (extChartAt 𝓘(ℝ, E) x0).target) ∧
      (τ = 0 → ∀ s : Time, σ (τ, extChartAt 𝓘(ℝ, E) x0 x) s = extChartAt 𝓘(ℝ, E) x0 x) ∧
      (τ ≠ 0 →
        (extChartAt 𝓘(ℝ, E) x0).symm
          (extend (σ (τ, extChartAt 𝓘(ℝ, E) x0 x)) (0 / τ)) = x ∧
        IsIntegralCurveOn (fun t => (extChartAt 𝓘(ℝ, E) x0).symm
          (extend (σ (τ, extChartAt 𝓘(ℝ, E) x0 x)) (t / τ))) V (Ioo (-|τ|) |τ|)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨v, r, hv, hr, hball, hagree⟩ := exists_cutoff V hV x0
  set y0 := extChartAt 𝓘(ℝ, E) x0 x0 with hy0def
  obtain ⟨σ, O, hOo, h0O, hσ, hσ0, hfix⟩ := exists_smooth_solution v hv y0
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), y0), p ∈ O ∧ σ p ∈ Metric.ball (constOp y0) r := by
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y0), p ∈ O := hOo.mem_nhds h0O
    refine h1.and ?_
    have hc : ContinuousAt σ (0, y0) := hσ.continuousOn.continuousAt (hOo.mem_nhds h0O)
    refine hc.preimage_mem_nhds ?_
    rw [hσ0]
    exact Metric.ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hev
  set U : Set X := (chartAt E x0).source ∩ extChartAt 𝓘(ℝ, E) x0 ⁻¹' Metric.ball y0 δ with hU
  have hUo : IsOpen U := by
    rw [hU, ← extChartAt_source 𝓘(ℝ, E)]
    exact (continuousOn_extChartAt x0).isOpen_inter_preimage (isOpen_extChartAt_source x0)
      Metric.isOpen_ball
  refine ⟨δ, U, σ, hδ, hUo, ⟨mem_chart_source E x0, Metric.mem_ball_self hδ⟩,
    inter_subset_left, ?_⟩
  intro τ x hτ hx
  set y := extChartAt 𝓘(ℝ, E) x0 x with hy
  have hdist : dist ((τ, y) : ℝ × E) (0, y0) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ hx.2
    rwa [Real.dist_eq, sub_zero]
  obtain ⟨hpO, hpb⟩ := hsub hdist
  have hval : ∀ s : Time, σ (τ, y) s ∈ Metric.ball y0 r := by
    intro s
    rw [Metric.mem_ball]
    exact (ContinuousMap.dist_apply_le_dist s).trans_lt hpb
  have heq : σ (τ, y) = constOp y + τ • integOp (compOp v hv.continuous (σ (τ, y))) :=
    hfix _ hpO
  refine ⟨hσ.contDiffAt (hOo.mem_nhds hpO), fun s => hball (hval s), ?_, ?_⟩
  · intro h0 s
    have := congrArg (fun c : C(Time, E) => c s) heq
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, constOp_apply] at this
    rw [this, h0, zero_smul, add_zero]
  · intro hτ0
    have hxsrc : x ∈ (extChartAt 𝓘(ℝ, E) x0).source := by
      rw [extChartAt_source]
      exact hx.1
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    constructor
    · have h : σ (τ, y) ⟨0, h00⟩ = y := by
        have := congrArg (fun c : C(Time, E) => c ⟨0, h00⟩) heq
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, constOp_apply,
          integOp_apply] at this
        rw [this, intervalIntegral.integral_same, smul_zero, add_zero]
      rw [zero_div, extend_of_mem _ h00, h, hy]
      exact (extChartAt 𝓘(ℝ, E) x0).left_inv hxsrc
    · intro t ht
      have hτpos : 0 < |τ| := abs_pos.mpr hτ0
      have htτ : t / τ ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, ← abs_lt, abs_div, div_lt_one hτpos, abs_lt]
        exact ht
      have hmem : extend (σ (τ, y)) (t / τ) ∈ Metric.ball y0 r := hval _
      have hder := hasDerivAt_of_solution v hv.continuous hτ0 y (σ (τ, y)) heq t htτ
      rw [hagree _ hmem] at hder
      exact hasMFDerivAt_chart V x0 (fun t => extend (σ (τ, y)) (t / τ)) t (hball hmem) hder

set_option maxHeartbeats 4000000 in
include hV in
/-- **The global smooth flow** of a smooth vector field on a closed manifold. -/
theorem exists_flow : ∃ φ : ℝ → X → X, (∀ x, φ 0 x = x) ∧
    (∀ x, IsIntegralCurve (fun t => φ t x) V) ∧
    (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => φ z.1 z.2) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hV1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := hV.of_le (by exact_mod_cast le_top)
  choose δ U σ hδ hUo hxU hUs hloc using fun x0 => exists_local V hV x0
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ x => x, fun _ => rfl, fun x => (IsEmpty.false x).elim,
      fun _ _ x => (IsEmpty.false x).elim, fun z => (IsEmpty.false z.2).elim⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    exact ⟨i, hi⟩
  set ε : ℝ := T.inf' hTne δ / 2 with hε
  have hεpos : 0 < ε := by
    have : 0 < T.inf' hTne δ := (Finset.lt_inf'_iff hTne).mpr fun i _ => hδ i
    rw [hε]
    linarith
  have hshort : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ IsIntegralCurveOn γ V (Ioo (-ε) ε) := by
    intro x
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    have hεi : |ε| < δ i := by
      rw [abs_of_pos hεpos, hε]
      have := Finset.inf'_le δ hi
      linarith [hδ i]
    have h := (hloc i ε x hεi hxi).2.2.2 hεpos.ne'
    rw [abs_of_pos hεpos] at h
    exact ⟨_, h.1, h.2⟩
  have hlong := exists_isIntegralCurve_of_isIntegralCurveOn hV1 hεpos hshort
  choose γ hγ0 hγ using hlong
  set φ : ℝ → X → X := fun t x => γ x t with hφ
  have huniq : ∀ (u w : ℝ → X), IsIntegralCurve u V → IsIntegralCurve w V → u 0 = w 0 → u = w :=
    fun u w hu hw h => isIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hV1 hu hw h
  have hgroup : ∀ s t x, φ (s + t) x = φ s (φ t x) := by
    intro s t x
    have h1 : IsIntegralCurve (fun s => φ (s + t) x) V := (hγ x).comp_add t
    have h2 : IsIntegralCurve (fun s => φ s (φ t x)) V := hγ _
    have h0 : φ (0 + t) x = φ 0 (φ t x) := by
      rw [zero_add]
      exact (hγ0 _).symm
    exact congrFun (huniq _ _ h1 h2 h0) s
  refine ⟨φ, hγ0, hγ, hgroup, ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- smoothness for small times
  have hsmall : ∀ x0 : X, ∀ (t : ℝ) (x : X), |t| < δ x0 / 2 → x ∈ U x0 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => φ z.1 z.2) (t, x) := by
    intro x0 t x ht hx
    set c := extChartAt 𝓘(ℝ, E) x0 with hc
    set half : Time := ⟨1 / 2, hhalf⟩ with hhalfdef
    have hrep : ∀ (t' : ℝ) (x' : X), |t'| < δ x0 / 2 → x' ∈ U x0 →
        φ t' x' = c.symm (σ x0 (2 * t', c x') half) := by
      intro t' x' ht' hx'
      have h2 : |2 * t'| < δ x0 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hL := hloc x0 (2 * t') x' h2 hx'
      have hx's : x' ∈ c.source := by
        rw [hc, extChartAt_source]
        exact hUs x0 hx'
      by_cases h0 : t' = 0
      · have hval := hL.2.2.1 (by rw [h0, mul_zero]) half
        rw [hval]
        change φ t' x' = c.symm (c x')
        rw [c.left_inv hx's, h0]
        exact hγ0 x'
      · have h20 : 2 * t' ≠ 0 := mul_ne_zero two_ne_zero h0
        obtain ⟨hstart, hcurve⟩ := hL.2.2.2 h20
        have hpos : 0 < |2 * t'| := abs_pos.mpr h20
        have h0mem : (0 : ℝ) ∈ Ioo (-|2 * t'|) |2 * t'| := ⟨neg_lt_zero.mpr hpos, hpos⟩
        have htmem : t' ∈ Ioo (-|2 * t'|) |2 * t'| := by
          rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_pos.mpr h0]
        have heq := isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) h0mem hV1
          ((hγ x').isIntegralCurveOn _) hcurve ((hγ0 x').trans hstart.symm)
        have := heq htmem
        change φ t' x' = _ at this
        rw [this]
        have hdiv : t' / (2 * t') = 1 / 2 := by
          field_simp
          ring
        change c.symm (extend (σ x0 (2 * t', c x')) (t' / (2 * t'))) = _
        rw [hdiv, extend_of_mem _ hhalf]
    have h2 : |2 * t| < δ x0 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hL := hloc x0 (2 * t) x h2 hx
    have hxs : x ∈ (chartAt E x0).source := hUs x0 hx
    have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun z : ℝ × X => (2 * z.1, c z.2)) (t, x) := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ × X => 2 * z.1) (t, x) :=
        ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => 2 * s).contMDiff
          _).comp (t, x) contMDiffAt_fst
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun z : ℝ × X => c z.2) (t, x) :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) hxs).comp (t, x) contMDiffAt_snd
      exact h1.prod_mk_space h2
    have hmid : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p => σ x0 p half) (2 * t, c x) :=
      (((ContinuousMap.evalCLM ℝ half).contDiff.contDiffAt).comp _ hL.1).contMDiffAt
    have hout : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (σ x0 (2 * t, c x) half) :=
      (contMDiffOn_extChartAt_symm x0).contMDiffAt
        ((isOpen_extChartAt_target x0).mem_nhds (hL.2.1 half))
    have hcomp := hout.comp (t, x) (hmid.comp (t, x) hin)
    refine hcomp.congr_of_eventuallyEq ?_
    have hnhds : {z : ℝ × X | |z.1| < δ x0 / 2 ∧ z.2 ∈ U x0} ∈ 𝓝 (t, x) := by
      refine IsOpen.mem_nhds ?_ ⟨ht, hx⟩
      exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((hUo x0).preimage continuous_snd)
    filter_upwards [hnhds] with z hz
    exact hrep z.1 z.2 hz.1 hz.2
  -- a uniform time of smoothness
  set ε' : ℝ := T.inf' hTne δ / 2 with hε'
  have hε'pos : 0 < ε' := hεpos
  have huni : ∀ (t : ℝ) (x : X), |t| < ε' →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => φ z.1 z.2) (t, x) := by
    intro t x ht
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    refine hsmall i t x (ht.trans_le ?_) hxi
    have := Finset.inf'_le δ hi
    rw [hε']
    linarith
  rintro ⟨t0, x0⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|t0| / ε')
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hε'pos.le) hN
  have hsmallt : |t0 / N| < ε' := by
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos, mul_comm]
    exact (div_lt_iff₀ hε'pos).mp hN
  have hiter : ∀ (k : ℕ) (z : ℝ × X),
      (φ (z.1 / N))^[k] z.2 = φ (k * (z.1 / N)) z.2 := by
    intro k z
    induction k with
    | zero => simp [hφ, hγ0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← hgroup]
      congr 1
      push_cast
      ring
  have hpow : ∀ k : ℕ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × X => (φ (z.1 / N))^[k] z.2) (t0, x0) := by
    intro k
    induction k with
    | zero => exact contMDiffAt_snd
    | succ k ih =>
      have htime : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ × X => z.1 / N) (t0, x0) :=
        ((contDiff_id.div_const (N : ℝ) : ContDiff ℝ ∞ fun s : ℝ => s / N).contMDiff
          _).comp (t0, x0) contMDiffAt_fst
      have hpair := htime.prod_mk ih
      have hf := huni (t0 / N) ((φ (t0 / N))^[k] x0) hsmallt
      have := hf.comp (t0, x0) hpair
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact Function.iterate_succ_apply' _ _ _
  refine (hpow N).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change φ z.1 z.2 = (φ (z.1 / N))^[N] z.2
  rw [hiter N z]
  congr 1
  field_simp

end Flow

/-! ### The gradient on a closed symplectic manifold -/

section Gradient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
  (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)

/-- The derivative of the inverse chart. -/
def psi (p0 : X) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p0).symm y

theorem mfderiv_chart [IsManifold 𝓘(ℝ, E) ∞ X] (p0 q : X) (hq : q ∈ (chartAt E p0).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p0) q =
      tangentCoordChange 𝓘(ℝ, E) q p0 q := by
  rw [((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hq).mdifferentiableAt
    (by exact_mod_cast le_top)).mfderiv, tangentCoordChange_def]
  rfl

theorem psi_eq_within (p0 : X) (y : E) :
    psi p0 y = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p0).symm
      (range 𝓘(ℝ, E)) y := by
  unfold psi
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]

theorem psi_coord [IsManifold 𝓘(ℝ, E) ∞ X] (p0 : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) (H : E) :
    psi p0 y (tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p0).symm y) p0
      ((extChartAt 𝓘(ℝ, E) p0).symm y) H) = H := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hq : (extChartAt 𝓘(ℝ, E) p0).symm y ∈ (chartAt E p0).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) p0).map_target hy
  have h := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := p0) hy) H
  rw [← psi_eq_within, mfderiv_chart p0 _ hq] at h
  exact h

theorem psi_injective [IsManifold 𝓘(ℝ, E) ∞ X] (p0 : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) : Function.Injective (psi p0 y) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (x := p0) hy
  rw [← psi_eq_within] at hL
  intro a b hab
  rw [← hL] at hab
  exact L.injective hab

theorem coord_psi [IsManifold 𝓘(ℝ, E) ∞ X] (p0 : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) (w : E) :
    tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p0).symm y) p0
      ((extChartAt 𝓘(ℝ, E) p0).symm y) (psi p0 y w) = w :=
  psi_injective p0 y hy (psi_coord p0 y hy (psi p0 y w))

include hf in
/-- The derivative of a function in a chart, through the derivative of the inverse chart. -/
theorem fderiv_chart [IsManifold 𝓘(ℝ, E) ∞ X] (p0 : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) (w : E) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p0).symm) y w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f ((extChartAt 𝓘(ℝ, E) p0).symm y) (psi p0 y w) : ℝ) := by
  set c := extChartAt 𝓘(ℝ, E) p0 with hc
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p0).contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (c.symm y) :=
    (hf _).mdifferentiableAt (by exact_mod_cast le_top)
  have hcomp := mfderiv_comp y hfd hsymm
  rw [← mfderiv_eq_fderiv, hcomp]
  rfl

theorem chart_form_eq (p0 : X) (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) (v w : E) :
    letI := M.symp.manifold
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 y v w =
      M.symp.omega ((extChartAt 𝓘(ℝ, E) p0).symm y) (psi p0 y v) (psi p0 y w) := by
  letI := M.symp.manifold
  have h : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p0).symm
      (extChartAt 𝓘(ℝ, E) p0).target y = psi p0 y :=
    mfderivWithin_of_isOpen (isOpen_extChartAt_target p0) hy
  unfold AN.chartTwoForm
  dsimp only
  rw [h]
  rfl

set_option maxHeartbeats 4000000 in
include hf in
/-- The Hamiltonian vector field of a smooth function is smooth. -/
theorem contMDiff_hamiltonian :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, AN.hamiltonianField M.symp f x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro p0
  rw [Bundle.contMDiffAt_section]
  set c := extChartAt 𝓘(ℝ, E) p0 with hc
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p0 with he
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  set g : E → ℝ := f ∘ c.symm with hg
  have hgs : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p0))
  -- the form in the chart as a bilinear operator
  set B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    LinearMap.toContinuousLinearMap
      { toFun := fun a => LinearMap.toContinuousLinearMap
          ((M.symp.omega (c.symm y) (psi p0 y a)).comp (psi p0 y).toLinearMap)
        map_add' := fun a b => by
          refine ContinuousLinearMap.ext fun w => ?_
          change M.symp.omega (c.symm y) (psi p0 y (a + b)) (psi p0 y w) =
            M.symp.omega (c.symm y) (psi p0 y a) (psi p0 y w) +
              M.symp.omega (c.symm y) (psi p0 y b) (psi p0 y w)
          rw [map_add (psi p0 y)]
          exact DFunLike.congr_fun (map_add (M.symp.omega (c.symm y)) _ _) _
        map_smul' := fun k a => by
          refine ContinuousLinearMap.ext fun w => ?_
          change M.symp.omega (c.symm y) (psi p0 y (k • a)) (psi p0 y w) =
            k • M.symp.omega (c.symm y) (psi p0 y a) (psi p0 y w)
          rw [_root_.map_smul (psi p0 y)]
          exact DFunLike.congr_fun (_root_.map_smul (M.symp.omega (c.symm y)) _ _) _ } with hB
  have hBapply : ∀ y a b, B y a b = M.symp.omega (c.symm y) (psi p0 y a) (psi p0 y b) := by
    intro y a b
    rw [hB]
    rfl
  have hBs : ContDiffOn ℝ ∞ B c.target := by
    refine contDiffOn_clm_apply.mpr fun a => contDiffOn_clm_apply.mpr fun b => ?_
    refine (M.symp.smooth p0 a b).congr fun y hy => ?_
    rw [hBapply, chart_form_eq M p0 y hy]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hinv : ∀ y ∈ c.target, ∃ L : E ≃L[ℝ] (E →L[ℝ] ℝ), (L : E →L[ℝ] (E →L[ℝ] ℝ)) = B y := by
    intro y hy
    have hinj : Function.Injective (B y).toLinearMap := by
      refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
      have h1 : ∀ w : TangentSpace 𝓘(ℝ, E) (c.symm y),
          M.symp.omega (c.symm y) (psi p0 y a) w = 0 := by
        intro w
        have h := DFunLike.congr_fun ha (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w)
        change B y a (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w) = 0 at h
        rw [hBapply] at h
        have hw : psi p0 y (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w) = w :=
          psi_coord p0 y hy w
        rwa [hw] at h
      have h2 : psi p0 y a = 0 := M.symp.nondegenerate (c.symm y) _ h1
      exact psi_injective p0 y hy (h2.trans (map_zero (psi p0 y)).symm)
    exact ⟨(LinearMap.linearEquivOfInjective (B y).toLinearMap hinj hdim).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  set W : E → E := fun y => (B y).inverse (fderiv ℝ g y) with hW
  have hWs : ∀ y ∈ c.target, ContDiffAt ℝ ∞ W y := by
    intro y hy
    obtain ⟨L, hL⟩ := hinv y hy
    have h1 : ContDiffAt ℝ ∞ (fun y => (B y).inverse) y := by
      have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) L
      rw [hL] at h
      exact h.comp y (hBs.contDiffAt (hopen.mem_nhds hy))
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ g) y :=
      (hgs.contDiffAt (hopen.mem_nhds hy)).fderiv_right (by exact_mod_cast le_rfl)
    exact h1.clm_apply h2
  have hkey : ∀ y ∈ c.target,
      (e ⟨c.symm y, AN.hamiltonianField M.symp f (c.symm y)⟩).2 = W y := by
    intro y hy
    set H := AN.hamiltonianField M.symp f (c.symm y) with hH
    set w : E := tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) H with hw
    have hsw : psi p0 y w = H := psi_coord p0 y hy H
    have hBw : B y w = fderiv ℝ g y := by
      refine ContinuousLinearMap.ext fun b => ?_
      rw [hBapply, hsw, hH, AN.hamiltonianField_spec]
      exact (fderiv_chart f hf p0 y hy b).symm
    have hWw : W y = w := by
      obtain ⟨L, hL⟩ := hinv y hy
      change (B y).inverse (fderiv ℝ g y) = w
      rw [← hBw, ← hL, ContinuousLinearMap.inverse_equiv]
      exact L.symm_apply_apply w
    rw [hWw]
    rfl
  have hp0 : p0 ∈ (chartAt E p0).source := mem_chart_source E p0
  have hev : (fun x => (e ⟨x, AN.hamiltonianField M.symp f x⟩).2) =ᶠ[𝓝 p0] W ∘ c := by
    filter_upwards [(chartAt E p0).open_source.mem_nhds hp0] with x hx
    have hxs : x ∈ c.source := by
      rw [hc, extChartAt_source]
      exact hx
    have h := hkey (c x) (c.map_source hxs)
    rw [c.left_inv hxs] at h
    exact h
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hWs _ (mem_extChartAt_target p0)).contMDiffAt.comp p0 contMDiffAt_extChartAt

include hf in
/-- The gradient of a smooth function is a smooth vector field. -/
theorem contMDiff_gradient :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, MC.gradient J f x⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
  J.val.ac.smooth (fun x => AN.hamiltonianField M.symp f x) (contMDiff_hamiltonian M f hf)

include J hf in
theorem gradient_eq_zero_iff (p : X) :
    MC.gradient J f p = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p = 0 := by
  have hH : MC.gradient J f p = 0 ↔ AN.hamiltonianField M.symp f p = 0 := by
    unfold MC.gradient
    constructor
    · intro h
      have := J.val.ac.sq p (AN.hamiltonianField M.symp f p)
      rw [h, map_zero] at this
      exact neg_eq_zero.mp this.symm
    · intro h
      rw [h, map_zero]
  rw [hH]
  unfold AN.hamiltonianField
  rw [LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h
    exact ContinuousLinearMap.coe_injective (h.trans (by simp))
  · intro h
    rw [h]
    rfl

include J hf in
theorem mem_criticalLocus_iff (p : X) :
    p ∈ criticalLocus E f ↔ MC.gradient J f p = 0 := by
  rw [gradient_eq_zero_iff M J f hf]
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p =
      fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) := by
    rw [((hf p).mdifferentiableAt (by exact_mod_cast le_top)).mfderiv,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  unfold criticalLocus
  rw [mem_setOf_eq, h]

/-! ### Gradient lines -/

theorem gradientLine_iff (u : ℝ → X) : gradientLine J f u ↔ IsIntegralCurve u (MC.gradient J f) := by
  refine forall_congr' fun s => ?_
  constructor
  · rintro ⟨h1, h2⟩
    have h := h1.hasMFDerivAt
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s =
        (1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (u s)) := by
      refine ContinuousLinearMap.ext_ring ?_
      exact h2.trans (one_smul ℝ (MC.gradient J f (u s))).symm
    rwa [e] at h
  · intro h
    refine ⟨h.mdifferentiableAt, ?_⟩
    rw [h.mfderiv]
    exact one_smul ℝ (MC.gradient J f (u s))

theorem comp_neg_mfderiv (w : ℝ → X) (s : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) w (-s)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => w (-t)) s ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => w (-t)) s (1 : ℝ) =
        -(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) w (-s) (1 : ℝ)) := by
  have hn : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) s :=
    (differentiable_neg s).mdifferentiableAt
  refine ⟨h.comp s hn, ?_⟩
  have hc := mfderiv_comp s h hn
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (w ∘ fun t : ℝ => -t) s (1 : ℝ) = _
  rw [hc]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) s (1 : ℝ) = (-1 : ℝ) := by
    rw [mfderiv_eq_fderiv, fderiv_neg, fderiv_id']
    rfl
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) w (-s)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) s (1 : ℝ)) = _
  rw [h1]
  exact map_neg _ _

theorem descent_iff (u : ℝ → X) : descentLine J f u ↔ gradientLine J f (fun t => u (-t)) := by
  constructor
  · intro h s
    obtain ⟨hd, he⟩ := h (-s)
    obtain ⟨h1, h2⟩ := comp_neg_mfderiv u s hd
    refine ⟨h1, ?_⟩
    rw [h2, he]
    exact neg_neg _
  · intro h s
    obtain ⟨hd, he⟩ := h (-s)
    have e : u = fun t => (fun t => u (-t)) (-t) := funext fun t => by simp
    obtain ⟨h1, h2⟩ := comp_neg_mfderiv (fun t => u (-t)) s hd
    rw [← e] at h1 h2
    refine ⟨h1, ?_⟩
    refine h2.trans ?_
    rw [he]
    exact congrArg (fun t => (-MC.gradient J f (u t) : E)) (neg_neg s)

/-! ### Finiteness of the critical locus -/

set_option maxHeartbeats 4000000 in
include M in
theorem finite_criticalLocus (hM : IsMorse E f) : (criticalLocus E f).Finite := by
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf := hM.1
  have hchart : ∀ p0 : X, ∀ y ∈ (extChartAt 𝓘(ℝ, E) p0).target,
      ((extChartAt 𝓘(ℝ, E) p0).symm y ∈ criticalLocus E f ↔
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p0).symm) y = 0) := by
    intro p0 y hy
    set c := extChartAt 𝓘(ℝ, E) p0 with hc
    have hcrit : c.symm y ∈ criticalLocus E f ↔
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (c.symm y) = 0 := by
      have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (c.symm y) =
          fderiv ℝ (fun v : E => f ((chartAt E (c.symm y)).symm v))
            (chartAt E (c.symm y) (c.symm y)) := by
        rw [((hf _).mdifferentiableAt (by exact_mod_cast le_top)).mfderiv,
          ModelWithCorners.range_eq_univ, fderivWithin_univ]
        rfl
      unfold criticalLocus
      rw [mem_setOf_eq, h]
    rw [hcrit]
    constructor
    · intro h
      refine ContinuousLinearMap.ext fun w => ?_
      rw [fderiv_chart f hf p0 y hy w, ← hc, h]
      rfl
    · intro h
      refine ContinuousLinearMap.ext fun w => ?_
      have h1 := fderiv_chart f hf p0 y hy
        (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w)
      have h2 : psi p0 y (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w) = w :=
        psi_coord p0 y hy w
      rw [← hc, h, h2] at h1
      exact h1.symm
  have hgs : ∀ p0 : X, ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p0).symm)
      (extChartAt 𝓘(ℝ, E) p0).target := fun p0 =>
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p0))
  have hclosed : IsClosed (criticalLocus E f) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    set c := extChartAt 𝓘(ℝ, E) p with hc
    have hpt : c p ∈ c.target := mem_extChartAt_target p
    have hne : fderiv ℝ (f ∘ c.symm) (c p) ≠ 0 := by
      intro h
      have := (hchart p (c p) hpt).mpr h
      rw [← hc, extChartAt_to_inv] at this
      exact hp this
    have hcont : ContinuousOn (fderiv ℝ (f ∘ c.symm)) c.target :=
      (hgs p).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target p)
        (by exact_mod_cast le_top)
    have h1a : ∀ᶠ y in 𝓝 (c p), y ∈ c.target := (isOpen_extChartAt_target p).mem_nhds hpt
    have h1b : ∀ᶠ y in 𝓝 (c p), fderiv ℝ (f ∘ c.symm) y ≠ 0 :=
      (hcont.continuousAt ((isOpen_extChartAt_target p).mem_nhds hpt)).eventually_ne hne
    have h1 : ∀ᶠ y in 𝓝 (c p), y ∈ c.target ∧ fderiv ℝ (f ∘ c.symm) y ≠ 0 := h1a.and h1b
    have h2 := (continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).eventually h1
    filter_upwards [h2, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p] with x hx hxs
    intro hxc
    have := (hchart p (c x) hx.1).mp (by rw [← hc, c.left_inv hxs]; exact hxc)
    exact hx.2 this
  have hiso : ∀ p ∈ criticalLocus E f, ∃ U ∈ 𝓝 p, ∀ x ∈ U, x ∈ criticalLocus E f → x = p := by
    intro p hp
    set c := extChartAt 𝓘(ℝ, E) p with hc
    have hpt : c p ∈ c.target := mem_extChartAt_target p
    set dg := fderiv ℝ (f ∘ c.symm) with hdg
    have hdgs : ContDiffAt ℝ ∞ dg (c p) :=
      ((hgs p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hpt)).fderiv_right
        (by exact_mod_cast le_rfl)
    have h0 : dg (c p) = 0 := (hchart p (c p) hpt).mp (by rw [← hc, extChartAt_to_inv]; exact hp)
    have hinj : Function.Injective (fderiv ℝ dg (c p)) := hM.2 p hp
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
        Subspace.dual_finrank_eq]
    set L : E ≃L[ℝ] (E →L[ℝ] ℝ) := (LinearMap.linearEquivOfInjective
      (fderiv ℝ dg (c p)).toLinearMap hinj hdim).toContinuousLinearEquiv with hL
    have hLc : (L : E →L[ℝ] (E →L[ℝ] ℝ)) = fderiv ℝ dg (c p) :=
      ContinuousLinearMap.ext fun _ => rfl
    have hstrict : HasStrictFDerivAt dg (L : E →L[ℝ] (E →L[ℝ] ℝ)) (c p) := by
      refine hdgs.hasStrictFDerivAt' ?_ (by exact_mod_cast le_top)
      rw [hLc]
      exact (hdgs.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have h1 : ∀ᶠ y in 𝓝 (c p), dg y = 0 → y = c p := by
      have hl := hstrict.eventually_left_inverse
      have hp0 := hl.self_of_nhds
      filter_upwards [hl] with y hy hzero
      rw [← hy, hzero, ← h0, hp0]
    have h2 := (continuousAt_extChartAt (I := 𝓘(ℝ, E)) p).eventually h1
    refine ⟨_, Filter.inter_mem h2 (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p), ?_⟩
    rintro x ⟨hx, hxs⟩ hxc
    have hz : dg (c x) = 0 :=
      (hchart p (c x) (c.map_source hxs)).mp (by rw [← hc, c.left_inv hxs]; exact hxc)
    have := hx hz
    exact c.injOn hxs (mem_extChartAt_source p) this
  choose! U hU hUiso using hiso
  obtain ⟨T, hT, hcov⟩ := hclosed.isCompact.elim_nhds_subcover U hU
  refine T.finite_toSet.subset fun x hx => ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov hx)
  rw [hUiso p (hT p hp) x hxp hx]
  exact hp

end Gradient

/-! ### The statement -/

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      FlowStatement M ∧ (∀ f : X → ℝ, IsMorse E f → (criticalLocus E f).Finite) ∧
      ∀ (J : CompatibleJ M) (f : X → ℝ), InvariantCylinderStatement J f := by
  intro E _ _ X _ _ M
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine ⟨?_, fun f hf => finite_criticalLocus M f hf, ?_⟩
  · intro J f hf
    have hX := contMDiff_gradient M J f hf
    have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun x => (⟨x, MC.gradient J f x⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
      hX.of_le (by exact_mod_cast le_top)
    obtain ⟨φ, h0, hφ, hgroup, hs⟩ := exists_flow (MC.gradient J f) hX
    have huniq : ∀ (u w : ℝ → X), IsIntegralCurve u (MC.gradient J f) →
        IsIntegralCurve w (MC.gradient J f) → u 0 = w 0 → u = w :=
      fun u w hu hw h => isIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hX1 hu hw h
    have hline : ∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u →
        ∀ t, F.act t (u 0) = u t := by
      intro F u hu t
      exact congrFun (huniq (fun s => F.act s (u 0)) u
        ((gradientLine_iff M J f _).mp (F.solves _)) ((gradientLine_iff M J f _).mp hu)
        (F.initial _)) t
    refine ⟨⟨⟨φ, h0, hgroup, hs, fun x => (gradientLine_iff M J f _).mpr (hφ x)⟩⟩, hline,
      descent_iff M J f, ?_⟩
    intro F p
    rw [mem_criticalLocus_iff M J f hf]
    constructor
    · intro hp t
      have hc : gradientLine J f (fun _ => p) := fun s => by
        refine ⟨mdifferentiableAt_const, ?_⟩
        rw [mfderiv_const, hp]
        rfl
      exact hline F (fun _ => p) hc t
    · intro h
      have hsol := F.solves p
      have e : (fun s => F.act s p) = fun _ => p := funext h
      rw [e] at hsol
      have h2 := (hsol 0).2
      rw [mfderiv_const] at h2
      exact h2.symm
  · intro J f u hu
    have e : cylinderMap u = (fun x => u 0 x) ∘ Prod.snd := funext fun p => hu p.1 p.2
    constructor
    · intro h s
      obtain ⟨hd, _, h1⟩ := h 0 s
      have hv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun x => u 0 x) s := by
        have hin : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
            (fun x : ℝ => ((0 : ℝ), x)) s :=
          mdifferentiableAt_const.prod_mk mdifferentiableAt_id
        exact hd.comp s hin
      refine ⟨hv, ?_⟩
      have hder : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (cylinderMap u) (0, s)
          ((0, 1) : ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun x => u 0 x) s (1 : ℝ) := by
        rw [e, mfderiv_comp ((0 : ℝ), s) (by exact hv) mdifferentiableAt_snd, mfderiv_snd]
        rfl
      rw [hder] at h1
      exact (invariantGraph_iff J f (u 0 s) _).mp h1
    · intro h t s
      obtain ⟨hv, hder⟩ := h s
      have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
          ((fun x => u 0 x) ∘ Prod.snd) (t, s) :=
        MDifferentiableAt.comp (t, s) (by exact hv) mdifferentiableAt_snd
      have hm : ∀ a : ℝ × ℝ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (cylinderMap u) (t, s) a =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun x => u 0 x) s a.2 := by
        intro a
        rw [e, mfderiv_comp (t, s) (by exact hv) mdifferentiableAt_snd, mfderiv_snd]
        rfl
      refine ⟨e ▸ hd, ?_, ?_⟩
      · rw [hm]
        exact map_zero _
      · rw [hm, hu t s]
        exact (invariantGraph_iff J f (u 0 s) _).mpr hder

end ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
