import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Riemann–Roch, the case `D = 0`: constants and holomorphic differentials

Holomorphic functions on a compact connected Riemann surface are constant (maximum principle), so
`diffSpace M 0 0` is one dimensional.  Holomorphic `1`-forms make up a finite dimensional space:
take finitely many chart discs `|z - z₀| ≤ 2r` whose discs of half the radius cover `M`.  A form
vanishing to order `N` at all the centres is, by the Schwarz lemma, at most `2⁻ᴺ` times its maximum
on the discs of half the radius, and the changes of charts have bounded derivatives, so it vanishes
when `N` is large.

References: O. Forster, *Lectures on Riemann Surfaces*, §§2 and 14; F. Knöppel, *Riemann
Surfaces*, TU Berlin, 2020, §9.2.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch

/-! ### Iterated difference quotients at a point -/

section Jets

variable {U : Set ℂ} {z₀ : ℂ} {f g : ℂ → ℂ}

theorem differentiableOn_iterate_dslope (hU : IsOpen U) (hz : z₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ ((fun h => dslope h z₀)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Complex.differentiableOn_dslope (hU.mem_nhds hz)).mpr ih

theorem eqOn_dslope (hU : IsOpen U) (hz : z₀ ∈ U) (h : EqOn f g U) :
    EqOn (dslope f z₀) (dslope g z₀) U := by
  intro z hzU
  rcases eq_or_ne z z₀ with e | hne
  · rw [e, dslope_same, dslope_same]
    exact (h.eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, h hzU, h hz]

theorem dslope_add_apply (hf : DifferentiableAt ℂ f z₀) (hg : DifferentiableAt ℂ g z₀)
    (z : ℂ) : dslope (fun w => f w + g w) z₀ z = dslope f z₀ z + dslope g z₀ z := by
  rcases eq_or_ne z z₀ with e | hne
  · rw [e, dslope_same, dslope_same, dslope_same]
    exact deriv_add hf hg
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field,
      slope_def_field, slope_def_field]
    ring

theorem dslope_mul_apply (c : ℂ) (hf : DifferentiableAt ℂ f z₀) (z : ℂ) :
    dslope (fun w => c * f w) z₀ z = c * dslope f z₀ z := by
  rcases eq_or_ne z z₀ with e | hne
  · rw [e, dslope_same, dslope_same]
    exact deriv_const_mul c hf
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]
    ring

theorem iterate_dslope_add (hU : IsOpen U) (hz : z₀ ∈ U) (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (n : ℕ) :
    EqOn ((fun h => dslope h z₀)^[n] (fun w => f w + g w))
      (fun w => (fun h => dslope h z₀)^[n] f w + (fun h => dslope h z₀)^[n] g w) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro z hzU
    simp only [Function.iterate_succ_apply']
    rw [eqOn_dslope hU hz ih hzU]
    exact dslope_add_apply
      ((differentiableOn_iterate_dslope hU hz hf n).differentiableAt (hU.mem_nhds hz))
      ((differentiableOn_iterate_dslope hU hz hg n).differentiableAt (hU.mem_nhds hz)) z

theorem iterate_dslope_mul (c : ℂ) (hU : IsOpen U) (hz : z₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    EqOn ((fun h => dslope h z₀)^[n] (fun w => c * f w))
      (fun w => c * (fun h => dslope h z₀)^[n] f w) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro z hzU
    simp only [Function.iterate_succ_apply']
    rw [eqOn_dslope hU hz ih hzU]
    exact dslope_mul_apply c
      ((differentiableOn_iterate_dslope hU hz hf n).differentiableAt (hU.mem_nhds hz)) z

/-- A function whose first `N` Taylor coefficients vanish is divisible by `(z - z₀)^N`. -/
theorem eq_pow_mul_iterate_dslope (N : ℕ)
    (h : ∀ n < N, (fun h => dslope h z₀)^[n] f z₀ = 0) (z : ℂ) :
    f z = (z - z₀) ^ N * (fun h => dslope h z₀)^[N] f z := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := ih fun n hn => h n (Nat.lt_succ_of_lt hn)
    have h2 : (z - z₀) * dslope ((fun h => dslope h z₀)^[N] f) z₀ z =
        (fun h => dslope h z₀)^[N] f z - (fun h => dslope h z₀)^[N] f z₀ := by
      simpa only [smul_eq_mul] using sub_smul_dslope ((fun h => dslope h z₀)^[N] f) z₀ z
    rw [h N (Nat.lt_succ_self N), sub_zero] at h2
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, h2]
    exact h1

/-- The Schwarz lemma for a zero of order `N`. -/
theorem norm_le_of_jets_eq_zero (hU : IsOpen U) {r A : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ (2 * r) ⊆ U) (hf : DifferentiableOn ℂ f U) (N : ℕ)
    (hj : ∀ n < N, (fun h => dslope h z₀)^[n] f z₀ = 0)
    (hA : ∀ z ∈ closedBall z₀ (2 * r), ‖f z‖ ≤ A) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖f z‖ ≤ A * (1 / 2) ^ N := by
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have hz₀ : z₀ ∈ U := hsub (mem_closedBall_self h2r.le)
  set G := (fun h => dslope h z₀)^[N] f with hGdef
  have hG : DifferentiableOn ℂ G U := differentiableOn_iterate_dslope hU hz₀ hf N
  have hfG : ∀ w, ‖f w‖ = ‖w - z₀‖ ^ N * ‖G w‖ := fun w => by
    conv_lhs => rw [eq_pow_mul_iterate_dslope N hj w]
    rw [norm_mul, norm_pow]
  have hsphere : ∀ w ∈ frontier (ball z₀ (2 * r)), ‖G w‖ ≤ A / (2 * r) ^ N := by
    intro w hw
    rw [frontier_ball z₀ h2r.ne', mem_sphere_iff_norm] at hw
    rw [le_div_iff₀ (pow_pos h2r N), mul_comm, ← hw, ← hfG]
    exact hA w (mem_closedBall_iff_norm.mpr hw.le)
  have hmax : ‖G z‖ ≤ A / (2 * r) ^ N := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hG.mono (ball_subset_closedBall.trans hsub),
        hG.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩ hsphere ?_
    rw [closure_ball z₀ h2r.ne']
    exact closedBall_subset_closedBall (by linarith) hz
  have hzr : ‖z - z₀‖ ≤ r := mem_closedBall_iff_norm.mp hz
  calc ‖f z‖ = ‖z - z₀‖ ^ N * ‖G z‖ := hfG z
    _ ≤ r ^ N * (A / (2 * r) ^ N) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr N) hmax (norm_nonneg _)
        (pow_nonneg hr.le N)
    _ = A * (1 / 2) ^ N := by
      rw [mul_pow, div_pow, one_pow]
      field_simp
      ring

end Jets

/-! ### Changes of charts -/

section Charts

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The change of charts from the chart at `p` to the chart at `j`. -/
def chartTrans (p j : M) (z : ℂ) : ℂ := chartAt ℂ j ((chartAt ℂ p).symm z)

/-- Where the change of charts is defined. -/
def chartDom (p j : M) : Set ℂ :=
  (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (chartAt ℂ j).source

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem isOpen_chartDom (p j : M) : IsOpen (chartDom p j) :=
  (chartAt ℂ p).isOpen_inter_preimage_symm (chartAt ℂ j).open_source

theorem differentiableAt_chartTrans {p j : M} {z : ℂ} (hz : z ∈ chartDom p j) :
    DifferentiableAt ℂ (chartTrans p j) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm z :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hz.1
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ j) ((chartAt ℂ p).symm z) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ j) hz.2
  exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp z h1)

theorem analyticAt_chartTrans {p j : M} {z : ℂ} (hz : z ∈ chartDom p j) :
    AnalyticAt ℂ (chartTrans p j) z :=
  DifferentiableOn.analyticAt
    (fun _ hw => (differentiableAt_chartTrans hw).differentiableWithinAt)
    ((isOpen_chartDom p j).mem_nhds hz)

theorem analyticAt_deriv_chartTrans {p j : M} {z : ℂ} (hz : z ∈ chartDom p j) :
    AnalyticAt ℂ (deriv (chartTrans p j)) z :=
  AnalyticOnNhd.deriv (s := chartDom p j) (fun _ hw => analyticAt_chartTrans hw) z hz

/-- The coefficient of a `1`-differential in the chart at `p`. -/
def formCoeff (q : M → ℂ) (p : M) (z : ℂ) : ℂ := q ((chartAt ℂ p).symm z) * chartFactor M p z

theorem formCoeff_trans {p j : M} {z : ℂ} (hz : z ∈ chartDom p j) (q : M → ℂ) :
    formCoeff q p z = formCoeff q j (chartTrans p j z) * deriv (chartTrans p j) z := by
  set u := (chartAt ℂ p).symm z with hu
  have hjz : (chartAt ℂ j).symm (chartTrans p j z) = u := (chartAt ℂ j).left_inv hz.2
  have htj : chartTrans p j z ∈ chartDom j u := by
    refine ⟨(chartAt ℂ j).map_source hz.2, ?_⟩
    show (chartAt ℂ j).symm (chartTrans p j z) ∈ (chartAt ℂ u).source
    rw [hjz]
    exact mem_chart_source ℂ u
  have heq : chartTrans p u =ᶠ[𝓝 z] chartTrans j u ∘ chartTrans p j := by
    filter_upwards [(isOpen_chartDom p j).mem_nhds hz] with w hw
    show chartAt ℂ u ((chartAt ℂ p).symm w) =
      chartAt ℂ u ((chartAt ℂ j).symm (chartAt ℂ j ((chartAt ℂ p).symm w)))
    rw [(chartAt ℂ j).left_inv hw.2]
  have h1 : chartFactor M p z = deriv (chartTrans p u) z := rfl
  have h2 : chartFactor M j (chartTrans p j z) =
      deriv (chartTrans j u) (chartTrans p j z) := by
    rw [← hjz]
    rfl
  unfold formCoeff
  rw [h1, h2, hjz, ← hu, heq.deriv_eq,
    deriv_comp z (differentiableAt_chartTrans htj) (differentiableAt_chartTrans hz), mul_assoc]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem formCoeff_self (q : M → ℂ) (y : M) : formCoeff q y (chartAt ℂ y y) = q y := by
  have h : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h1 : chartFactor M y (chartAt ℂ y y) = deriv (chartTrans y y) (chartAt ℂ y y) := by
    unfold chartFactor
    rw [h]
    rfl
  have h2 : chartTrans y y =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
    exact (chartAt ℂ y).right_inv hw
  unfold formCoeff
  rw [h, h1, h2.deriv_eq, deriv_id, mul_one]

/-- The coefficients of a holomorphic `1`-form are holomorphic on the whole chart. -/
theorem analyticAt_formCoeff {q : M → ℂ} (hq : q ∈ diffSpace M 1 (0 : M → ℤ)) {p : M} {z : ℂ}
    (hz : z ∈ (chartAt ℂ p).target) : AnalyticAt ℂ (formCoeff q p) z := by
  set y := (chartAt ℂ p).symm z with hy
  obtain ⟨h, hh, e⟩ := hq y
  have hzy : z ∈ chartDom p y := ⟨hz, by rw [mem_preimage, ← hy]; exact mem_chart_source ℂ y⟩
  have hτ : chartTrans p y z = chartAt ℂ y y := by rw [chartTrans, ← hy]
  have hyh : formCoeff q y =ᶠ[𝓝 (chartTrans p y z)] h := by
    rw [hτ]
    filter_upwards [e] with w hw
    simpa only [formCoeff, pow_one, Pi.zero_apply, neg_zero, zpow_zero, one_mul] using hw
  have hev : (fun w => h (chartTrans p y w) * deriv (chartTrans p y) w) =ᶠ[𝓝 z]
      formCoeff q p := by
    have hc := (analyticAt_chartTrans hzy).continuousAt
    filter_upwards [(isOpen_chartDom p y).mem_nhds hzy, hc.tendsto.eventually hyh] with w hw hw'
    rw [formCoeff_trans hw, hw']
  refine AnalyticAt.congr ?_ hev
  have hh' : AnalyticAt ℂ h (chartTrans p y z) := by rwa [hτ]
  exact (hh'.comp (analyticAt_chartTrans hzy)).mul (analyticAt_deriv_chartTrans hzy)

theorem differentiableOn_formCoeff {q : M → ℂ} (hq : q ∈ diffSpace M 1 (0 : M → ℤ)) (p : M) :
    DifferentiableOn ℂ (formCoeff q p) (chartAt ℂ p).target :=
  fun _ hz => (analyticAt_formCoeff hq hz).differentiableAt.differentiableWithinAt

/-! ### Holomorphic functions -/

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem one_mem_diffSpace : (fun _ : M => (1 : ℂ)) ∈ diffSpace M 0 (0 : M → ℤ) :=
  fun _ => ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun _ => by simp⟩

theorem exists_const_of_mem [CompactSpace M] [ConnectedSpace M] {q : M → ℂ}
    (hq : q ∈ diffSpace M 0 (0 : M → ℤ)) : ∃ c : ℂ, q = Function.const M c := by
  have hd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q := by
    intro p
    obtain ⟨h, hh, e⟩ := hq p
    have heq : q =ᶠ[𝓝 p] h ∘ chartAt ℂ p := by
      have hc := (chartAt ℂ p).continuousAt (mem_chart_source ℂ p)
      filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p),
        hc.tendsto.eventually e] with y hy hey
      simpa only [pow_zero, mul_one, Pi.zero_apply, neg_zero, zpow_zero, one_mul,
        (chartAt ℂ p).left_inv hy] using hey
    have hm : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (h ∘ chartAt ℂ p) p :=
      hh.differentiableAt.mdifferentiableAt.comp p
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (mem_chart_source ℂ p))
    exact hm.congr_of_eventuallyEq heq
  exact hd.exists_eq_const_of_compactSpace

/-! ### Holomorphic forms -/

theorem finiteDimensional_forms [T2Space M] [CompactSpace M] :
    FiniteDimensional ℂ (diffSpace M 1 (0 : M → ℤ)) := by
  have hr : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ p p) (2 * r) ⊆ (chartAt ℂ p).target := by
    intro p
    obtain ⟨ε, hε, h⟩ :=
      Metric.isOpen_iff.mp (chartAt ℂ p).open_target _ (mem_chart_target ℂ p)
    exact ⟨ε / 3, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
  choose r hr0 hr using hr
  have hsub : ∀ p : M, closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target := fun p =>
    (closedBall_subset_closedBall (by linarith [hr0 p])).trans (hr p)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) (r p))
    (fun p => (chartAt ℂ p).isOpen_inter_preimage isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_chart_source ℂ y, mem_ball_self (hr0 y)⟩)
  have hcover : ∀ y : M, ∃ j ∈ S, y ∈ (chartAt ℂ j).source ∧
      chartAt ℂ j y ∈ ball (chartAt ℂ j j) (r j) := by
    intro y
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
    exact ⟨j, hj, hy.1, hy.2⟩
  have hK : ∀ j : M,
      IsCompact ((chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) (r j)) := fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ j).continuousOn_symm.mono (hsub j))
  have hKsub : ∀ j : M,
      (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) (r j) ⊆ (chartAt ℂ j).source := by
    rintro j _ ⟨w, hw, rfl⟩
    exact (chartAt ℂ j).map_target (hsub j hw)
  have hbd : ∀ p j : M, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (chartAt ℂ p p) (2 * r p),
      (chartAt ℂ p).symm z ∈ (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) (r j) →
        ‖deriv (chartTrans p j) z‖ ≤ C := by
    intro p j
    have hc : IsCompact (closedBall (chartAt ℂ p p) (2 * r p) ∩
        (chartAt ℂ p).symm ⁻¹' ((chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) (r j))) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (((chartAt ℂ p).continuousOn_symm.mono (hr p)).preimage_isClosed_of_isClosed
          isClosed_ball (hK j).isClosed) inter_subset_left
    have hcont : ContinuousOn (deriv (chartTrans p j)) (closedBall (chartAt ℂ p p) (2 * r p) ∩
        (chartAt ℂ p).symm ⁻¹' ((chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) (r j))) := by
      intro z hz
      have hzd : z ∈ chartDom p j := ⟨hr p hz.1, hKsub j hz.2⟩
      exact (analyticAt_deriv_chartTrans hzd).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _, fun z hz hzj => (hC z ⟨hz, hzj⟩).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbd
  set Cmax := ∑ p ∈ S, ∑ j ∈ S, C p j with hCmax
  have hCmax0 : 0 ≤ Cmax :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => hC0 p j
  have hCle : ∀ p ∈ S, ∀ j ∈ S, C p j ≤ Cmax := fun p hp j hj =>
    (Finset.single_le_sum (fun j _ => hC0 p j) hj).trans
      (Finset.single_le_sum (f := fun p => ∑ j ∈ S, C p j)
        (fun p _ => Finset.sum_nonneg fun j _ => hC0 p j) hp)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (Cmax + 1) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmallN : Cmax * (1 / 2) ^ N < 1 := by
    have h1 : (Cmax + 1) * (1 / 2) ^ N < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hN
      rwa [mul_comm]
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    nlinarith
  have htarget : ∀ p : M, chartAt ℂ p p ∈ (chartAt ℂ p).target := fun p => mem_chart_target ℂ p
  let L : diffSpace M 1 (0 : M → ℤ) →ₗ[ℂ] (S → Fin N → ℂ) :=
    { toFun := fun q p n =>
        (fun h => dslope h (chartAt ℂ (p : M) p))^[(n : ℕ)] (formCoeff q.1 p)
          (chartAt ℂ (p : M) p)
      map_add' := fun q q' => by
        funext p n
        have h : formCoeff (q + q').1 (p : M) =
            fun w => formCoeff q.1 p w + formCoeff q'.1 p w := by
          funext w
          simp only [formCoeff, Submodule.coe_add, Pi.add_apply, add_mul]
        simp only [Pi.add_apply, h]
        exact iterate_dslope_add (chartAt ℂ (p : M)).open_target (htarget p)
          (differentiableOn_formCoeff q.2 p) (differentiableOn_formCoeff q'.2 p) n (htarget p)
      map_smul' := fun c q => by
        funext p n
        have h : formCoeff (c • q).1 (p : M) = fun w => c * formCoeff q.1 p w := by
          funext w
          simp only [formCoeff, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]
        exact iterate_dslope_mul c (chartAt ℂ (p : M)).open_target (htarget p)
          (differentiableOn_formCoeff q.2 p) n (htarget p) }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).mpr fun q hq => ?_)
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨j, hj, hyj, hyb⟩ := hcover y
  set T := ⋃ p ∈ S, (fun z => ‖formCoeff q.1 p z‖) '' closedBall (chartAt ℂ p p) (2 * r p)
    with hT
  have hTc : IsCompact T := S.finite_toSet.isCompact_biUnion fun p _ =>
    (isCompact_closedBall _ _).image_of_continuousOn
      (((differentiableOn_formCoeff q.2 p).continuousOn.mono (hr p)).norm)
  have hTne : T.Nonempty :=
    ⟨‖formCoeff q.1 j (chartAt ℂ j j)‖, mem_biUnion hj
      (mem_image_of_mem _ (mem_closedBall_self (by linarith [hr0 j])))⟩
  obtain ⟨A, hAT, hAmax⟩ := hTc.exists_isGreatest hTne
  have hle : ∀ p ∈ S, ∀ z ∈ closedBall (chartAt ℂ p p) (2 * r p), ‖formCoeff q.1 p z‖ ≤ A :=
    fun p hp z hz => hAmax (mem_biUnion hp (mem_image_of_mem _ hz))
  have hA0 : 0 ≤ A :=
    (norm_nonneg _).trans (hle j hj _ (mem_closedBall_self (by linarith [hr0 j])))
  have hsmall : ∀ p ∈ S, ∀ z ∈ closedBall (chartAt ℂ p p) (r p),
      ‖formCoeff q.1 p z‖ ≤ A * (1 / 2) ^ N := by
    intro p hp z hz
    refine norm_le_of_jets_eq_zero (chartAt ℂ p).open_target (hr0 p) (hr p)
      (differentiableOn_formCoeff q.2 p) N (fun n hn => ?_) (hle p hp) hz
    exact congrFun (congrFun hq ⟨p, hp⟩) ⟨n, hn⟩
  have hall : ∀ p ∈ S, ∀ z ∈ closedBall (chartAt ℂ p p) (2 * r p),
      ‖formCoeff q.1 p z‖ ≤ Cmax * (A * (1 / 2) ^ N) := by
    intro p hp z hz
    obtain ⟨k, hk, hzk, hzb⟩ := hcover ((chartAt ℂ p).symm z)
    have hmem : (chartAt ℂ p).symm z ∈
        (chartAt ℂ k).symm '' closedBall (chartAt ℂ k k) (r k) :=
      ⟨_, ball_subset_closedBall hzb, (chartAt ℂ k).left_inv hzk⟩
    have hzd : z ∈ chartDom p k := ⟨hr p hz, hzk⟩
    rw [formCoeff_trans hzd, norm_mul, mul_comm]
    exact mul_le_mul ((hC p k z hz hmem).trans (hCle p hp k hk))
      (hsmall k hk _ (ball_subset_closedBall hzb)) (norm_nonneg _) hCmax0
  have hAzero : A ≤ 0 := by
    obtain ⟨p, hp, z, hz, hAz⟩ := mem_iUnion₂.mp hAT
    have h1 : A ≤ Cmax * (A * (1 / 2) ^ N) := hAz ▸ hall p hp z hz
    have h2 : Cmax * (A * (1 / 2) ^ N) = (Cmax * (1 / 2) ^ N) * A := by ring
    rw [h2] at h1
    nlinarith
  have hyd : chartAt ℂ y y ∈ chartDom y j :=
    ⟨mem_chart_target ℂ y, by
      rw [mem_preimage, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
      exact hyj⟩
  have hτ : chartTrans y j (chartAt ℂ y y) = chartAt ℂ j y := by
    rw [chartTrans, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  have h0 : formCoeff q.1 j (chartAt ℂ j y) = 0 := by
    refine norm_le_zero_iff.mp ((hle j hj _ ?_).trans hAzero)
    exact closedBall_subset_closedBall (by linarith [hr0 j]) (ball_subset_closedBall hyb)
  show q.1 y = 0
  rw [← formCoeff_self q.1 y, formCoeff_trans hyd, hτ, h0, zero_mul]

end Charts

/-- **Riemann–Roch for `D = 0`, the finiteness part**: holomorphic functions are the constants and
holomorphic `1`-forms make up a finite dimensional space. -/
theorem riemannRoch_base (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] :
    FiniteDimensional ℂ (diffSpace M 0 (0 : M → ℤ)) ∧
      Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) = 1 ∧
      FiniteDimensional ℂ (diffSpace M 1 (0 : M → ℤ)) := by
  have hspan : diffSpace M 0 (0 : M → ℤ) = Submodule.span ℂ {fun _ : M => (1 : ℂ)} := by
    refine le_antisymm (fun q hq => ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr one_mem_diffSpace))
    obtain ⟨c, rfl⟩ := exists_const_of_mem hq
    exact Submodule.mem_span_singleton.mpr ⟨c, funext fun _ => by simp⟩
  have hne : (fun _ : M => (1 : ℂ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary M))
  refine ⟨?_, ?_, finiteDimensional_forms⟩
  · rw [hspan]
    infer_instance
  · rw [hspan]
    exact finrank_span_singleton hne

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
