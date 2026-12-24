import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Regular
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import Mathlib.Geometry.Manifold.Complex

/-!
# A stable smooth marked fibre carries no nonzero vertical holomorphic field

Deligne–Mumford 1969, Lemma 1.4; Pardon, arXiv:1309.2370, §9.2.

A vertical holomorphic lift `ξ` of the zero tangent vector is `dν(X)` for a holomorphic vector field
`X` on the normalization vanishing at the marks.  Pairing `X` with a suitable meromorphic one-form
`q` gives a holomorphic function on a compact connected surface, hence a constant:

* `n ≥ 3`: `q` with simple poles at two marks (Riemann–Roch), the third mark kills the constant;
* `1 ≤ n ≤ 2`: then `g ≥ 1`, take a holomorphic `q`, a mark kills the constant;
* `n = 0`: then `g ≥ 2`, two independent holomorphic forms give a combination pairing to zero.

In each case `q X = 0` with `q ≠ 0`, so `X = 0` by the identity theorem.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

private lemma chartFactor_self' (y : M) : chartFactor M y (chartAt ℂ y y) = 1 := by
  have h1 : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h2 : (fun w => chartAt ℂ y ((chartAt ℂ y).symm w)) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
    exact (chartAt ℂ y).right_inv hw
  unfold chartFactor
  rw [h1, h2.deriv_eq, deriv_id]

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

private lemma analyticAt_transition' (a a' : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    (ha' : y ∈ (chartAt ℂ a').source) :
    AnalyticAt ℂ (fun w => chartAt ℂ a' ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a')
      ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]
    exact (contMDiffOn_chart (x := a')).contMDiffAt ((chartAt ℂ a').open_source.mem_nhds ha')
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

private lemma analyticAt_comp_chart_symm' {f : M → ℂ} (a : M)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f a) :
    AnalyticAt ℂ (fun w => f ((chartAt ℂ a).symm w)) (chartAt ℂ a a) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a a) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds (mem_chart_target ℂ a))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ((chartAt ℂ a).symm (chartAt ℂ a a)) := by
    rw [(chartAt ℂ a).left_inv (mem_chart_source ℂ a)]; exact hf
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

private lemma chartFactor_ne_zero' (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    chartFactor M a (chartAt ℂ a y) ≠ 0 := by
  have hy := mem_chart_source ℂ y
  have hla : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
  have h1 : HasDerivAt (fun w => chartAt ℂ y ((chartAt ℂ a).symm w))
      (deriv (fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) (chartAt ℂ a y) :=
    (analyticAt_transition' a y ha hy).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w => chartAt ℂ a ((chartAt ℂ y).symm w))
      (deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y))
      ((fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) := by
    show HasDerivAt _ _ (chartAt ℂ y ((chartAt ℂ a).symm (chartAt ℂ a y)))
    rw [hla]
    exact (analyticAt_transition' y a hy ha).differentiableAt.hasDerivAt
  have hc := HasDerivAt.comp (chartAt ℂ a y) h2 h1
  have heq : (id : ℂ → ℂ) =ᶠ[𝓝 (chartAt ℂ a y)]
      ((fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) ∘
        (fun w => chartAt ℂ y ((chartAt ℂ a).symm w))) := by
    have ht : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
    have hs : ∀ᶠ w in 𝓝 (chartAt ℂ a y), (chartAt ℂ a).symm w ∈ (chartAt ℂ y).source := by
      apply ((chartAt ℂ a).continuousAt_symm ht).preimage_mem_nhds
      rw [hla]
      exact (chartAt ℂ y).open_source.mem_nhds hy
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds ht, hs] with w hw hw'
    show w = chartAt ℂ a ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ a).symm w)))
    rw [(chartAt ℂ y).left_inv hw', (chartAt ℂ a).right_inv hw]
  have h := (hc.congr_of_eventuallyEq heq).unique (hasDerivAt_id _)
  unfold chartFactor
  rw [hla]
  exact right_ne_zero_of_mul_eq_one h

private lemma mfderiv_chart_mul' (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) y u) *
      chartFactor M a (chartAt ℂ a y) = u := by
  have hy := mem_chart_source ℂ y
  have hla : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
  have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) y :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ a) ha
  have h2 : fderiv ℂ (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) u =
      u * deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) := by
    have h3 : u = u • (1 : ℂ) := by simp
    rw [← fderiv_deriv]
    nth_rewrite 1 [h3]
    rw [map_smul, smul_eq_mul]
  have h1 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) y u) =
      u * deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) := by
    rw [hd.mfderiv]
    simp [writtenInExtChartAt, extChartAt, Function.comp_def]
    all_goals exact h2
  have h4 : deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) *
      chartFactor M a (chartAt ℂ a y) = 1 := by
    have d1 : HasDerivAt (fun w => chartAt ℂ y ((chartAt ℂ a).symm w))
        (deriv (fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) (chartAt ℂ a y) :=
      (analyticAt_transition' a y ha hy).differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun w => chartAt ℂ a ((chartAt ℂ y).symm w))
        (deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y))
        ((fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) := by
      show HasDerivAt _ _ (chartAt ℂ y ((chartAt ℂ a).symm (chartAt ℂ a y)))
      rw [hla]
      exact (analyticAt_transition' y a hy ha).differentiableAt.hasDerivAt
    have hc := HasDerivAt.comp (chartAt ℂ a y) d2 d1
    have heq : (id : ℂ → ℂ) =ᶠ[𝓝 (chartAt ℂ a y)]
        ((fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) ∘
          (fun w => chartAt ℂ y ((chartAt ℂ a).symm w))) := by
      have ht : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
      have hs : ∀ᶠ w in 𝓝 (chartAt ℂ a y), (chartAt ℂ a).symm w ∈ (chartAt ℂ y).source := by
        apply ((chartAt ℂ a).continuousAt_symm ht).preimage_mem_nhds
        rw [hla]
        exact (chartAt ℂ y).open_source.mem_nhds hy
      filter_upwards [(chartAt ℂ a).open_target.mem_nhds ht, hs] with w hw hw'
      show w = chartAt ℂ a ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ a).symm w)))
      rw [(chartAt ℂ y).left_inv hw', (chartAt ℂ a).right_inv hw]
    have h := (hc.congr_of_eventuallyEq heq).unique (hasDerivAt_id _)
    unfold chartFactor
    rw [hla]
    exact h
  rw [h1, mul_assoc, h4, mul_one]

/-- The derivative of a function along a tangent vector, read in a chart. -/
private lemma mfderiv_mul_chartFactor {f : M → ℂ} (p : M) {y : M}
    (hy : y ∈ (chartAt ℂ p).source) (_hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y)
    (hg : DifferentiableAt ℂ (fun w => f ((chartAt ℂ p).symm w)) (chartAt ℂ p y)) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y u) * chartFactor M p (chartAt ℂ p y) =
      deriv (fun w => f ((chartAt ℂ p).symm w)) (chartAt ℂ p y) * u := by
  set G : ℂ → ℂ := fun w => f ((chartAt ℂ p).symm w) with hG
  have hchart : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) y :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hy
  have hGm : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (chartAt ℂ p y) := hg.mdifferentiableAt
  have heq : f =ᶠ[𝓝 y] (G ∘ chartAt ℂ p) := by
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds hy] with x hx
    show f x = f ((chartAt ℂ p).symm (chartAt ℂ p x))
    rw [(chartAt ℂ p).left_inv hx]
  have hm : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y u) =
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (chartAt ℂ p y)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) y u)) := by
    rw [heq.mfderiv_eq, mfderiv_comp y hGm hchart]
    rfl
  have hw : ∀ w : ℂ, (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) G (chartAt ℂ p y) w) =
      w * deriv G (chartAt ℂ p y) := by
    intro w
    rw [mfderiv_eq_fderiv]
    have h3 : w = w • (1 : ℂ) := by simp
    show fderiv ℂ G (chartAt ℂ p y) w = w * deriv G (chartAt ℂ p y)
    rw [← fderiv_deriv]
    nth_rewrite 1 [h3]
    rw [map_smul, smul_eq_mul]
  rw [hm, hw, mul_right_comm, mfderiv_chart_mul' p hy u, mul_comm]

/-- A holomorphic vector field, given by its coefficients in the preferred charts. -/
private def IsHolField (X : M → ℂ) : Prop :=
  ∀ p : M, ∃ Xp : ℂ → ℂ, AnalyticAt ℂ Xp (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      X ((chartAt ℂ p).symm z) = Xp z * chartFactor M p z

variable [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- The pairing of a one-form with at most simple poles on `S` and a field vanishing on `S` is
constant off `S`. -/
private lemma pairing_const {X : M → ℂ} (hX : IsHolField X) (S : Finset M)
    (hXS : ∀ p ∈ S, X p = 0) (D : M → ℤ) [DecidableEq M]
    (hD : ∀ p, D p = if p ∈ S then 1 else 0) {q : M → ℂ} (hq : q ∈ diffSpace M 1 D) :
    ∃ a : ℂ, ∀ y, y ∉ S → q y * X y = a := by
  have loc : ∀ p : M, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ p p) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ p p), z ≠ chartAt ℂ p p →
        q ((chartAt ℂ p).symm z) * X ((chartAt ℂ p).symm z) = G z) ∧
      (p ∉ S → q p * X p = G (chartAt ℂ p p)) := by
    intro p
    have hleft : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
    obtain ⟨Xp, hXp, eX⟩ := hX p
    obtain ⟨h, hh, eq⟩ := hq p
    by_cases hp : p ∈ S
    · have hXp0 : Xp (chartAt ℂ p p) = 0 := by
        have h0 := eX.self_of_nhds
        rw [hleft, chartFactor_self', mul_one, hXS p hp] at h0
        exact h0.symm
      have hds : AnalyticAt ℂ (dslope Xp (chartAt ℂ p p)) (chartAt ℂ p p) := by
        obtain ⟨P, hP⟩ := hXp
        exact hP.has_fpower_series_dslope_fslope.analyticAt
      refine ⟨fun z => h z * dslope Xp (chartAt ℂ p p) z, hh.mul hds, ?_, fun h' => absurd hp h'⟩
      filter_upwards [eq, eX] with z e1 e2 hz
      rw [hD, if_pos hp, pow_one, zpow_neg_one] at e1
      rw [dslope_of_ne _ hz, slope_def_field, hXp0, sub_zero, e2]
      calc q ((chartAt ℂ p).symm z) * (Xp z * chartFactor M p z)
          = (q ((chartAt ℂ p).symm z) * chartFactor M p z) * Xp z := by ring
        _ = ((z - chartAt ℂ p p)⁻¹ * h z) * Xp z := by rw [e1]
        _ = h z * (Xp z / (z - chartAt ℂ p p)) := by rw [div_eq_mul_inv]; ring
    · have e' : ∀ᶠ z in 𝓝 (chartAt ℂ p p),
          q ((chartAt ℂ p).symm z) * X ((chartAt ℂ p).symm z) = h z * Xp z := by
        filter_upwards [eq, eX] with z e1 e2
        rw [hD, if_neg hp, pow_one, neg_zero, zpow_zero, one_mul] at e1
        rw [e2, ← e1]
        ring
      refine ⟨fun z => h z * Xp z, hh.mul hXp, ?_, fun _ => ?_⟩
      · filter_upwards [e'] with z hz _
        exact hz
      · have h0 := e'.self_of_nhds
        rwa [hleft] at h0
  choose G hG hGe hGv using loc
  let f : M → ℂ := fun p => G p (chartAt ℂ p p)
  have hf : ∀ p, p ∉ S → f p = q p * X p := fun p hp => (hGv p hp).symm
  have hfd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := by
    intro p
    have heq : f =ᶠ[𝓝 p] fun y => G p (chartAt ℂ p y) := by
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ (chartAt ℂ p).source :=
        (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
      have h2 := ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).eventually (hGe p)
      have h3 : ∀ᶠ y in 𝓝 p, y ≠ p → y ∉ S := by
        have hc : IsOpen ((S.erase p : Set M))ᶜ := (S.erase p).finite_toSet.isClosed.isOpen_compl
        filter_upwards [hc.mem_nhds (by simp)] with y hy hne hmem
        exact hy (Finset.mem_erase.mpr ⟨hne, hmem⟩)
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      by_cases hyp : y = p
      · subst hyp; rfl
      · have hne : chartAt ℂ p y ≠ chartAt ℂ p p := fun h =>
          hyp ((chartAt ℂ p).injOn hy1 (mem_chart_source ℂ p) h)
        have h4 := hy2 hne
        rw [(chartAt ℂ p).left_inv hy1] at h4
        rw [hf y (hy3 hyp), h4]
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact ((hG p).differentiableAt.mdifferentiableAt).comp p
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (mem_chart_source ℂ p))
  obtain ⟨y0⟩ := (inferInstance : Nonempty M)
  refine ⟨f y0, fun y hy => ?_⟩
  rw [← hf y hy]
  exact hfd.apply_eq_of_compactSpace y y0

/-- A nonzero one-form annihilating a holomorphic field off a finite set forces the field to
vanish. -/
private lemma field_eq_zero {X : M → ℂ} (hX : IsHolField X) (S : Finset M) (D : M → ℤ)
    [DecidableEq M] (hD : ∀ p, D p = if p ∈ S then 1 else 0) {q : M → ℂ}
    (hq : q ∈ diffSpace M 1 D) (hq0 : q ≠ 0) (h : ∀ y, y ∉ S → q y * X y = 0) :
    ∀ y, X y = 0 := by
  obtain ⟨y0, hy0⟩ : ∃ y, q y ≠ 0 := Function.ne_iff.mp hq0
  have hleft : (chartAt ℂ y0).symm (chartAt ℂ y0 y0) = y0 :=
    (chartAt ℂ y0).left_inv (mem_chart_source ℂ y0)
  obtain ⟨h', hh, e⟩ := hq y0
  have hy0S : y0 ∉ S := by
    intro hm
    apply hy0
    have h0 := e.self_of_nhds
    rw [hleft, chartFactor_self', one_pow, mul_one, hD, if_pos hm, sub_self, zpow_neg_one,
      inv_zero, zero_mul] at h0
    exact h0
  have e' : ∀ᶠ z in 𝓝 (chartAt ℂ y0 y0),
      q ((chartAt ℂ y0).symm z) * chartFactor M y0 z = h' z := by
    filter_upwards [e] with z hz
    rwa [hD, if_neg hy0S, pow_one, neg_zero, zpow_zero, one_mul] at hz
  have hh0 : h' (chartAt ℂ y0 y0) ≠ 0 := by
    have h0 := e'.self_of_nhds
    rw [hleft, chartFactor_self', mul_one] at h0
    rwa [h0] at hy0
  have hne : ∀ᶠ z in 𝓝 (chartAt ℂ y0 y0), h' z ≠ 0 := hh.continuousAt.eventually_ne hh0
  have hXy0 : ∀ᶠ y in 𝓝 y0, X y = 0 := by
    have hcont := (chartAt ℂ y0).continuousAt (mem_chart_source ℂ y0)
    filter_upwards [hcont.eventually (hne.and e'),
      (chartAt ℂ y0).open_source.mem_nhds (mem_chart_source ℂ y0),
      S.finite_toSet.isClosed.isOpen_compl.mem_nhds hy0S] with y hy hys hyS
    have hqy : q y * chartFactor M y0 (chartAt ℂ y0 y) = h' (chartAt ℂ y0 y) := by
      have h0 := hy.2
      rwa [(chartAt ℂ y0).left_inv hys] at h0
    have hqy0 : q y ≠ 0 := fun h0 => hy.1 (by rw [← hqy, h0, zero_mul])
    exact (mul_eq_zero.mp (h y hyS)).resolve_left hqy0
  let Z : Set M := {y | ∀ᶠ y' in 𝓝 y, X y' = 0}
  have hZo : IsOpen Z := isOpen_setOf_eventually_nhds
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨Xp, hXp, eX⟩ := hX y
    have hcont := (chartAt ℂ y).continuousAt (mem_chart_source ℂ y)
    have hsrc := (chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)
    rcases hXp.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · show ∀ᶠ y' in 𝓝 y, X y' = 0
      filter_upwards [hcont.eventually (h0.and eX), hsrc] with y' h1 hs
      have h2 := h1.2
      rw [(chartAt ℂ y).left_inv hs, h1.1, zero_mul] at h2
      exact h2
    · rw [eventually_nhdsWithin_iff] at h0
      have hU : ∀ᶠ y' in 𝓝 y, y' ≠ y → X y' ≠ 0 := by
        filter_upwards [hcont.eventually (h0.and eX), hsrc] with y' h1 hs hne'
        have hz : chartAt ℂ y y' ≠ chartAt ℂ y y := fun h2 =>
          hne' ((chartAt ℂ y).injOn hs (mem_chart_source ℂ y) h2)
        have h2 := h1.2
        rw [(chartAt ℂ y).left_inv hs] at h2
        rw [h2]
        exact mul_ne_zero (h1.1 hz) (chartFactor_ne_zero' y hs)
      obtain ⟨y', hy'U, hy'Z⟩ := mem_closure_iff_nhds.mp hy _ hU
      by_cases hyy : y' = y
      · exact hyy ▸ hy'Z
      · have h3 : ∀ᶠ z in 𝓝 y', X z = 0 := hy'Z
        exact absurd h3.self_of_nhds (hy'U hyy)
  have hZ : Z = univ :=
    (isClopen_iff.mp ⟨hZc, hZo⟩).resolve_left (Set.Nonempty.ne_empty ⟨y0, hXy0⟩)
  intro y
  have hy : y ∈ Z := by rw [hZ]; trivial
  have hy' : ∀ᶠ y' in 𝓝 y, X y' = 0 := hy
  exact hy'.self_of_nhds

/-- A holomorphic field vanishing on the marks is zero, in the stable range. -/
private lemma field_zero_of_stable {X : M → ℂ} (hX : IsHolField X) {g n : ℕ}
    (hg : stableRange g n) (hgen : Module.finrank ℂ (diffSpace M 1 0) = g)
    (s : Fin n → M) (hs : Function.Injective s) (hXs : ∀ i, X (s i) = 0) : ∀ y, X y = 0 := by
  classical
  unfold stableRange at hg
  obtain ⟨_, _, hfinΩ, _⟩ := riemannRoch M 0
  by_cases hn : 3 ≤ n
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : s i0 ≠ s i1 := fun h => by
      have := congrArg Fin.val (hs h); simp [i0, i1] at this
    have h20 : s i2 ≠ s i0 := fun h => by
      have := congrArg Fin.val (hs h); simp [i0, i2] at this
    have h21 : s i2 ≠ s i1 := fun h => by
      have := congrArg Fin.val (hs h); simp [i1, i2] at this
    let S : Finset M := {s i0, s i1}
    let E : M →₀ ℤ := -(Finsupp.single (s i0) 1 + Finsupp.single (s i1) 1)
    let D : M → ℤ := fun p => -E p
    have hD : ∀ p, D p = if p ∈ S then 1 else 0 := by
      intro p
      show -(-(Finsupp.single (s i0) (1 : ℤ) p + Finsupp.single (s i1) (1 : ℤ) p)) = _
      rw [neg_neg]
      by_cases h0 : p = s i0
      · subst h0
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, if_pos (by simp [S])]
        rfl
      · by_cases h1 : p = s i1
        · subst h1
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, if_pos (by simp [S])]
          rfl
        · rw [Finsupp.single_eq_of_ne (Ne.symm h0), Finsupp.single_eq_of_ne (Ne.symm h1),
            if_neg (by simp [S, h0, h1])]
          rfl
    obtain ⟨_, hfin, _, hrr⟩ := riemannRoch M E
    have hdeg : E.sum (fun _ m => m) = -2 := by
      show (-(Finsupp.single (s i0) 1 + Finsupp.single (s i1) 1) : M →₀ ℤ).sum
        (fun _ m => m) = -2
      rw [Finsupp.sum_neg_index (fun _ => rfl), Finsupp.sum_neg,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      rfl
    have hpos : 0 < Module.finrank ℂ (diffSpace M 1 D) := by
      rw [hdeg] at hrr
      show 0 < Module.finrank ℂ (diffSpace M 1 (fun p => -E p))
      omega
    have hne : diffSpace M 1 D ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hXS : ∀ p ∈ S, X p = 0 := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact hXs _
    obtain ⟨a, ha⟩ := pairing_const hX S hXS D hD hq
    have ha0 : a = 0 := by
      rw [← ha (s i2) (by simp [S, h20, h21]), hXs, mul_zero]
    exact field_eq_zero hX S D hD hq hq0 (fun y hy => (ha y hy).trans ha0)
  · have hD : ∀ p : M, (0 : M → ℤ) p = if p ∈ (∅ : Finset M) then 1 else 0 := by
      intro p; simp
    have hconst : ∀ q ∈ diffSpace M 1 (0 : M → ℤ), ∃ a : ℂ, ∀ y, q y * X y = a := by
      intro q hq
      obtain ⟨a, ha⟩ := pairing_const hX ∅ (by simp) 0 hD hq
      exact ⟨a, fun y => ha y (by simp)⟩
    have hzero : ∀ q ∈ diffSpace M 1 (0 : M → ℤ), q ≠ 0 → (∀ y, q y * X y = 0) →
        ∀ y, X y = 0 := fun q hq hq0 h =>
      field_eq_zero hX ∅ 0 hD hq hq0 (fun y _ => h y)
    have hg1 : 0 < Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by omega
    have hne : diffSpace M 1 (0 : M → ℤ) ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hg1
      exact lt_irrefl 0 hg1
    obtain ⟨q1, hq1, hq10⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨c1, hc1⟩ := hconst q1 hq1
    by_cases hc : c1 = 0
    · exact hzero q1 hq1 hq10 (fun y => (hc1 y).trans hc)
    by_cases hn0 : n = 0
    · have hg2 : 2 ≤ Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by omega
      have hle : Submodule.span ℂ {q1} ≤ diffSpace M 1 (0 : M → ℤ) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hq1
      have hlt : Submodule.span ℂ {q1} < diffSpace M 1 (0 : M → ℤ) := by
        refine lt_of_le_of_ne hle fun h => ?_
        rw [← h, finrank_span_singleton hq10] at hg2
        omega
      obtain ⟨q2, hq2, hq2n⟩ := SetLike.exists_of_lt hlt
      obtain ⟨c2, hc2⟩ := hconst q2 hq2
      let r : M → ℂ := c2 • q1 - c1 • q2
      have hr : r ∈ diffSpace M 1 (0 : M → ℤ) :=
        Submodule.sub_mem _ (Submodule.smul_mem _ _ hq1) (Submodule.smul_mem _ _ hq2)
      have hr0 : r ≠ 0 := by
        intro h
        apply hq2n
        have h' : c2 • q1 = c1 • q2 := sub_eq_zero.mp h
        refine Submodule.mem_span_singleton.mpr ⟨c1⁻¹ * c2, ?_⟩
        rw [mul_smul, h', inv_smul_smul₀ hc]
      refine hzero r hr hr0 fun y => ?_
      show (c2 * q1 y - c1 * q2 y) * X y = 0
      linear_combination c2 * hc1 y - c1 * hc2 y
    · let i0 : Fin n := ⟨0, by omega⟩
      exact absurd (by rw [← hc1 (s i0), hXs, mul_zero]) hc

end Surface

private lemma hasMFDerivAt_real {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {M M' : Type} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
  have h1 := hf.hasMFDerivAt
  refine ⟨h1.1, ?_⟩
  have h := h1.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
  exact h.restrictScalars ℝ

private lemma contMDiffAt_mfderiv_apply' {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T]
    {Ξ : M → TangentBundle 𝓘(ℂ, E) T}
    (hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω Ξ)
    {φ : T → ℂ} {U : Set T} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ U)
    {y : M} (hy : (Ξ y).proj ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y).proj (Ξ y).snd : ℂ)) y := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ω) (by simp) hU.uniqueMDiffOn
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E) T → T) :=
    FiberBundle.continuous_proj _ _
  have h2 := (h1.contMDiffAt ((hU.preimage hπ).mem_nhds hy)).comp y (hΞ y)
  have h3 := ((Bundle.contMDiffAt_totalSpace _ _).mp h2).2
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y' in 𝓝 y, (Ξ y').proj ∈ U :=
    (hπ.comp hΞ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  filter_upwards [hev] with y' hy'
  show (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y').proj (Ξ y').snd) = _
  rw [← mfderivWithin_of_isOpen hU hy']
  simp [TangentBundle.trivializationAt_apply, tangentMapWithin, mfld_simps]

theorem zero_vertical_lift :
    ∀ (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n)
      (_hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B) (ξ : LiftVec F b),
      IsLift F b 0 ξ → ∀ z, ξ z = 0 := by
  intro g n hg F hnodes b ξ hl
  classical
  let A := (F.obj b).val
  have hνinj : Function.Injective A.curve.ν := by
    intro a c h
    by_contra hne
    have hm : A.curve.ν a ∈ A.curve.nodes := ⟨a, c, hne, rfl, h.symm⟩
    rw [show A.curve.nodes = ∅ from hnodes b] at hm
    exact hm
  let eν : A.curve.N ≃ₜ A.curve.C :=
    { Equiv.ofBijective A.curve.ν ⟨hνinj, A.curve.ν_surjective⟩ with
      continuous_toFun := A.curve.isQuotientMap.continuous
      continuous_invFun := by
        rw [A.curve.isQuotientMap.continuous_iff]
        convert continuous_id
        funext x
        exact (Equiv.ofBijective A.curve.ν ⟨hνinj, A.curve.ν_surjective⟩).symm_apply_apply x }
  have hCconn : ConnectedSpace A.curve.C := A.curve.connected
  have hNconn : ConnectedSpace A.curve.N :=
    eν.symm.surjective.connectedSpace eν.symm.continuous
  let eS : A.curve.N ≃ₜ (F.geom.norm b).surface.carrier := (F.norm b).toHomeomorph
  have hSconn : ConnectedSpace (F.geom.norm b).surface.carrier :=
    eS.surjective.connectedSpace eS.continuous
  -- the genus
  have hgen : Module.finrank ℂ (diffSpace (F.geom.norm b).surface.carrier 1 0) = g := by
    have hsub : Subsingleton (ConnectedComponents A.curve.N) := by
      refine ⟨fun K L => ?_⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
      refine ConnectedComponents.coe_eq_coe'.2 ?_
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    obtain ⟨x0⟩ := (inferInstance : Nonempty A.curve.N)
    let K0 : ConnectedComponents A.curve.N := ConnectedComponents.mk x0
    letI : Unique (ConnectedComponents A.curve.N) :=
      { default := K0, uniq := fun K => Subsingleton.elim _ _ }
    have hfib : (ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N) = univ :=
      Set.eq_univ_of_forall fun x => Subsingleton.elim (α := ConnectedComponents A.curve.N) _ _
    let e1 : (ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N) ≃ₜ
        (F.geom.norm b).surface.carrier :=
      (Homeomorph.setCongr hfib).trans ((Homeomorph.Set.univ A.curve.N).trans eS)
    have hr : Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N)) =
        Module.finrank ℚ (VFC.HQ 1 (F.geom.norm b).surface.carrier) :=
      ((VFC.rationalH 1).mapIso (TopCat.isoOfHomeo e1)).toLinearEquiv.finrank_eq
    have h2 := (holDiff_finrank (F.geom.norm b).surface.carrier).2
    have hc : A.curve.componentGenus K0 =
        Module.finrank ℂ (diffSpace (F.geom.norm b).surface.carrier 1 0) := by
      unfold NodalCurve.componentGenus
      rw [hr, h2]
      omega
    have hA := A.genus_eq
    have hnum : A.curve.numNodes = 0 := by
      unfold NodalCurve.numNodes
      rw [show A.curve.nodes = ∅ from hnodes b, Set.ncard_empty]
    have hcomp : A.curve.numComponents = 1 := by
      unfold NodalCurve.numComponents
      exact Nat.card_unique
    unfold NodalCurve.arithmeticGenus at hA
    rw [hnum, hcomp, finsum_unique] at hA
    change (A.curve.componentGenus K0 : ℤ) + ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1 = (g : ℤ) at hA
    omega
  -- the normalization as a holomorphic map and its derivative
  let ν0 : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val
  have hν0 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν0 := F.holNorm b
  have hν0d : ∀ z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 z := fun z =>
    (hν0 z).mdifferentiableAt le_top
  let dν : (F.geom.norm b).surface.carrier → (ℂ →L[ℂ] TotalModel g n) := fun z =>
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 z
  have hinj : ∀ z, Function.Injective (dν z) := by
    intro z u v huv
    have h := (F.geom.norm b).immersion z
    have hr := (hasMFDerivAt_real (hν0d z)).mfderiv
    refine h ?_
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 z u =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 z v
    rw [hr]
    exact huv
  have key : ∀ z, ∃ u : ℂ, dν z u = ξ z := by
    intro z
    have hsm := mem_smoothLocus_of_nodefree F hnodes (ν0 z)
    have hproj : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (ν0 z) :=
      (F.hol _).mdifferentiableAt le_top
    have hvert : (show TangentSpace 𝓘(ℝ, TotalModel g n) (ν0 z) from ξ z) ∈
        F.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) (ν0 z) := by
      show mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj (ν0 z) (ξ z) = 0
      rw [(hasMFDerivAt_real hproj).mfderiv]
      exact hl.proj z
    obtain ⟨w, hw⟩ := (F.geom.norm b).spans z hsm _ hvert
    refine ⟨w, ?_⟩
    have hw' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 z w = ξ z := hw
    rw [(hasMFDerivAt_real (hν0d z)).mfderiv] at hw'
    exact hw'
  choose X hXd using key
  -- the field is holomorphic
  have hX : IsHolField X := by
    intro p
    let q0 : F.T := ν0 p
    let κ := chartAt (TotalModel g n) q0
    have hu : dν p 1 ≠ 0 := by
      intro h
      have h1 : dν p 1 = dν p 0 := by rw [h, map_zero]
      exact one_ne_zero (hinj p h1)
    obtain ⟨k, hk⟩ : ∃ k, dν p 1 k ≠ 0 := Function.ne_iff.mp hu
    let Λ : F.T → ℂ := fun t => κ t k
    have hΛ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Λ κ.source := by
      have hp : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3*g+n-3+1) => ℂ) k) :=
        (ContinuousLinearMap.contMDiff _)
      exact hp.comp_contMDiffOn (contMDiffOn_chart (x := q0))
    have hΛd : ∀ t ∈ κ.source, MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Λ t :=
      fun t ht => (hΛ.contMDiffAt (κ.open_source.mem_nhds ht)).mdifferentiableAt le_top
    have hq0 : q0 ∈ κ.source := mem_chart_source _ q0
    have hΛq0 : ∀ u : TotalModel g n,
        (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Λ q0 u) = u k := by
      intro u
      have h1 : (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Λ q0 u) =
          fderiv ℂ (fun w => Λ (κ.symm w)) (κ q0) u := by
        rw [(hΛd q0 hq0).mfderiv]
        simp [writtenInExtChartAt, extChartAt, Function.comp_def, κ]
        rfl
      have h2 : (fun w => Λ (κ.symm w)) =ᶠ[𝓝 (κ q0)]
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3*g+n-3+1) => ℂ) k) := by
        filter_upwards [κ.open_target.mem_nhds (mem_chart_target _ q0)] with w hw
        show κ (κ.symm w) k = w k
        rw [κ.right_inv hw]
      rw [h1, h2.fderiv_eq, ContinuousLinearMap.fderiv]
      rfl
    have hΛν : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => Λ (ν0 z)) p :=
      (hΛ.contMDiffAt (κ.open_source.mem_nhds hq0)).comp p (hν0 p)
    let G : ℂ → ℂ := fun w => Λ (ν0 ((chartAt ℂ p).symm w))
    have hG : AnalyticAt ℂ G (chartAt ℂ p p) := analyticAt_comp_chart_symm' p hΛν
    let a : ℂ → ℂ := deriv G
    have ha : AnalyticAt ℂ a (chartAt ℂ p p) :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp hG.fderiv
    have hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨ν0 z, ξ z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) := hl.holo
    let β : ℂ → ℂ := fun w => (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Λ
      (ν0 ((chartAt ℂ p).symm w)) (ξ ((chartAt ℂ p).symm w)))
    have hβ : AnalyticAt ℂ β (chartAt ℂ p p) :=
      analyticAt_comp_chart_symm' p
        (contMDiffAt_mfderiv_apply' hΞ κ.open_source hΛ (y := p) hq0)
    have hsymm : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
    have ha0 : a (chartAt ℂ p p) ≠ 0 := by
      have h := mfderiv_mul_chartFactor (f := fun z => Λ (ν0 z)) p (mem_chart_source ℂ p)
        (hΛν.mdifferentiableAt le_top) hG.differentiableAt 1
      rw [chartFactor_self', mul_one, mul_one] at h
      have hc : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => Λ (ν0 z)) p (1 : ℂ)) =
          dν p 1 k := by
        rw [← hΛq0 (dν p 1)]
        rw [show (fun z => Λ (ν0 z)) = Λ ∘ ν0 from rfl,
          mfderiv_comp p (hΛd q0 hq0) (hν0d p)]
        rfl
      rw [hc] at h
      show deriv G (chartAt ℂ p p) ≠ 0
      rw [← h]
      exact hk
    refine ⟨fun w => β w / a w, hβ.div ha ha0, ?_⟩
    have hcont : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p) :=
      (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    have hsrc : ∀ᶠ w in 𝓝 (chartAt ℂ p p), ν0 ((chartAt ℂ p).symm w) ∈ κ.source := by
      have h : ContinuousAt (fun w => ν0 ((chartAt ℂ p).symm w)) (chartAt ℂ p p) :=
        ContinuousAt.comp (g := ν0) (hν0.continuous.continuousAt) hcont
      refine h.preimage_mem_nhds (κ.open_source.mem_nhds ?_)
      rw [hsymm]; exact hq0
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p), hsrc,
      ha.continuousAt.eventually_ne ha0, hG.eventually_analyticAt] with w hw hws haw hGw
    let y := (chartAt ℂ p).symm w
    have hy : y ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hw
    have hyw : chartAt ℂ p y = w := (chartAt ℂ p).right_inv hw
    have hfy : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Λ ∘ ν0) y :=
      (hΛd _ hws).comp y (hν0d y)
    have h := mfderiv_mul_chartFactor (f := fun z => Λ (ν0 z)) p hy hfy
      (by rw [hyw]; exact hGw.differentiableAt) (X y)
    have hc : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => Λ (ν0 z)) y (X y)) = β w := by
      show _ = (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Λ (ν0 y) (ξ y))
      rw [← hXd y, show (fun z => Λ (ν0 z)) = Λ ∘ ν0 from rfl,
        mfderiv_comp y (hΛd _ hws) (hν0d y)]
      rfl
    rw [hc, hyw] at h
    show X y = β w / a w * chartFactor (F.geom.norm b).surface.carrier p w
    rw [div_mul_eq_mul_div, eq_div_iff haw, h, mul_comm]
  -- the marks
  have hmark : ∀ i : Fin n, ∃ s : (F.geom.norm b).surface.carrier,
      (∃ x, A.curve.ν x = A.mark i ∧ s = F.norm b x) ∧ X s = 0 := by
    intro i
    obtain ⟨x, hx⟩ := A.curve.ν_surjective (A.mark i)
    refine ⟨F.norm b x, ⟨x, hx, rfl⟩, ?_⟩
    have hs : ν0 (F.norm b x) = F.F.mark i b := by
      show ((F.geom.norm b).ν (F.norm b x)).val = F.F.mark i b
      rw [← F.descent, show (F.obj b).val.curve.ν x = (F.obj b).val.mark i from hx]
      exact F.mark b i
    have hξ0 : ξ (F.norm b x) = 0 := by
      have h := hl.marks i (F.norm b x) hs
      rw [h]
      exact map_zero (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b)
    apply hinj (F.norm b x)
    rw [hXd, hξ0, map_zero]
  choose s hsx hXs using hmark
  have hsinj : Function.Injective s := by
    intro i j hij
    obtain ⟨x, hx, hix⟩ := hsx i
    obtain ⟨y, hy, hjy⟩ := hsx j
    have hxy : x = y := (F.norm b).injective (hix.symm.trans (hij.trans hjy))
    have hm : A.mark i = A.mark j := by rw [← hx, ← hy, hxy]
    exact A.legal.1 hm
  have hX0 := field_zero_of_stable hX hg hgen s hsinj hXs
  intro z
  rw [← hXd z, hX0 z, map_zero]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
