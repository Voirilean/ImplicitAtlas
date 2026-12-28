import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General

/-!
# Preglued cylinder map `preglueMap` and its `W^{k,2,δ}` regularity

Given a matching pair `(m₁, m₂)` and a tube `A : FloerTube q`, for all sufficiently large `L`
constructs the preglued `FloerCylinderMap T p r` agreeing with `u₁(t, s - L)` for `s ≥ 1`,
`u₂(t, s + L)` for `s ≤ -1`, and the `floerStep`-interpolation of their `A.log` coordinates on
`|s| ≤ 1`, and proves `(preglueMap ...).weighted k δ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (isChartSobolev_of_tail)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

section MapReflection

/-- Linear isometry reflecting the axial coordinate `y 1 ↦ -(y 1)` (`reflectAt false`),
reusing `FloerBridge.reflIso false`. -/
abbrev reflectIso : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord := FloerBridge.reflIso false

private theorem reflectIso_involutive (y : PlaneCoord) : reflectIso (reflectIso y) = y := by
  ext j
  fin_cases j <;> simp [reflectIso, FloerBridge.reflIso, Tube.refl1]

private theorem reflectIso_apply_zero (y : PlaneCoord) : (reflectIso y) 0 = y 0 := by
  simp [reflectIso, FloerBridge.reflIso, Tube.refl1]

private theorem reflectIso_apply_one (y : PlaneCoord) : (reflectIso y) 1 = -(y 1) := by
  simp [reflectIso, FloerBridge.reflIso, Tube.refl1]

/-- Reflection `reflectIso` preserves `IsChartSobolev` on open sets (via `FloerBridge.word_reflect`). -/
theorem isChartSobolev_comp_reflect {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev (reflectIso '' U) k 2 f) :
    IsChartSobolev U k 2 (fun y => f (reflectIso y)) := by
  have him : reflectIso '' U = reflectIso ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [reflectIso_involutive] using hx
    · intro hy; exact ⟨reflectIso y, hy, reflectIso_involutive y⟩
  rw [him] at hf
  obtain ⟨G, hG⟩ := hf
  have hU' : IsOpen (reflectIso ⁻¹' U) := hU.preimage reflectIso.continuous
  have hpre : reflectIso ⁻¹' (reflectIso ⁻¹' U) = U := by
    ext y; simp [reflectIso_involutive]
  have hstep : ∀ ab ∈ chartMultiIndices k,
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivWord U (chartDirectionWord ab)
          (fun y => f (reflectIso y))
          (fun y => τ * G ab (reflectIso y)) := fun ab hab => by
    obtain ⟨τ, hτ, hw⟩ := FloerBridge.word_reflect false hU' ab f (G ab) (hG ab hab).1
    rw [hpre] at hw
    exact ⟨τ, hτ, hw⟩
  choose τ hτ using hstep
  refine ⟨fun ab y => if hab : ab ∈ chartMultiIndices k then
      τ ab hab * G ab (reflectIso y) else 0, fun ab hab => ?_⟩
  simp only [dif_pos hab]
  refine ⟨(hτ ab hab).2, ?_⟩
  have hmp : MeasurePreserving reflectIso volume volume := reflectIso.measurePreserving
  have hmp_res : MeasurePreserving reflectIso (volume.restrict U)
      (volume.restrict (reflectIso ⁻¹' U)) := by
    have h1 := hmp.restrict_preimage hU'.measurableSet
    rwa [hpre] at h1
  exact ((hG ab hab).2.comp_measurePreserving hmp_res).const_mul (τ ab hab)

private theorem chartWeakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hK : IsCompact (tsupport φ) := hφ.2.1.isCompact
  have hKd : IsCompact (tsupport (fun x => fderiv ℝ φ x v)) :=
    ((hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl).isCompact
  have hsubd : tsupport (fun x => fderiv ℝ φ x v) ⊆ U :=
    (closure_mono (Function.support_comp_subset (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl _)).trans
      ((tsupport_fderiv_subset ℝ).trans hφ.2.2)
  have hint : ∀ (h : PlaneCoord → ℝ) (hl : LocallyIntegrableOn h U volume)
      (χ : PlaneCoord → ℝ) (hχc : Continuous χ) (hχK : IsCompact (tsupport χ))
      (hχU : tsupport χ ⊆ U), IntegrableOn (fun x => h x * χ x) U volume := by
    intro h hl χ hχc hχK hχU
    have hint_h : IntegrableOn h (tsupport χ) volume := hl.integrableOn_compact_subset hχU hχK
    obtain ⟨C, hC⟩ := hχK.exists_bound_of_continuousOn hχc.continuousOn
    have hintK : IntegrableOn (fun x => h x * χ x) (tsupport χ) volume := by
      refine (hint_h.norm.const_mul (max C 0)).mono'
        (hint_h.aestronglyMeasurable.mul (hχc.aestronglyMeasurable.mono_measure Measure.restrict_le_self)) ?_
      filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet] with x hx
      rw [norm_mul, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    refine (hintK.integrable_indicator (isClosed_tsupport χ).measurableSet).integrableOn.congr_fun ?_ hU.measurableSet
    intro x _
    by_cases hx : x ∈ tsupport χ
    · simp [hx]
    · simp [hx, image_eq_zero_of_nmem_tsupport hx]
  have hd_cont : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hi1 := hint f₁ h₁.1 _ hd_cont hKd hsubd
  have hi2 := hint f₂ h₂.1 _ hd_cont hKd hsubd
  have hj1 := hint g₁ h₁.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hj2 := hint g₂ h₂.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hlhs : (fun x => (f₁ x + f₂ x) * fderiv ℝ φ x v) =
      fun x => f₁ x * fderiv ℝ φ x v + f₂ x * fderiv ℝ φ x v := by ext x; ring
  have hrhs : (fun x => (g₁ x + g₂ x) * φ x) = fun x => g₁ x * φ x + g₂ x * φ x := by ext x; ring
  rw [hlhs, hrhs, integral_add hi1 hi2, integral_add hj1 hj2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

private theorem chartWeakDerivWord_add {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y)
  | [], _, _, _, _, h₁, h₂ => h₁.add h₂
  | _ :: rest, _, _, _, _, ⟨m₁, hm₁, hg₁⟩, ⟨m₂, hm₂, hg₂⟩ =>
    ⟨fun y => m₁ y + m₂ y, chartWeakDerivWord_add hU rest hm₁ hm₂,
      chartWeakDeriv_add hU hg₁ hg₂⟩

/-- Addition of two `W^{k,2}` functions on an open set `U` is `W^{k,2}`. -/
private theorem isChartSobolev_add {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨fun ab y => F ab y + G ab y, fun ab hab => ?_⟩
  exact ⟨chartWeakDerivWord_add hU (chartDirectionWord ab) (hF ab hab).1 (hG ab hab).1,
    (hF ab hab).2.add (hG ab hab).2⟩

end MapReflection

section PreglueMap

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Bundle the tube and threshold data for pregluing `(m₁, m₂)` in a tube `A : FloerTube q`. -/
structure PreglueThreshold (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A : FloerTube q) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_dom : ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t
  N : ℝ
  hN_nonneg : 0 ≤ N
  h₁_small : ∀ (t : FloerTime) (s : ℝ), N ≤ s →
    m₁.stage.map.u (t, -s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, -s))‖ ≤ ρ / 2
  h₂_small : ∀ (t : FloerTime) (s : ℝ), N ≤ s →
    m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ ≤ ρ / 2
  h₁_onEnd : m₁.stage.map.onEnd false A k δ N
  h₂_onEnd : m₂.stage.map.onEnd true A k δ N

/-- The minimum neck length `L₀` associated with a `PreglueThreshold`. -/
def PreglueThreshold.L₀ {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) : ℝ :=
  max (max (m₁.R : ℝ) (m₂.R : ℝ) + 1) (P.N + 3)

theorem exists_preglueThreshold (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A : FloerTube q) :
    Nonempty (PreglueThreshold m₁ m₂ A) := by
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_ball A
  obtain ⟨N₁, hN₁, h₁⟩ := exists_end_log_small m₁.stage.map false A hρ_pos
  obtain ⟨N₂, hN₂, h₂⟩ := exists_end_log_small m₂.stage.map true A hρ_pos
  let N : ℝ := max N₁ N₂
  have hN0 : 0 ≤ N := hN₁.trans (le_max_left _ _)
  have h₁' : ∀ (t : FloerTime) (s : ℝ), N ≤ s →
      m₁.stage.map.u (t, -s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, -s))‖ ≤ ρ / 2 :=
    fun t s hs => by simpa using h₁ t s ((le_max_left N₁ N₂).trans hs)
  have h₂' : ∀ (t : FloerTime) (s : ℝ), N ≤ s →
      m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ ≤ ρ / 2 :=
    fun t s hs => by simpa using h₂ t s ((le_max_right N₁ N₂).trans hs)
  have htube := FloerLinearization.proved.2.1.1.2
  have h₁_end : m₁.stage.map.onEnd false A k δ N := by
    obtain ⟨B, M, hM0, honB⟩ := m₁.stage.weighted.2 false
    have hinA : m₁.stage.map.inTube false A N := fun y hy => (h₁' (y 0 : FloerTime) (y 1) hy).1
    exact (htube m₁.stage.includeData.1.raw m₁.stage.weighted.1 false B A M N hM0 hN0 honB.1 hinA).1 honB
  have h₂_end : m₂.stage.map.onEnd true A k δ N := by
    obtain ⟨B, M, hM0, honB⟩ := m₂.stage.weighted.2 true
    have hinA : m₂.stage.map.inTube true A N := fun y hy => (h₂' (y 0 : FloerTime) (y 1) hy).1
    exact (htube m₂.stage.includeData.1.raw m₂.stage.weighted.1 true B A M N hM0 hN0 honB.1 hinA).1 honB
  exact ⟨⟨ρ, hρ_pos, hρ_dom, N, hN0, h₁', h₂', h₁_end, h₂_end⟩⟩

theorem contDiff_floerStep : ContDiff ℝ ∞ floerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem floerStep_zero_of_le {s : ℝ} (hs : s ≤ -1) : floerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem floerStep_one_of_le {s : ℝ} (hs : 1 ≤ s) : floerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem floerStep_mem_Icc (s : ℝ) : 0 ≤ floerStep s ∧ floerStep s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Pointwise formula for the preglued map on `FloerTime × ℝ`. -/
def preglueMapFun {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (L : ℝ) (z : FloerTime × ℝ) : T.M :=
  if 1 ≤ z.2 then m₁.stage.map.u (z.1, z.2 - L)
  else if z.2 ≤ -1 then m₂.stage.map.u (z.1, z.2 + L)
  else A.exp z.1 (floerStep z.2 • A.log z.1 (m₁.stage.map.u (z.1, z.2 - L)) +
    (1 - floerStep z.2) • A.log z.1 (m₂.stage.map.u (z.1, z.2 + L)))

/-- On `(-2, 2)`, the convex combination of tube logarithms lies in `closedBall 0 (ρ / 2) ⊆ A.dom`. -/
theorem preglue_neck_log_mem {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    m₁.stage.map.u (t, s - L) ∈ A.image t ∧
    m₂.stage.map.u (t, s + L) ∈ A.image t ∧
    ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
      (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖ ≤ P.ρ / 2 := by
  have hLN : P.N + 3 ≤ L := (le_max_right _ _).trans hL
  have hs_abs := abs_lt.1 hs
  have h1 : P.N ≤ -(s - L) := by linarith
  have h2 : P.N ≤ s + L := by linarith
  have hm1 := P.h₁_small t (-(s - L)) h1
  rw [neg_neg] at hm1
  have hm2 := P.h₂_small t (s + L) h2
  refine ⟨hm1.1, hm2.1, ?_⟩
  obtain ⟨h0, hle1⟩ := floerStep_mem_Icc s
  have h1sub : 0 ≤ 1 - floerStep s := by linarith
  calc ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
          (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖
      ≤ ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L))‖ +
        ‖(1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖ := norm_add_le _ _
    _ = floerStep s * ‖A.log t (m₁.stage.map.u (t, s - L))‖ +
        (1 - floerStep s) * ‖A.log t (m₂.stage.map.u (t, s + L))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1sub]
    _ ≤ floerStep s * (P.ρ / 2) + (1 - floerStep s) * (P.ρ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1.2 h0) (mul_le_mul_of_nonneg_left hm2.2 h1sub)
    _ = P.ρ / 2 := by ring

/-- On the entire open strip `|s| < 2`, `preglueMapFun` agrees with the tube interpolation. -/
theorem preglueMapFun_eq_neck {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, s) =
      A.exp t (floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
        (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))) := by
  obtain ⟨hm1, hm2, -⟩ := preglue_neck_log_mem P hL t hs
  unfold preglueMapFun
  split_ifs with h1 h2
  · rw [floerStep_one_of_le h1, sub_self, one_smul, zero_smul, add_zero, (A.exp_log t _ hm1).2]
  · rw [floerStep_zero_of_le h2, sub_zero, zero_smul, one_smul, zero_add, (A.exp_log t _ hm2).2]
  · rfl

theorem continuous_preglueMapFun {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L) :
    Continuous (preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L) := by
  have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) :=
    ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
  have hquot : Topology.IsQuotientMap (fun z : ℝ × ℝ => ((z.1 : FloerTime), z.2)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
  rw [hquot.continuous_iff]
  change Continuous (fun z : ℝ × ℝ => preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, s₀⟩
  by_cases h1 : 1 < s₀
  · have hopen : IsOpen {z : ℝ × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
    have hev : (fun z : ℝ × ℝ => preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
        =ᶠ[𝓝 (r₀, s₀)] fun z => m₁.stage.map.u ((z.1 : FloerTime), z.2 - L) := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      simp only [preglueMapFun, if_pos (le_of_lt hz)]
    rw [continuousAt_congr hev]
    exact (m₁.stage.map.u.continuous.comp
      ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
        (continuous_snd.sub continuous_const))).continuousAt
  · by_cases h2 : s₀ < -1
    · have hopen : IsOpen {z : ℝ × ℝ | z.2 < -1} := isOpen_lt continuous_snd continuous_const
      have hev : (fun z : ℝ × ℝ => preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
          =ᶠ[𝓝 (r₀, s₀)] fun z => m₂.stage.map.u ((z.1 : FloerTime), z.2 + L) := by
        filter_upwards [hopen.mem_nhds h2] with z hz
        simp only [preglueMapFun, if_neg (show ¬ (1 ≤ z.2) by linarith), if_pos (le_of_lt hz)]
      rw [continuousAt_congr hev]
      exact (m₂.stage.map.u.continuous.comp
        ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
          (continuous_snd.add continuous_const))).continuousAt
    · have hmid : |s₀| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      have hopen : IsOpen {z : ℝ × ℝ | |z.2| < 2} :=
        isOpen_lt continuous_snd.abs continuous_const
      let g : ℝ × ℝ → Fin A.n → ℝ := fun z =>
        floerStep z.2 • A.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2 - L)) +
        (1 - floerStep z.2) • A.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2 + L))
      have hev : (fun z : ℝ × ℝ => preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
          =ᶠ[𝓝 (r₀, s₀)] fun z => A.exp (z.1 : FloerTime) (g z) := by
        filter_upwards [hopen.mem_nhds hmid] with z hz
        exact preglueMapFun_eq_neck P hL (z.1 : FloerTime) hz
      rw [continuousAt_congr hev]
      have hg_cont : ContinuousOn g {z : ℝ × ℝ | |z.2| < 2} := by
        have hlog1 : ContinuousOn
            (fun z : ℝ × ℝ => A.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2 - L)))
            {z : ℝ × ℝ | |z.2| < 2} :=
          A.smoothLog.continuousOn.comp
            (continuous_fst.prod_mk (m₁.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
                (continuous_snd.sub continuous_const)))).continuousOn
            fun z hz => (preglue_neck_log_mem P hL (z.1 : FloerTime) hz).1
        have hlog2 : ContinuousOn
            (fun z : ℝ × ℝ => A.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2 + L)))
            {z : ℝ × ℝ | |z.2| < 2} :=
          A.smoothLog.continuousOn.comp
            (continuous_fst.prod_mk (m₂.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
                (continuous_snd.add continuous_const)))).continuousOn
            fun z hz => (preglue_neck_log_mem P hL (z.1 : FloerTime) hz).2.1
        have hstep : Continuous (fun z : ℝ × ℝ => floerStep z.2) :=
          contDiff_floerStep.continuous.comp continuous_snd
        exact (hstep.continuousOn.smul hlog1).add ((continuous_const.sub hstep).continuousOn.smul hlog2)
      have hdom : ∀ z ∈ {z : ℝ × ℝ | |z.2| < 2}, g z ∈ A.dom (z.1 : FloerTime) := fun z hz =>
        P.hρ_dom _ _ ((preglue_neck_log_mem P hL (z.1 : FloerTime) hz).2.2.trans (by linarith [P.hρ_pos]))
      have hexp : ContinuousOn (fun z : ℝ × ℝ => A.exp (z.1 : FloerTime) (g z)) {z : ℝ × ℝ | |z.2| < 2} :=
        A.smoothExp.continuousOn.comp (continuousOn_fst.prod hg_cont) hdom
      exact hexp.continuousAt (hopen.mem_nhds hmid)

/-- The preglued `FloerCylinderMap T p r`. -/
def preglueMap {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) (L : ℝ) (hL : P.L₀ ≤ L) :
    FloerCylinderMap T p r where
  u := ⟨preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L, continuous_preglueMapFun P hL⟩
  negative := by
    intro W hW hWdiag
    have hneg := m₂.stage.map.negative W hW hWdiag
    have hshift : ∀ᶠ s : ℝ in atBot, ∀ t : AngleCircle,
        (m₂.stage.map.u (unitCircleToAngle.symm t, s + L), t) ∈ W :=
      (Filter.tendsto_atBot_add_const_right atBot L tendsto_id).eventually hneg
    filter_upwards [hshift, eventually_le_atBot (-1 : ℝ)] with s hs hs1 t
    have h1 : ¬ (1 ≤ s) := by linarith
    simpa only [ContinuousMap.coe_mk, preglueMapFun, if_neg h1, if_pos hs1] using hs t
  positive := by
    intro W hW hWdiag
    have hpos := m₁.stage.map.positive W hW hWdiag
    have hshift : ∀ᶠ s : ℝ in atTop, ∀ t : AngleCircle,
        (m₁.stage.map.u (unitCircleToAngle.symm t, s - L), t) ∈ W :=
      (Filter.tendsto_atTop_add_const_right atTop (-L) tendsto_id).eventually hpos
    filter_upwards [hshift, eventually_ge_atTop (1 : ℝ)] with s hs hs1 t
    simpa only [ContinuousMap.coe_mk, preglueMapFun, if_pos hs1] using hs t

theorem preglueMap_pos {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) (s : ℝ) (hs : 1 ≤ s) :
    (preglueMap P L hL).u (t, s) = m₁.stage.map.u (t, s - L) := by
  simp only [preglueMap, ContinuousMap.coe_mk, preglueMapFun, if_pos hs]

theorem preglueMap_neg {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) (s : ℝ) (hs : s ≤ -1) :
    (preglueMap P L hL).u (t, s) = m₂.stage.map.u (t, s + L) := by
  have h1 : ¬ (1 ≤ s) := by linarith
  simp only [preglueMap, ContinuousMap.coe_mk, preglueMapFun, if_neg h1, if_pos hs]

theorem preglueMap_neck {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) (s : ℝ) (hs : |s| ≤ 1) :
    m₁.stage.map.u (t, s - L) ∈ A.image t ∧
    m₂.stage.map.u (t, s + L) ∈ A.image t ∧
    (preglueMap P L hL).u (t, s) =
      A.exp t (floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
        (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))) := by
  have hs2 : |s| < 2 := hs.trans_lt (by norm_num)
  obtain ⟨hm1, hm2, -⟩ := preglue_neck_log_mem P hL t hs2
  exact ⟨hm1, hm2, preglueMapFun_eq_neck P hL t hs2⟩

/-- The preglued map satisfies `(preglueMap P L hL).weighted k δ`. -/
theorem preglueMap_weighted {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L) :
    (preglueMap P L hL).weighted k δ := by
  let uL := preglueMap P L hL
  have hL0 : 0 ≤ L := by
    have := (le_max_right _ _).trans hL
    linarith [P.hN_nonneg]
  have hδ0 : 0 ≤ δ := m₁.stage.small.2.1.le
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  constructor
  · -- 1. `localW k`
    intro x V hV hVc hpatch n e i
    refine isChartSobolev_of_compact_local hV hVc fun y₀ hy₀ => ?_
    by_cases h1 : 1 < y₀ 1
    · -- Region `y 1 > 1`: shifted copy of `m₁.stage.map`
      have hopen1 : IsOpen {y : PlaneCoord | 1 < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      have hopen2 : IsOpen (uL.outward true ⁻¹' (extChartAt T.I x).source) :=
        (isOpen_extChartAt_source x).preimage (Tube.outward_cont uL true)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) y₀ ⟨h1, hpatch hy₀⟩
      let ρ₀ : ℝ := r₁ / 2
      have hρ₀ : 0 < ρ₀ := by positivity
      let B : Set PlaneCoord := ball y₀ ρ₀
      have hclB : closure B ⊆ {y : PlaneCoord | 1 < y 1} ∩
          (uL.outward true ⁻¹' (extChartAt T.I x).source) := fun y hy => by
        rw [closure_ball y₀ hρ₀.ne'] at hy
        exact hball₁ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by dsimp [ρ₀]; linarith)))
      let sh : PlaneCoord := !₂[0, -L]
      let B₁ : Set PlaneCoord := (fun y => y + sh) '' B
      have hB₁_eq : B₁ = ball (y₀ + sh) ρ₀ := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
        · intro hz; refine ⟨z - sh, ?_, sub_add_cancel _ _⟩
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hsub : (z - sh) - y₀ = z - (y₀ + sh) := by abel
          rwa [hsub]
      have hin₁ : m₁.stage.map.inPatch x B₁ := by
        intro z hz
        rw [hB₁_eq, closure_ball _ hρ₀.ne'] at hz
        have hy : z - sh ∈ closure B := by
          rw [closure_ball _ hρ₀.ne', mem_closedBall, dist_eq_norm]
          rw [mem_closedBall, dist_eq_norm] at hz
          have hsub : (z - sh) - y₀ = z - (y₀ + sh) := by abel
          rwa [hsub]
        have h1y : 1 < (z - sh) 1 := (hclB hy).1
        have hsrc : uL.outward true (z - sh) ∈ (extChartAt T.I x).source := (hclB hy).2
        have heq : uL.outward true (z - sh) = m₁.stage.map.outward true z := by
          change uL.u (((z - sh) 0 : FloerTime), (z - sh) 1) = m₁.stage.map.u ((z 0 : FloerTime), z 1)
          rw [preglueMap_pos P hL _ _ h1y.le]
          have h0 : (z - sh) 0 = z 0 := by simp [sh]
          have h1' : (z - sh) 1 - L = z 1 := by simp [sh]
          rw [h0, h1']
        rwa [← heq]
      have hsob₁ := m₁.stage.weighted.1 x B₁ (by rw [hB₁_eq]; exact isOpen_ball)
        (by rw [hB₁_eq, closure_ball _ hρ₀.ne']; exact isCompact_closedBall _ _) hin₁ n e i
      have hshift := isChartSobolev_comp_add_right (U := B) (v := sh) hsob₁
      refine ⟨B, isOpen_ball, mem_ball_self hρ₀, ?_⟩
      obtain ⟨G, hG⟩ := hshift
      refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have h1y : 1 < y 1 := (hclB (subset_closure hy)).1
      show uL.coord x e y i = m₁.stage.map.coord x e (y + sh) i
      simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
      have h0 : (y + sh) 0 = y 0 := by simp [sh]
      have h1' : (y + sh) 1 = y 1 - L := by simp [sh]; ring
      rw [preglueMap_pos P hL _ _ h1y.le, h0, h1']
    · by_cases h2 : y₀ 1 < -1
      · -- Region `y 1 < -1`: shifted copy of `m₂.stage.map`
        have hopen1 : IsOpen {y : PlaneCoord | y 1 < -1} :=
          isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
        have hopen2 : IsOpen (uL.outward true ⁻¹' (extChartAt T.I x).source) :=
          (isOpen_extChartAt_source x).preimage (Tube.outward_cont uL true)
        obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) y₀ ⟨h2, hpatch hy₀⟩
        let ρ₀ : ℝ := r₁ / 2
        have hρ₀ : 0 < ρ₀ := by positivity
        let B : Set PlaneCoord := ball y₀ ρ₀
        have hclB : closure B ⊆ {y : PlaneCoord | y 1 < -1} ∩
            (uL.outward true ⁻¹' (extChartAt T.I x).source) := fun y hy => by
          rw [closure_ball y₀ hρ₀.ne'] at hy
          exact hball₁ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by dsimp [ρ₀]; linarith)))
        let sh : PlaneCoord := !₂[0, L]
        let B₂ : Set PlaneCoord := (fun y => y + sh) '' B
        have hB₂_eq : B₂ = ball (y₀ + sh) ρ₀ := by
          ext z
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
          · intro hz; refine ⟨z - sh, ?_, sub_add_cancel _ _⟩
            rw [mem_ball, dist_eq_norm] at hz ⊢
            have hsub : (z - sh) - y₀ = z - (y₀ + sh) := by abel
            rwa [hsub]
        have hin₂ : m₂.stage.map.inPatch x B₂ := by
          intro z hz
          rw [hB₂_eq, closure_ball _ hρ₀.ne'] at hz
          have hy : z - sh ∈ closure B := by
            rw [closure_ball _ hρ₀.ne', mem_closedBall, dist_eq_norm]
            rw [mem_closedBall, dist_eq_norm] at hz
            have hsub : (z - sh) - y₀ = z - (y₀ + sh) := by abel
            rwa [hsub]
          have h2y : (z - sh) 1 < -1 := (hclB hy).1
          have hsrc : uL.outward true (z - sh) ∈ (extChartAt T.I x).source := (hclB hy).2
          have heq : uL.outward true (z - sh) = m₂.stage.map.outward true z := by
            change uL.u (((z - sh) 0 : FloerTime), (z - sh) 1) = m₂.stage.map.u ((z 0 : FloerTime), z 1)
            rw [preglueMap_neg P hL _ _ h2y.le]
            have h0 : (z - sh) 0 = z 0 := by simp [sh]
            have h1' : (z - sh) 1 + L = z 1 := by simp [sh]
            rw [h0, h1']
          rwa [← heq]
        have hsob₂ := m₂.stage.weighted.1 x B₂ (by rw [hB₂_eq]; exact isOpen_ball)
          (by rw [hB₂_eq, closure_ball _ hρ₀.ne']; exact isCompact_closedBall _ _) hin₂ n e i
        have hshift := isChartSobolev_comp_add_right (U := B) (v := sh) hsob₂
        refine ⟨B, isOpen_ball, mem_ball_self hρ₀, ?_⟩
        obtain ⟨G, hG⟩ := hshift
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h2y : y 1 < -1 := (hclB (subset_closure hy)).1
        show uL.coord x e y i = m₂.stage.map.coord x e (y + sh) i
        simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
        have h0 : (y + sh) 0 = y 0 := by simp [sh]
        have h1' : (y + sh) 1 = y 1 + L := by simp [sh]
        rw [preglueMap_neg P hL _ _ h2y.le, h0, h1']
      · -- Neck region `|y₀ 1| ≤ 1`: compose smooth `e ∘ extChartAt x ∘ A.exp` with `W^{k,2}` logs
        letI := T.σ.manifold
        letI := T.σ.finite
        have hmid : |y₀ 1| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        let W : Set (ℝ × (Fin A.n → ℝ)) :=
          {z | z.2 ∈ A.dom (z.1 : FloerTime) ∧ A.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
        have hW : IsOpen W :=
          A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source x)
        let Φ : ℝ × (Fin A.n → ℝ) → Fin n → ℝ :=
          fun z => e (extChartAt T.I x (A.exp (z.1 : FloerTime) z.2))
        have hΦ : ContDiffOn ℝ ∞ Φ W := by
          have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞
              (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) W :=
            A.smoothExp.mono fun _ hz => hz.1
          have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, T.E) ∞
              (fun z : ℝ × (Fin A.n → ℝ) => extChartAt T.I x (A.exp (z.1 : FloerTime) z.2)) W :=
            (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
              (fun _ hz => by simpa [extChartAt_source] using hz.2)
          exact e.contDiff.comp_contDiffOn (by
            have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
            simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
        let v : PlaneCoord → Fin A.n → ℝ := fun y =>
          floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
          (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))
        let O : Set PlaneCoord := {y : PlaneCoord | |y 1| < 2}
        have hO : IsOpen O := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const
        have hv_cont : ContinuousOn (fun y : PlaneCoord => (y 0, v y)) O := by
          have hlog1 : ContinuousOn
              (fun y : PlaneCoord => A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))) O :=
            A.smoothLog.continuousOn.comp
              ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
                (m₁.stage.map.u.continuous.comp
                  ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
                    ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const)))).continuousOn
              fun y hy => (preglue_neck_log_mem P hL (y 0 : FloerTime) hy).1
          have hlog2 : ContinuousOn
              (fun y : PlaneCoord => A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) O :=
            A.smoothLog.continuousOn.comp
              ((EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
                (m₂.stage.map.u.continuous.comp
                  ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
                    ((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const)))).continuousOn
              fun y hy => (preglue_neck_log_mem P hL (y 0 : FloerTime) hy).2.1
          have hstep : Continuous (fun y : PlaneCoord => floerStep (y 1)) :=
            contDiff_floerStep.continuous.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
          exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod
            ((hstep.continuousOn.smul hlog1).add ((continuous_const.sub hstep).continuousOn.smul hlog2))
        have hy₀W : (y₀ 0, v y₀) ∈ W := by
          refine ⟨P.hρ_dom _ _ ((preglue_neck_log_mem P hL (y₀ 0 : FloerTime) hmid).2.2.trans
            (by linarith [P.hρ_pos])), ?_⟩
          have heq : A.exp (y₀ 0 : FloerTime) (v y₀) = uL.outward true y₀ :=
            (preglueMapFun_eq_neck P hL (y₀ 0 : FloerTime) hmid).symm
          rw [heq]
          exact hpatch hy₀
        have hpreW : IsOpen (O ∩ (fun y : PlaneCoord => (y 0, v y)) ⁻¹' W) :=
          hv_cont.isOpen_inter_preimage hO hW
        obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hpreW y₀ ⟨hmid, hy₀W⟩
        let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
        let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
        have hclU₀ : closure U₀ ⊆ O ∩ (fun y : PlaneCoord => (y 0, v y)) ⁻¹' W := fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
        have hU₀c : IsCompact (closure U₀) := by
          rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
        have hLN : P.N + 3 ≤ L := (le_max_right _ _).trans hL
        -- `W^{k,2}` of first log term `y ↦ A.log (y 0) (u₁(y 0, y 1 - L))` on `U₀`
        have hsob_log1 : IsChartSobolevVec U₀ k 2
            (fun y => A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))) := by
          let sh₁ : PlaneCoord := !₂[0, -L]
          let U₁ : Set PlaneCoord := reflectIso '' (Homeomorph.addRight sh₁ '' U₀)
          have hU₁_open : IsOpen U₁ :=
            reflectIso.toHomeomorph.isOpenMap _ ((Homeomorph.addRight sh₁).isOpenMap _ isOpen_ball)
          have hU₁_comp : IsCompact (closure U₁) := by
            have hcl1 : closure U₁ = reflectIso '' (Homeomorph.addRight sh₁ '' closure U₀) := by
              change closure (reflectIso.toHomeomorph '' (Homeomorph.addRight sh₁ '' U₀)) = _
              rw [← reflectIso.toHomeomorph.image_closure, ← (Homeomorph.addRight sh₁).image_closure]
              rfl
            rw [hcl1]
            exact (hU₀c.image (Homeomorph.addRight sh₁).continuous).image reflectIso.continuous
          have hU₁_sub : closure U₁ ⊆ endStrip P.N := by
            have hcl1 : closure U₁ = reflectIso '' (Homeomorph.addRight sh₁ '' closure U₀) := by
              change closure (reflectIso.toHomeomorph '' (Homeomorph.addRight sh₁ '' U₀)) = _
              rw [← reflectIso.toHomeomorph.image_closure, ← (Homeomorph.addRight sh₁).image_closure]
              rfl
            rw [hcl1]
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            have hyO : |y 1| < 2 := (hclU₀ hy).1
            have hy1 : (reflectIso (y + sh₁)) 1 = -(y 1 - L) := by
              rw [reflectIso_apply_one]; simp [sh₁]; ring
            change P.N < (reflectIso (y + sh₁)) 1
            rw [hy1]; linarith [(abs_lt.1 hyO).2]
          intro j
          have htail1 : IsChartSobolev U₁ k 2 (fun z => m₁.stage.map.logAt false A z j) :=
            isChartSobolev_of_tail hδ0 P.hN_nonneg P.h₁_onEnd.2 hU₁_open hU₁_comp hU₁_sub j
          have h1' := isChartSobolev_comp_add_right (U := U₀) (v := sh₁)
            (isChartSobolev_comp_reflect ((Homeomorph.addRight sh₁).isOpenMap _ isOpen_ball) htail1)
          obtain ⟨G, hG⟩ := h1'
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards with y
          show A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) j =
            m₁.stage.map.logAt false A (reflectIso (y + sh₁)) j
          have h0 : (reflectIso (y + sh₁)) 0 = y 0 := by rw [reflectIso_apply_zero]; simp [sh₁]
          have h1'' : (reflectIso (y + sh₁)) 1 = -(y 1 - L) := by
            rw [reflectIso_apply_one]; simp [sh₁]; ring
          simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte,
            h0, h1'', neg_neg]
        -- `W^{k,2}` of second log term `y ↦ A.log (y 0) (u₂(y 0, y 1 + L))` on `U₀`
        have hsob_log2 : IsChartSobolevVec U₀ k 2
            (fun y => A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) := by
          let sh₂ : PlaneCoord := !₂[0, L]
          let U₂ : Set PlaneCoord := Homeomorph.addRight sh₂ '' U₀
          have hU₂_open : IsOpen U₂ := (Homeomorph.addRight sh₂).isOpenMap _ isOpen_ball
          have hU₂_comp : IsCompact (closure U₂) := by
            rw [← (Homeomorph.addRight sh₂).image_closure]
            exact hU₀c.image (Homeomorph.addRight sh₂).continuous
          have hU₂_sub : closure U₂ ⊆ endStrip P.N := by
            rw [← (Homeomorph.addRight sh₂).image_closure]
            rintro _ ⟨y, hy, rfl⟩
            have hyO : |y 1| < 2 := (hclU₀ hy).1
            have hy1 : (y + sh₂) 1 = y 1 + L := by simp [sh₂]
            change P.N < (y + sh₂) 1
            rw [hy1]; linarith [(abs_lt.1 hyO).1]
          intro j
          have htail2 : IsChartSobolev U₂ k 2 (fun z => m₂.stage.map.logAt true A z j) :=
            isChartSobolev_of_tail hδ0 P.hN_nonneg P.h₂_onEnd.2 hU₂_open hU₂_comp hU₂_sub j
          have h2' := isChartSobolev_comp_add_right (U := U₀) (v := sh₂) htail2
          obtain ⟨G, hG⟩ := h2'
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards with y
          show A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L)) j =
            m₂.stage.map.logAt true A (y + sh₂) j
          have h0 : (y + sh₂) 0 = y 0 := by simp [sh₂]
          have h1'' : (y + sh₂) 1 = y 1 + L := by simp [sh₂]
          simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, ↓reduceIte, h0, h1'']
        -- Combine with `floerStep` smooth multipliers
        have hstep_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => floerStep (y 1)) :=
          contDiff_floerStep.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
        have hsob_t1 := isChartSobolevVec_smul_smooth isOpen_ball hU₀c hstep_cd hsob_log1
        have hsob_t2 := isChartSobolevVec_smul_smooth isOpen_ball hU₀c
          ((contDiff_const (c := (1 : ℝ))).sub hstep_cd) hsob_log2
        have hv_sob : ∀ j, IsChartSobolev U₀ k 2 (fun y => v y j) := fun j =>
          isChartSobolev_add isOpen_ball (hsob_t1 j) (hsob_t2 j)
        -- Apply `compositionGeneralBound` on `B₀ ⋐ U₀`
        have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, v y)) '' closure U₀) :=
          hU₀c.image_of_continuousOn (hv_cont.mono fun y hy => (hclU₀ hy).1)
        have hKW : (fun y : PlaneCoord => (y 0, v y)) '' closure U₀ ⊆ W := by
          rintro _ ⟨y, hy, rfl⟩; exact (hclU₀ hy).2
        have hRne : (∑ j, chartSobolevENorm U₀ k 2 (fun y => v y j)) ≠ ⊤ :=
          ENNReal.sum_ne_top.2 fun j _ =>
            FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hv_sob j)
        have hBU : IsChartRelCompact B₀ U₀ :=
          ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _,
            fun y hy => by
              rw [closure_ball y₀ (by positivity)] at hy
              exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
        obtain ⟨_, _, hcomp⟩ := Tube.Comp.compositionGeneralBound
          A.n n k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp hKW Φ hΦ _ hRne
        have hres := (hcomp v
          (continuous_snd.comp_continuousOn (hv_cont.mono fun y hy => (hclU₀ (subset_closure hy)).1))
          (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
        refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), ?_⟩
        obtain ⟨G, hG⟩ := hres i
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hyO : |y 1| < 2 := (hclU₀ (subset_closure (hBU.2 (subset_closure hy)))).1
        show uL.coord x e y i = Φ (y 0, v y) i
        simp only [FloerCylinderMap.coord, Φ]
        have heq : uL.outward true y = A.exp (y 0 : FloerTime) (v y) :=
          preglueMapFun_eq_neck P hL (y 0 : FloerTime) hyO
        rw [heq]
  · -- 2. Weighted tails on both ends
    intro b
    cases b with
    | true =>
      obtain ⟨A₁, N₁, hN₁0, hon₁⟩ := m₁.stage.weighted.2 true
      let M : ℝ := max 1 (N₁ + L)
      refine ⟨A₁, M, le_trans (by norm_num) (le_max_left _ _), ?_, ?_⟩
      · intro y hy
        have hy1 : 1 ≤ y 1 := (le_max_left _ _).trans hy
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have hpt : uL.outward true y = m₁.stage.map.outward true (y + !₂[0, -L]) := by
          change uL.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          rw [preglueMap_pos P hL _ _ hy1, h0, h1]
        change uL.outward true y ∈ A₁.image (y 0 : FloerTime)
        rw [hpt, ← h0]
        exact hon₁.1 (y + !₂[0, -L]) (by rw [h1]; linarith [(le_max_right 1 (N₁ + L)).trans hy])
      · have hsh := floerTailBound_shift (δ := δ) hL0 (le_max_right 1 (N₁ + L)) hon₁.2
        obtain ⟨G, hG, hlt⟩ := hsh
        refine ⟨G, fun j ab hab => ?_, hlt⟩
        refine ⟨?_, (hG j ab hab).2.1, (hG j ab hab).2.2⟩
        refine (chartWeakDerivWord_congr _ _ ?_ _).2 (hG j ab hab).1
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hy1 : 1 ≤ y 1 := ((le_max_left 1 _).trans hy.le)
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        show uL.logAt true A₁ y j = m₁.stage.map.logAt true A₁ (y + !₂[0, -L]) j
        simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, ↓reduceIte, h0, h1]
        rw [preglueMap_pos P hL _ _ hy1]
    | false =>
      obtain ⟨A₂, N₂, hN₂0, hon₂⟩ := m₂.stage.weighted.2 false
      let M : ℝ := max 1 (N₂ + L)
      refine ⟨A₂, M, le_trans (by norm_num) (le_max_left _ _), ?_, ?_⟩
      · intro y hy
        have hy1 : -(y 1) ≤ -1 := by linarith [(le_max_left 1 _).trans hy]
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have hpt : uL.outward false y = m₂.stage.map.outward false (y + !₂[0, -L]) := by
          change uL.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
          rw [preglueMap_neg P hL _ _ hy1, h0, h1]
          congr 2; ring
        change uL.outward false y ∈ A₂.image (y 0 : FloerTime)
        rw [hpt, ← h0]
        exact hon₂.1 (y + !₂[0, -L]) (by rw [h1]; linarith [(le_max_right 1 (N₂ + L)).trans hy])
      · have hsh := floerTailBound_shift (δ := δ) hL0 (le_max_right 1 (N₂ + L)) hon₂.2
        obtain ⟨G, hG, hlt⟩ := hsh
        refine ⟨G, fun j ab hab => ?_, hlt⟩
        refine ⟨?_, (hG j ab hab).2.1, (hG j ab hab).2.2⟩
        refine (chartWeakDerivWord_congr _ _ ?_ _).2 (hG j ab hab).1
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hy' : M < y 1 := hy
        have hy1 : -(y 1) ≤ -1 := by linarith [(le_max_left 1 _).trans hy'.le]
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        show uL.logAt false A₂ y j = m₂.stage.map.logAt false A₂ (y + !₂[0, -L]) j
        simp only [FloerCylinderMap.logAt, FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte, h0, h1]
        rw [preglueMap_neg P hL _ _ hy1]
        congr 3; ring

end PreglueMap

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
