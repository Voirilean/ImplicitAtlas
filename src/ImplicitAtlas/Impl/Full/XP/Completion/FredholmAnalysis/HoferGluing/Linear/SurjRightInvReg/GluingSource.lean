import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Neumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedSpace
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingCut
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.MetricCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.MetricContinuity

/-!
# Source gluing operators (`GlueW₁`, `GlueW₂`) and `L`-uniform `L²` bound

Constructs the slow-ramp cutoffs `gam1 L`, `gam2 L` on `[-L/2, -L/4]` and `[L/4, L/2]`,
the bounded linear source gluing operators `GlueW₁ : P₁.W₀ →L[ℝ] d.glued.W` and
`GlueW₂ : P₂.W₀ →L[ℝ] d.glued.W` via `tubeTransport`, and proves the `L`-uniform `L²` bound
`gluedL2NormSq d hL2 I (e (a₁, a₂), GlueW₁ w₁ + GlueW₂ w₂) ≤ C_W * (‖(a₁, w₁)‖ ^ 2 + ‖(a₂, w₂)‖ ^ 2)`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels (four_le_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (isFloerTail_of_zero_far)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip tubeMetricEntry floerMetric_tube_expand continuousOn_gAt_scalar
    continuousOn_tubeMetricEntry)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal

/-! ### 1. Slow-ramp cutoffs `gam1` and `gam2` -/
section SlowRamp

/-- Slow-ramp cutoff for `GlueW₁`: `0` on `s ≤ -L/2`, `1` on `-L/4 ≤ s`, smooth transition on
`[-L/2, -L/4]`. -/
def gam1 (L s : ℝ) : ℝ := Real.smoothTransition ((s + L / 2) / (L / 4))

/-- Slow-ramp cutoff for `GlueW₂`: `0` on `L/2 ≤ s`, `1` on `s ≤ L/4`, smooth transition on
`[L/4, L/2]`. -/
def gam2 (L s : ℝ) : ℝ := Real.smoothTransition ((L / 2 - s) / (L / 4))

theorem gam1_contDiff (L : ℝ) : ContDiff ℝ ∞ (gam1 L) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const (L / 4))

theorem gam2_contDiff (L : ℝ) : ContDiff ℝ ∞ (gam2 L) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (L / 4))

theorem gam1_nonneg (L s : ℝ) : 0 ≤ gam1 L s := Real.smoothTransition.nonneg _
theorem gam1_le_one (L s : ℝ) : gam1 L s ≤ 1 := Real.smoothTransition.le_one _
theorem abs_gam1_le_one (L s : ℝ) : |gam1 L s| ≤ 1 :=
  abs_le.2 ⟨by linarith [gam1_nonneg L s], gam1_le_one L s⟩

theorem gam2_nonneg (L s : ℝ) : 0 ≤ gam2 L s := Real.smoothTransition.nonneg _
theorem gam2_le_one (L s : ℝ) : gam2 L s ≤ 1 := Real.smoothTransition.le_one _
theorem abs_gam2_le_one (L s : ℝ) : |gam2 L s| ≤ 1 :=
  abs_le.2 ⟨by linarith [gam2_nonneg L s], gam2_le_one L s⟩

theorem gam1_zero_of_le {L s : ℝ} (hL : 0 < L) (hs : s ≤ -L / 2) : gam1 L s = 0 := by
  unfold gam1
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem gam1_one_of_le {L s : ℝ} (hL : 0 < L) (hs : -L / 4 ≤ s) : gam1 L s = 1 := by
  unfold gam1
  exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem gam2_zero_of_le {L s : ℝ} (hL : 0 < L) (hs : L / 2 ≤ s) : gam2 L s = 0 := by
  unfold gam2
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem gam2_one_of_le {L s : ℝ} (hL : 0 < L) (hs : s ≤ L / 4) : gam2 L s = 1 := by
  unfold gam2
  exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem deriv_gam1_eq_zero_of_le {L s : ℝ} (hL : 0 < L) (hs : s < -L / 2 ∨ -L / 4 < s) :
    deriv (gam1 L) s = 0 := by
  rcases hs with h1 | h2
  · have hev : gam1 L =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun x hx => gam1_zero_of_le hL (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  · have hev : gam1 L =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun x hx => gam1_one_of_le hL (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]

theorem deriv_gam2_eq_zero_of_le {L s : ℝ} (hL : 0 < L) (hs : s < L / 4 ∨ L / 2 < s) :
    deriv (gam2 L) s = 0 := by
  rcases hs with h1 | h2
  · have hev : gam2 L =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun x hx => gam2_one_of_le hL (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  · have hev : gam2 L =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun x hx => gam2_zero_of_le hL (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]

theorem exists_deriv_gam_bound :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (L s : ℝ), 0 < L →
      |deriv (gam1 L) s| ≤ C_g / L ∧ |deriv (gam2 L) s| ≤ C_g / L := by
  have hcd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcd.continuousOn
  refine ⟨4 * max B 1, by positivity, fun L s hL => ?_⟩
  have hB1 : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ max B 1 := fun x => by
    by_cases h0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun y hy =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans (by norm_num) (le_max_right B 1)
    · by_cases h1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun y hy =>
            Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans (by norm_num) (le_max_right B 1)
      · exact (hB x ⟨not_lt.1 h0, not_lt.1 h1⟩).trans (le_max_left B 1)
  have hd1 : deriv (gam1 L) s = deriv Real.smoothTransition ((s + L / 2) / (L / 4)) * (4 / L) := by
    have h1 : HasDerivAt (fun x : ℝ => (x + L / 2) / (L / 4)) (1 / (L / 4)) s :=
      ((hasDerivAt_id s).add_const (L / 2)).div_const (L / 4)
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((s + L / 2) / (L / 4))) ((s + L / 2) / (L / 4)) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have hc := (h2.comp s h1).deriv
    change deriv (gam1 L) s = _
    rw [show gam1 L = Real.smoothTransition ∘ fun x => (x + L / 2) / (L / 4) from rfl, hc]
    field_simp [hL.ne']
  have hd2 : deriv (gam2 L) s = deriv Real.smoothTransition ((L / 2 - s) / (L / 4)) * (-(4 / L)) := by
    have h1 : HasDerivAt (fun x : ℝ => (L / 2 - x) / (L / 4)) ((-1) / (L / 4)) s :=
      ((hasDerivAt_id s).const_sub (L / 2)).div_const (L / 4)
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((L / 2 - s) / (L / 4))) ((L / 2 - s) / (L / 4)) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have hc := (h2.comp s h1).deriv
    change deriv (gam2 L) s = _
    rw [show gam2 L = Real.smoothTransition ∘ fun x => (L / 2 - x) / (L / 4) from rfl, hc]
    field_simp [hL.ne']
  constructor
  · rw [hd1, abs_mul, abs_of_pos (by positivity : 0 < 4 / L)]
    calc |deriv Real.smoothTransition ((s + L / 2) / (L / 4))| * (4 / L)
        ≤ max B 1 * (4 / L) := mul_le_mul_of_nonneg_right (hB1 _) (by positivity)
      _ = 4 * max B 1 / L := by ring
  · rw [hd2, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / L)]
    calc |deriv Real.smoothTransition ((L / 2 - s) / (L / 4))| * (4 / L)
        ≤ max B 1 * (4 / L) := mul_le_mul_of_nonneg_right (hB1 _) (by positivity)
      _ = 4 * max B 1 / L := by ring

end SlowRamp

/-! ### 2. Extended half-neck tube containment -/

section HalfNeckTube

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- For sufficiently large `L`, `u₁ (t, s)` lies in `A.image t` with `‖A.log t ·‖ < ε/2` on
`s ≤ 4 - L`, `u₂ (t, s)` on `L - 4 ≤ s`, and `u₃ (t, s)` on the entire half-neck `|s| ≤ L/2 + 2`. -/
theorem exists_halfNeck_inTube
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < ε → v ∈ A.dom t) ∧
    ∃ L₀ : ℝ, 8 ≤ L₀ ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L₀ ≤ L →
      (∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L / 2 →
        m₁.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, s))‖ < ε / 2) ∧
      (∀ (t : FloerTime) (s : ℝ), L / 2 - 4 ≤ s →
        m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ < ε / 2) ∧
      (∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 →
        d.glued.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (d.glued.stage.map.u (t, s))‖ < ε / 2) := by
  obtain ⟨ε, hε, hdom⟩ := tube_dom_ball A
  obtain ⟨R₁, hR₁⟩ := eventually_inTube_norm_lt m₁.stage.map false A (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := eventually_inTube_norm_lt m₂.stage.map true A (half_pos hε)
  let R : ℝ := max (max R₁ R₂) 4
  refine ⟨ε, hε, hdom, 2 * R + 8, by linarith [le_max_right (max R₁ R₂) 4], fun L d hd hL => ?_⟩
  have hL8 : 8 ≤ L := by linarith [le_max_right (max R₁ R₂) 4]
  have hm1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L / 2 →
      m₁.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, s))‖ < ε / 2 := by
    intro t s hs
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t
    have hR1_le : R₁ ≤ -s := by
      have : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have h := hR₁ !₂[t₀, -s] hR1_le
    have h0 : ((!₂[t₀, -s] : PlaneCoord) 0 : FloerTime) = t := by simpa using ht₀
    have hout : m₁.stage.map.outward false !₂[t₀, -s] = m₁.stage.map.u (t, s) := by
      simp [FloerCylinderMap.outward, ht₀]
    rwa [h0, hout] at h
  have hm2 : ∀ (t : FloerTime) (s : ℝ), L / 2 - 4 ≤ s →
      m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ < ε / 2 := by
    intro t s hs
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t
    have hR2_le : R₂ ≤ s := by
      have : R₂ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have h := hR₂ !₂[t₀, s] hR2_le
    have h0 : ((!₂[t₀, s] : PlaneCoord) 0 : FloerTime) = t := by simpa using ht₀
    have hout : m₂.stage.map.outward true !₂[t₀, s] = m₂.stage.map.u (t, s) := by
      simp [FloerCylinderMap.outward, ht₀]
    rwa [h0, hout] at h
  refine ⟨hm1, hm2, fun t s hs => ?_⟩
  have hs' := abs_le.mp hs
  by_cases h1 : 1 ≤ s
  · rw [hd.2.2.2.2.2.1 t s h1]
    exact hm1 t (s - L) (by linarith)
  · by_cases h2 : s ≤ -1
    · rw [hd.2.2.2.2.2.2.1 t s h2]
      exact hm2 t (s + L) (by linarith)
    · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hpg := hd.2.2.2.2.2.2.2 t s habs
      rw [hpg.2.2]
      have hst0 : 0 ≤ floerStep s := Real.smoothTransition.nonneg _
      have hst1 : floerStep s ≤ 1 := Real.smoothTransition.le_one _
      have hv1 : ‖A.log t (m₁.stage.map.u (t, s - L))‖ < ε / 2 := (hm1 t (s - L) (by linarith)).2
      have hv2 : ‖A.log t (m₂.stage.map.u (t, s + L))‖ < ε / 2 := (hm2 t (s + L) (by linarith)).2
      set v := floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
        (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))
      have hv_lt : ‖v‖ < ε / 2 := by
        calc ‖v‖
            ≤ ‖floerStep s • A.log t (m₁.stage.map.u (t, s - L))‖ +
              ‖(1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L))‖ := norm_add_le _ _
          _ = floerStep s * ‖A.log t (m₁.stage.map.u (t, s - L))‖ +
              (1 - floerStep s) * ‖A.log t (m₂.stage.map.u (t, s + L))‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hst0,
                  Real.norm_of_nonneg (by linarith)]
          _ < floerStep s * (ε / 2) + (1 - floerStep s) * (ε / 2) := by
                rcases eq_or_lt_of_le hst0 with h0 | h0
                · rw [← h0]; linarith
                · rcases eq_or_lt_of_le hst1 with h1' | h1'
                  · rw [h1']; linarith
                  · exact add_lt_add (mul_lt_mul_of_pos_left hv1 h0)
                      (mul_lt_mul_of_pos_left hv2 (by linarith))
          _ = ε / 2 := by ring
      have hv_dom : v ∈ A.dom t := hdom t v (by linarith)
      have hle := A.log_exp t v hv_dom
      exact ⟨hle.1, by rwa [hle.2]⟩

end HalfNeckTube

/-! ### 3. Source gluing representatives `glueW1Rep`, `glueW2Rep` and boundedness -/

section SourceGlueReps

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- Representative of `GlueW₁ : P₁.W₀ →L[ℝ] d.glued.W` using `gam1 L` and `tubeTransport`. -/
def glueW1Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ₁ : FloerAlong m₁.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  if 1 ≤ y 1 then ξ₁ (y - !₂[0, L])
  else if y 1 ≤ -L / 2 then 0
  else tubeTransport A m₁.stage.includeData.1.raw.liftMap d.glued.stage.includeData.1.raw.liftMap
    (gam1 L) (-L) ξ₁ y

/-- Representative of `GlueW₂ : P₂.W₀ →L[ℝ] d.glued.W` using `gam2 L` and `tubeTransport`. -/
def glueW2Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ₂ : FloerAlong m₂.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  if y 1 ≤ -1 then ξ₂ (y + !₂[0, L])
  else if L / 2 ≤ y 1 then 0
  else tubeTransport A m₂.stage.includeData.1.raw.liftMap d.glued.stage.includeData.1.raw.liftMap
    (gam2 L) L ξ₂ y

private theorem glueW1Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ ζ : FloerAlong m₁.stage.includeData.1.raw) :
    glueW1Rep d A L (ξ + ζ) = glueW1Rep d A L ξ + glueW1Rep d A L ζ := by
  funext y; simp only [Pi.add_apply, glueW1Rep]; split_ifs
  · rfl
  · simp
  · exact tubeTransport_add A _ _ _ _ ξ ζ y

private theorem glueW1Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (c : ℝ) (ξ : FloerAlong m₁.stage.includeData.1.raw) :
    glueW1Rep d A L (c • ξ) = c • glueW1Rep d A L ξ := by
  funext y; simp only [Pi.smul_apply, glueW1Rep]; split_ifs
  · rfl
  · simp
  · exact tubeTransport_smul A _ _ _ _ c ξ y

private theorem glueW2Rep_add (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ ζ : FloerAlong m₂.stage.includeData.1.raw) :
    glueW2Rep d A L (ξ + ζ) = glueW2Rep d A L ξ + glueW2Rep d A L ζ := by
  funext y; simp only [Pi.add_apply, glueW2Rep]; split_ifs
  · rfl
  · simp
  · exact tubeTransport_add A _ _ _ _ ξ ζ y

private theorem glueW2Rep_smul (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (c : ℝ) (ξ : FloerAlong m₂.stage.includeData.1.raw) :
    glueW2Rep d A L (c • ξ) = c • glueW2Rep d A L ξ := by
  funext y; simp only [Pi.smul_apply, glueW2Rep]; split_ifs
  · rfl
  · simp
  · exact tubeTransport_smul A _ _ _ _ c ξ y

private theorem liftMap_periodic_src (x : FloerOperatorDatum) :
    Function.Periodic x.raw.liftMap (planeDir 0) := fun z => by
  show x.raw.map.u (((z + planeDir 0) 0 : FloerTime), (z + planeDir 0) 1) =
    x.raw.map.u ((z 0 : FloerTime), z 1)
  have h0 : ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
    have : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
    have h1_zero : ((1 : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
    rw [this, AddCircle.coe_add, h1_zero, add_zero]
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  rw [h0, h1]

private theorem tubeTransport_periodic_src {q : FloerEnd T} (A : FloerTube q)
    {u_src u_dst : PlaneCoord → T.M}
    (hu_s : Function.Periodic u_src (planeDir 0))
    (hu_d : Function.Periodic u_dst (planeDir 0))
    (ψ : ℝ → ℝ) (c₀ : ℝ) {ξ : PlaneCoord → T.E} (hper : IsPeriodicAE ξ) :
    IsPeriodicAE (tubeTransport A u_src u_dst ψ c₀ ξ) := by
  have hsh := (measurePreserving_add_right volume !₂[0, c₀]).quasiMeasurePreserving.ae hper
  filter_upwards [hsh] with z hz
  have h0 : ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
    have : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
    have h1_zero : ((1 : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
    rw [this, AddCircle.coe_add, h1_zero, add_zero]
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  have hcomm : z + planeDir 0 + !₂[0, c₀] = (z + !₂[0, c₀]) + planeDir 0 := by abel
  unfold tubeTransport
  rw [h0, h1, hcomm, hu_s, hu_d, hz]

private theorem glueW1Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L / 2 → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {ξ₁ : FloerAlong m₁.stage.includeData.1.raw}
    (hξ₁ : ξ₁ ∈ mixedSourceCarrier P₁.choice false) :
    glueW1Rep d A L ξ₁ ∈ d.glued.src.choice.sourceCarrier := by
  let x₁ := m₁.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k := four_le_order x₁
  have hLpos : 0 < L := by linarith
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, -L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord)).quasiMeasurePreserving
  have hper : IsPeriodicAE (glueW1Rep d A L ξ₁) := by
    have hsh := hshift_vol.ae hξ₁.1
    have htr := tubeTransport_periodic_src A (liftMap_periodic_src x₁) (liftMap_periodic_src x₃)
      (gam1 L) (-L) hξ₁.1
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, L] = (z + !₂[0, -L]) + planeDir 0 := by
      ext i; fin_cases i <;> simp [planeDir]; ring
    have hsub : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    unfold glueW1Rep; rw [h1]; split_ifs
    · rw [hcomm, hsub]; exact hz1
    · rfl
    · exact hz2
  have hloc : x₃.raw.IsLocalSobolev k (glueW1Rep d A L ξ₁) := by
    refine isLocalSobolev_three_region A (x_src := x₁) (x_dst := x₃) rfl rfl rfl hk4 le_rfl
      (gam1 L) (gam1_contDiff L) (-L)
      (Set.Ioi (1 : ℝ)) (Set.Iio (-L / 2)) (Set.Ioo (-L / 2 - 1) 2)
      isOpen_Ioi isOpen_Iio isOpen_Ioo
      (fun s => by
        by_cases h1 : 1 < s; · exact Or.inl h1
        by_cases h2 : s < -L / 2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : 1 ≤ y 1 := le_of_lt hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1])
      (fun y hy => by
        have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : (y + !₂[0, -L]) 1 ≤ 4 - L / 2 := by
          have : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
          linarith [hy.2]
        change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn1 _ _ hy1)
      (fun y hy => by
        have hy1 : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn3 _ _ hy1)
      hξ₁.2.1
      (fun y hy => by
        have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        unfold glueW1Rep; rw [if_pos (le_of_lt hy), hsub])
      (fun y hy => by
        unfold glueW1Rep; rw [if_neg (by change y 1 < -L / 2 at hy; linarith), if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueW1Rep
        by_cases h1 : 1 ≤ y 1
        · rw [if_pos h1]
          have hg1 : gam1 L (y 1) = 1 := gam1_one_of_le hLpos (by linarith)
          have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
          have hlift : x₁.raw.liftMap (y + !₂[0, -L]) = x₃.raw.liftMap y := by
            change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
            rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
          have hin3 : x₃.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn3 (y 0) (y 1) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          unfold tubeTransport; dsimp only; rw [hg1, one_smul, hlift, hsub,
            mfderiv_tube_exp_log A _ hin3]
        · by_cases h2 : y 1 ≤ -L / 2
          · rw [if_neg h1, if_pos h2]
            have hg0 : gam1 L (y 1) = 0 := gam1_zero_of_le hLpos h2
            unfold tubeTransport; dsimp only; rw [hg0, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hper, hloc, fun b => ?_⟩
  cases b with
  | false =>
    exact isFloerTail_of_zero_far (x := x₃) (m := k) hk4 le_rfl d.glued.src.choice false _
      hper hloc (L / 2 + 1) fun y hy => by
        have h1 : (reflectAt false y) 1 ≤ -L / 2 := by
          have : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          linarith
        unfold glueW1Rep; rw [if_neg (by linarith), if_pos h1]
  | true =>
    have htail1 : IsFloerTail k δ P₁.choice.cut (x₁.raw.tubeExpr true (P₁.choice.tube true) ξ₁) :=
      hξ₁.2.2 true
    exact isFloerTail_of_shift_far_diffTube (x_a := x₁) (x_b := x₃) rfl rfl rfl rfl
      hk4 le_rfl true HEq.rfl P₁.choice d.glued.src.choice L htail1 hper hloc 2 fun y hy => by
        have h1 : 1 ≤ y 1 := by linarith
        have hneg : -(if true then L else -L) = -L := by simp
        have hsub : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        have hu : d.glued.stage.map.outward true y = m₁.stage.map.outward true (y + !₂[0, -L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          have h0' : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
          rw [h0', h1', hd.2.2.2.2.2.1 _ _ h1]
        refine ⟨heq_of_eq (by simpa only [hneg] using hu), heq_of_eq ?_⟩
        rw [hneg, hsub]
        change glueW1Rep d A L ξ₁ y = ξ₁ (y - !₂[0, L])
        unfold glueW1Rep; rw [if_pos h1]

private theorem glueW2Rep_mem
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂) (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L / 2 - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 → d.glued.stage.map.u (t, s) ∈ A.image t)
    {ξ₂ : FloerAlong m₂.stage.includeData.1.raw}
    (hξ₂ : ξ₂ ∈ mixedSourceCarrier P₂.choice true) :
    glueW2Rep d A L ξ₂ ∈ d.glued.src.choice.sourceCarrier := by
  let x₂ := m₂.stage.includeData.1
  let x₃ := d.glued.stage.includeData.1
  have hk4 : 4 ≤ k := four_le_order x₂
  have hLpos : 0 < L := by linarith
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)).quasiMeasurePreserving
  have hper : IsPeriodicAE (glueW2Rep d A L ξ₂) := by
    have hsh := hshift_vol.ae hξ₂.1
    have htr := tubeTransport_periodic_src A (liftMap_periodic_src x₂) (liftMap_periodic_src x₃)
      (gam2 L) L hξ₂.1
    filter_upwards [hsh, htr] with z hz1 hz2
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
    unfold glueW2Rep; rw [h1]; split_ifs
    · rw [hcomm]; exact hz1
    · rfl
    · exact hz2
  have hloc : x₃.raw.IsLocalSobolev k (glueW2Rep d A L ξ₂) := by
    refine isLocalSobolev_three_region A (x_src := x₂) (x_dst := x₃) rfl rfl rfl hk4 le_rfl
      (gam2 L) (gam2_contDiff L) L
      (Set.Iio (-1 : ℝ)) (Set.Ioi (L / 2)) (Set.Ioo (-2) (L / 2 + 1))
      isOpen_Iio isOpen_Ioi isOpen_Ioo
      (fun s => by
        by_cases h1 : s < -1; · exact Or.inl h1
        by_cases h2 : L / 2 < s; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      (fun y hy => by
        have h1 : y 1 ≤ -1 := le_of_lt hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
        have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1])
      (fun y hy => by
        have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        have hy1 : L / 2 - 4 ≤ (y + !₂[0, L]) 1 := by
          have : (y + !₂[0, L]) 1 = y 1 + L := rfl
          linarith [hy.1]
        change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
        rw [h0]; exact hIn2 _ _ hy1)
      (fun y hy => by
        have hy1 : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)
        exact hIn3 _ _ hy1)
      hξ₂.2.1
      (fun y hy => by unfold glueW2Rep; rw [if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueW2Rep; rw [if_neg (by change L / 2 < y 1 at hy; linarith), if_pos (le_of_lt hy)])
      (fun y hy => by
        unfold glueW2Rep
        by_cases h1 : y 1 ≤ -1
        · rw [if_pos h1]
          have hg1 : gam2 L (y 1) = 1 := gam2_one_of_le hLpos (by linarith)
          have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          have hlift : x₂.raw.liftMap (y + !₂[0, L]) = x₃.raw.liftMap y := by
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
            rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1]
          have hin3 : x₃.raw.liftMap y ∈ A.image (y 0 : FloerTime) :=
            hIn3 (y 0) (y 1) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          unfold tubeTransport; dsimp only; rw [hg1, one_smul, hlift,
            mfderiv_tube_exp_log A _ hin3]
        · by_cases h2 : L / 2 ≤ y 1
          · rw [if_neg h1, if_pos h2]
            have hg0 : gam2 L (y 1) = 0 := gam2_zero_of_le hLpos h2
            unfold tubeTransport; dsimp only; rw [hg0, zero_smul]
          · rw [if_neg h1, if_neg h2])
  refine ⟨hper, hloc, fun b => ?_⟩
  cases b with
  | true =>
    exact isFloerTail_of_zero_far (x := x₃) (m := k) hk4 le_rfl d.glued.src.choice true _
      hper hloc (L / 2 + 1) fun y hy => by
        have h1 : L / 2 ≤ y 1 := by linarith
        simp only [reflectAt, ↓reduceIte, glueW2Rep]
        rw [if_neg (by linarith), if_pos h1]
  | false =>
    have htail2 : IsFloerTail k δ P₂.choice.cut (x₂.raw.tubeExpr false (P₂.choice.tube false) ξ₂) :=
      hξ₂.2.2 false
    exact isFloerTail_of_shift_far_diffTube (x_a := x₂) (x_b := x₃) rfl rfl rfl rfl
      hk4 le_rfl false HEq.rfl P₂.choice d.glued.src.choice (-L) htail2 hper hloc 2 fun y hy => by
        have h1 : -(y 1) ≤ -1 := by linarith
        have hneg : -(if false then -L else -(-L)) = -L := by simp
        have href1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hcomm_ref : reflectAt false (y + !₂[0, -L]) = reflectAt false y + !₂[0, L] := by
          ext i; fin_cases i <;> simp [reflectAt, planeDir]; ring
        have hu : d.glued.stage.map.outward false y = m₂.stage.map.outward false (y + !₂[0, -L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
          have h0' : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : -((y + !₂[0, -L]) 1) = -(y 1) + L := by simp; ring
          rw [h0', h1', hd.2.2.2.2.2.2.1 _ _ h1]
        refine ⟨heq_of_eq (by simpa only [hneg] using hu), heq_of_eq ?_⟩
        rw [hneg, hcomm_ref]
        change glueW2Rep d A L ξ₂ (reflectAt false y) = ξ₂ (reflectAt false y + !₂[0, L])
        unfold glueW2Rep; rw [if_pos (by linarith)]

private lemma real_tendsto_unique_src {f : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : a = b := by
  by_contra h
  have hpos : 0 < |a - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha _ hpos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb _ hpos
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  have htri : |a - b| ≤ |f (max N₁ N₂) - a| + |f (max N₁ N₂) - b| := by
    have : a - b = -(f (max N₁ N₂) - a) + (f (max N₁ N₂) - b) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

private lemma tendsto_smul_clm_comp_src {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] F) {f : ℕ → E}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c • L₁ (L₂ (f n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => L₂ (f n)) atTop (𝓝 0) := by
    simpa only [map_zero] using (L₂.continuous.tendsto 0).comp hf
  have h2 : Tendsto (fun n => L₁ (L₂ (f n))) atTop (𝓝 0) := by
    simpa only [map_zero] using (L₁.continuous.tendsto 0).comp h1
  simpa only [smul_zero] using h2.const_smul c

private theorem tubeTransport_tendsto_zero_src {q : FloerEnd T} (A : FloerTube q)
    (u_src u_dst : PlaneCoord → T.M) (ψ : ℝ → ℝ) (c₀ : ℝ)
    {ξ : ℕ → PlaneCoord → T.E} {z : PlaneCoord}
    (hξ : Tendsto (fun n => ξ n (z + !₂[0, c₀])) atTop (𝓝 0)) :
    Tendsto (fun n => tubeTransport A u_src u_dst ψ c₀ (ξ n) z) atTop (𝓝 0) := by
  letI := T.σ.manifold
  let L₁ : (Fin A.n → ℝ) →L[ℝ] T.E :=
    mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime)) (A.log (z 0 : FloerTime) (u_dst z))
  let L₂ : T.E →L[ℝ] (Fin A.n → ℝ) :=
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (u_src (z + !₂[0, c₀]))
  exact tendsto_smul_clm_comp_src (ψ (z 1)) L₁ L₂ hξ

private theorem continuous_of_src_ae_pointwise
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {x₁ x₂ : FloerOperatorDatum}
    (L : E₁ →ₗ[ℝ] E₂)
    (rel₁ : E₁ → FloerAlong x₁.raw → Prop) (rel₂ : E₂ → FloerAlong x₂.raw → Prop)
    (hrep₁ : ∀ u, ∃ ξ, rel₁ u ξ) (hrep₂ : ∀ v, ∃ ζ, rel₂ v ζ)
    (hsub₂ : ∀ u v ξ ζ, rel₂ u ξ → rel₂ v ζ → rel₂ (u - v) (ξ - ζ))
    (hae₁ : ∀ (a : ℕ → E₁) (ξ : ℕ → FloerAlong x₁.raw),
      (∀ n, rel₁ (a n) (ξ n)) → (∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0))
    (hae₂ : ∀ (b : ℕ → E₂) (ζ : ℕ → FloerAlong x₂.raw),
      (∀ n, rel₂ (b n) (ζ n)) → (∀ n, ‖b n‖ ≤ (1 / 2 : ℝ) ^ n) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => ζ n y) atTop (𝓝 0))
    (hzero₂ : ∀ (v : E₂) (ζ : FloerAlong x₂.raw), rel₂ v ζ →
      (∀ᵐ y : PlaneCoord, ζ y = 0) → v = 0)
    (opRep : FloerAlong x₁.raw → FloerAlong x₂.raw)
    (hop : ∀ u ξ, rel₁ u ξ → rel₂ (L u) (opRep ξ))
    (hpt : ∀ (ξ : ℕ → FloerAlong x₁.raw),
      (∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0)) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => opRep (ξ n) y) atTop (𝓝 0)) :
    Continuous L := by
  refine LinearMap.continuous_of_seq_closed_graph L fun u w y hu hy => ?_
  have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub_const w
  set z : E₂ := y - L w
  have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
    have : (fun n => L (u n - w)) = fun n => (L ∘ u) n - L w := by
      funext n; exact map_sub L (u n) w
    rw [this]; exact hy.sub_const (L w)
  have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
      ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
    ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
  obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually hev
  choose ξ hξ using fun n => hrep₁ (u (φ n) - w)
  obtain ⟨ζ, hζ⟩ := hrep₂ z
  have hξ0 := hae₁ (fun n => u (φ n) - w) ξ hξ (fun n => (hφ n).1)
  have hop0 := hpt ξ hξ0
  have hdiff0 := hae₂ (fun n => L (u (φ n) - w) - z) (fun n => opRep (ξ n) - ζ)
    (fun n => hsub₂ _ _ _ _ (hop _ _ (hξ n)) hζ) (fun n => (hφ n).2)
  have hζ0 : ∀ᵐ y' : PlaneCoord, ζ y' = 0 := by
    filter_upwards [hop0, hdiff0] with y' h1 h2
    have hnorm1 : Tendsto (fun n => ‖opRep (ξ n) y' - ζ y'‖) atTop (𝓝 ‖-(ζ y')‖) := by
      have h1' := (h1.sub_const (ζ y')).norm
      simpa only [zero_sub] using h1'
    have hnorm2 : Tendsto (fun n => ‖opRep (ξ n) y' - ζ y'‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using h2.norm
    have hlim := real_tendsto_unique_src hnorm1 hnorm2
    rw [norm_neg, norm_eq_zero] at hlim
    exact hlim
  exact sub_eq_zero.mp (hzero₂ z ζ hζ hζ0)

private theorem exists_src_clm_of_rep_map
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x₁ x₂ : FloerOperatorDatum}
    (relX : X → FloerAlong x₁.raw → Prop)
    (relY : Y → FloerAlong x₂.raw → Prop)
    (hexX : ∀ x, ∃ ξ, relX x ξ)
    (hexY : ∀ y, ∃ ζ, relY y ζ)
    (haddX : ∀ x₁ x₂ ξ₁ ξ₂, relX x₁ ξ₁ → relX x₂ ξ₂ → relX (x₁ + x₂) (ξ₁ + ξ₂))
    (hsmulX : ∀ (r : ℝ) x ξ, relX x ξ → relX (r • x) (r • ξ))
    (haddY : ∀ y₁ y₂ ζ₁ ζ₂, relY y₁ ζ₁ → relY y₂ ζ₂ → relY (y₁ + y₂) (ζ₁ + ζ₂))
    (hsmulY : ∀ (r : ℝ) y ζ, relY y ζ → relY (r • y) (r • ζ))
    (hsubY : ∀ y₁ y₂ ζ₁ ζ₂, relY y₁ ζ₁ → relY y₂ ζ₂ → relY (y₁ - y₂) (ζ₁ - ζ₂))
    (huniqY : ∀ y₁ y₂ ζ, relY y₁ ζ → relY y₂ ζ → y₁ = y₂)
    (hX_lim : ∀ (a : ℕ → X) (ξ : ℕ → FloerAlong x₁.raw),
      (∀ n, relX (a n) (ξ n)) → (∀ n, ‖a n‖ ≤ (1 / 2) ^ n) →
      ∀ᵐ z : PlaneCoord, Tendsto (fun n => ξ n z) atTop (𝓝 0))
    (hY_lim : ∀ (b : ℕ → Y) (ζ : ℕ → FloerAlong x₂.raw),
      (∀ n, relY (b n) (ζ n)) → (∀ n, ‖b n‖ ≤ (1 / 2) ^ n) →
      ∀ᵐ z : PlaneCoord, Tendsto (fun n => ζ n z) atTop (𝓝 0))
    (hY_zero : ∀ y ζ, relY y ζ → (∀ᵐ z : PlaneCoord, ζ z = 0) → y = 0)
    (F : FloerAlong x₁.raw → FloerAlong x₂.raw)
    (hF_add : ∀ ξ ζ, F (ξ + ζ) = F ξ + F ζ)
    (hF_smul : ∀ (r : ℝ) ξ, F (r • ξ) = r • F ξ)
    (hex : ∀ x : X, ∃ y : Y, ∀ ξ, relX x ξ → relY y (F ξ))
    (hF_lim : ∀ (ξ : ℕ → FloerAlong x₁.raw),
      (∀ᵐ z : PlaneCoord, Tendsto (fun n => ξ n z) atTop (𝓝 0)) →
      ∀ᵐ z : PlaneCoord, Tendsto (fun n => F (ξ n) z) atTop (𝓝 0)) :
    ∃ T : X →L[ℝ] Y, ∀ x ξ, relX x ξ → relY (T x) (F ξ) := by
  choose fn hrep using hex
  let lin : X →ₗ[ℝ] Y :=
    { toFun := fn
      map_add' := fun x z => by
        obtain ⟨ξ, hξ⟩ := hexX x
        obtain ⟨ζ, hζ⟩ := hexX z
        have h1 := hrep (x + z) (ξ + ζ) (haddX x z ξ ζ hξ hζ)
        rw [hF_add] at h1
        exact huniqY _ _ _ h1 (haddY _ _ _ _ (hrep x ξ hξ) (hrep z ζ hζ))
      map_smul' := fun r x => by
        obtain ⟨ξ, hξ⟩ := hexX x
        have h1 := hrep (r • x) (r • ξ) (hsmulX r x ξ hξ)
        rw [hF_smul] at h1
        exact huniqY _ _ _ h1 (hsmulY r _ _ (hrep x ξ hξ)) }
  have hcont : Continuous lin :=
    continuous_of_src_ae_pointwise lin relX relY hexX hexY hsubY hX_lim hY_lim hY_zero F hrep hF_lim
  exact ⟨⟨lin, hcont⟩, hrep⟩

private theorem mixed_src_ae_eq
    {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ}
    {b₀ : Bool} {A' : FloerTube (floerOrbitAt p' q' b₀)} {C : FloerCompactStabilization m}
    (P : MixedWeightPiece m b₀ A' C) {v : P.W₀} {f g : FloerAlong m.stage.includeData.1.raw}
    (hf : P.srcRel v f) (hg : P.srcRel v g) : AEEqOnPlane f g := by
  have hsub := P.srcReal.rel_add v (-v) f (-g) hf (by
    simpa only [neg_one_smul] using P.srcReal.rel_smul (-1 : ℝ) v g hg)
  have h0 : mixedSourceNorm P.choice b₀ (f + -g) = 0 := by
    rw [← P.srcReal.norm_rep _ _ hsub, add_neg_cancel, norm_zero]
  have hm := P.srcReal.rep_mem _ _ hsub
  have hseq := mixedAlong_ae_tendsto_zero m.stage.includeData.1 P.choice k b₀
    (fun _ => f + -g) (fun _ => hm) (fun _ => by
      change mixedSourceNorm P.choice b₀ (f + -g) ≤ _; rw [h0]; positivity)
  filter_upwards [hseq] with z hz
  have hnorm : ‖(f + -g) z‖ = 0 :=
    real_tendsto_unique_src tendsto_const_nhds (by simpa only [norm_zero] using hz.norm)
  exact sub_eq_zero.mp (by simpa only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg] using norm_eq_zero.mp hnorm)

private theorem source_ae_tendsto_zero {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    (a : ℕ → W) (ξ : ℕ → FloerAlong x.raw)
    (hrel : ∀ n, ms.rel (a n) (ξ n)) (hbd : ∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0) :=
  (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2 ξ
    (fun n => ms.isRealization.rep_mem _ _ (hrel n))
    (fun n => by change ms.choice.sourceNorm (ξ n) ≤ _; rw [← ms.isRealization.norm_rep _ _ (hrel n)]; exact hbd n)

private theorem mixedSource_ae_tendsto_zero {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (b₀ : Bool) {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    {srcRel : W₀ → FloerAlong x.raw → Prop}
    (r₀ : IsClassRealization W₀ srcRel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀))
    (a : ℕ → W₀) (ξ : ℕ → FloerAlong x.raw)
    (hrel : ∀ n, srcRel (a n) (ξ n)) (hbd : ∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0) :=
  mixedAlong_ae_tendsto_zero x c x.raw.k b₀ ξ
    (fun n => r₀.rep_mem _ _ (hrel n))
    (fun n => by change mixedSourceNorm c b₀ (ξ n) ≤ _; rw [← r₀.norm_rep _ _ (hrel n)]; exact hbd n)

private theorem source_zero_of_ae_zero {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    (v : W) (ζ : FloerAlong x.raw) (hζ : ms.rel v ζ)
    (h0 : ∀ᵐ y : PlaneCoord, ζ y = 0) : v = 0 := by
  rw [← norm_eq_zero, ms.isRealization.norm_rep _ _ hζ]
  exact ((ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.alongSeminorm x ms.choice x.raw.k).1 ζ h0).2

set_option maxHeartbeats 800000 in
private theorem exists_glueW1_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (P₁ : MixedWeightPiece m₁ false A C₁)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    (hIn1 : ∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L / 2 → m₁.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ GlueW₁ : P₁.W₀ →L[ℝ] d.glued.W,
      ∀ w ξ, P₁.srcRel w ξ → d.glued.src.rel (GlueW₁ w) (glueW1Rep d A L ξ) := by
  let x₁ := m₁.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, -L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord)).quasiMeasurePreserving
  have hglue1_ae : ∀ {ξ ζ : FloerAlong x₁.raw}, AEEqOnPlane ξ ζ →
      AEEqOnPlane (glueW1Rep d A L ξ) (glueW1Rep d A L ζ) := by
    intro ξ ζ h
    filter_upwards [hshift_vol.ae h] with z hz
    have hz' : ξ (z - !₂[0, L]) = ζ (z - !₂[0, L]) := by
      have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rwa [this]
    unfold glueW1Rep tubeTransport; split_ifs
    · exact hz'
    · rfl
    · rw [hz]
  have hglue1_mem : ∀ ξ₁ ∈ mixedSourceCarrier P₁.choice false,
      glueW1Rep d A L ξ₁ ∈ d.glued.src.choice.sourceCarrier :=
    fun _ hξ₁ => glueW1Rep_mem m₁ m₂ A C₁ P₁ L d hd hL8 hIn1 hIn3 hξ₁
  have hex : ∀ w : P₁.W₀, ∃ u : d.glued.W, ∀ ξ, P₁.srcRel w ξ →
      d.glued.src.rel u (glueW1Rep d A L ξ) := fun w => by
    obtain ⟨ξ₀, hξ₀⟩ := P₁.srcReal.exists_rep w
    obtain ⟨u, hu⟩ := d.glued.src.isRealization.surj (glueW1Rep d A L ξ₀)
      (hglue1_mem ξ₀ (P₁.srcReal.rep_mem w ξ₀ hξ₀))
    exact ⟨u, fun ξ hξ => d.glued.src.ae_rep u _ _ hu (hglue1_ae (mixed_src_ae_eq P₁ hξ₀ hξ))
      (hglue1_mem ξ (P₁.srcReal.rep_mem w ξ hξ))⟩
  exact exists_src_clm_of_rep_map (x₁ := x₁) (x₂ := d.glued.stage.includeData.1) P₁.srcRel d.glued.src.rel
    P₁.srcReal.exists_rep d.glued.src.isRealization.exists_rep
    P₁.srcReal.rel_add P₁.srcReal.rel_smul
    d.glued.src.isRealization.rel_add d.glued.src.isRealization.rel_smul
    (fun _ _ _ _ hu hv => FloerOperatorBound.source_sub d.glued.src hu hv)
    d.glued.src.isRealization.unique
    (mixedSource_ae_tendsto_zero false P₁.srcReal) (source_ae_tendsto_zero d.glued.src)
    (source_zero_of_ae_zero d.glued.src) (glueW1Rep d A L)
    (glueW1Rep_add d A L) (glueW1Rep_smul d A L) hex
    (fun ξ hξ => by
      filter_upwards [hshift_vol.ae hξ] with z hz
      have hz' : Tendsto (fun n => ξ n (z - !₂[0, L])) atTop (𝓝 0) := by
        have : z - !₂[0, L] = z + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
        rwa [this]
      by_cases h1 : 1 ≤ z 1
      · simpa only [glueW1Rep, if_pos h1] using hz'
      · by_cases h2 : z 1 ≤ -L / 2
        · simpa only [glueW1Rep, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => glueW1Rep d A L (ξ n) z) =
              fun n => tubeTransport A (floerPoint m₁.stage.map) (floerPoint d.glued.stage.map)
                (gam1 L) (-L) (ξ n) z := by
            funext n; simp only [glueW1Rep, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero_src A (floerPoint m₁.stage.map) (floerPoint d.glued.stage.map)
            (gam1 L) (-L) hz)

set_option maxHeartbeats 800000 in
private theorem exists_glueW2_clm
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂) (P₂ : MixedWeightPiece m₂ true A C₂)
    (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    (hIn2 : ∀ (t : FloerTime) (s : ℝ), L / 2 - 4 ≤ s → m₂.stage.map.u (t, s) ∈ A.image t)
    (hIn3 : ∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 → d.glued.stage.map.u (t, s) ∈ A.image t) :
    ∃ GlueW₂ : P₂.W₀ →L[ℝ] d.glued.W,
      ∀ w ξ, P₂.srcRel w ξ → d.glued.src.rel (GlueW₂ w) (glueW2Rep d A L ξ) := by
  let x₂ := m₂.stage.includeData.1
  have hshift_vol : Measure.QuasiMeasurePreserving (fun y : PlaneCoord => y + !₂[0, L]) volume volume :=
    (measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)).quasiMeasurePreserving
  have hglue2_ae : ∀ {ξ ζ : FloerAlong x₂.raw}, AEEqOnPlane ξ ζ →
      AEEqOnPlane (glueW2Rep d A L ξ) (glueW2Rep d A L ζ) := by
    intro ξ ζ h
    filter_upwards [hshift_vol.ae h] with z hz
    unfold glueW2Rep tubeTransport; split_ifs
    · exact hz
    · rfl
    · rw [hz]
  have hglue2_mem : ∀ ξ₂ ∈ mixedSourceCarrier P₂.choice true,
      glueW2Rep d A L ξ₂ ∈ d.glued.src.choice.sourceCarrier :=
    fun _ hξ₂ => glueW2Rep_mem m₁ m₂ A C₂ P₂ L d hd hL8 hIn2 hIn3 hξ₂
  have hex : ∀ w : P₂.W₀, ∃ u : d.glued.W, ∀ ξ, P₂.srcRel w ξ →
      d.glued.src.rel u (glueW2Rep d A L ξ) := fun w => by
    obtain ⟨ξ₀, hξ₀⟩ := P₂.srcReal.exists_rep w
    obtain ⟨u, hu⟩ := d.glued.src.isRealization.surj (glueW2Rep d A L ξ₀)
      (hglue2_mem ξ₀ (P₂.srcReal.rep_mem w ξ₀ hξ₀))
    exact ⟨u, fun ξ hξ => d.glued.src.ae_rep u _ _ hu (hglue2_ae (mixed_src_ae_eq P₂ hξ₀ hξ))
      (hglue2_mem ξ (P₂.srcReal.rep_mem w ξ hξ))⟩
  exact exists_src_clm_of_rep_map (x₁ := x₂) (x₂ := d.glued.stage.includeData.1) P₂.srcRel d.glued.src.rel
    P₂.srcReal.exists_rep d.glued.src.isRealization.exists_rep
    P₂.srcReal.rel_add P₂.srcReal.rel_smul
    d.glued.src.isRealization.rel_add d.glued.src.isRealization.rel_smul
    (fun _ _ _ _ hu hv => FloerOperatorBound.source_sub d.glued.src hu hv)
    d.glued.src.isRealization.unique
    (mixedSource_ae_tendsto_zero true P₂.srcReal) (source_ae_tendsto_zero d.glued.src)
    (source_zero_of_ae_zero d.glued.src) (glueW2Rep d A L)
    (glueW2Rep_add d A L) (glueW2Rep_smul d A L) hex
    (fun ξ hξ => by
      filter_upwards [hshift_vol.ae hξ] with z hz
      by_cases h1 : z 1 ≤ -1
      · simpa only [glueW2Rep, if_pos h1] using hz
      · by_cases h2 : L / 2 ≤ z 1
        · simpa only [glueW2Rep, if_neg h1, if_pos h2] using (tendsto_const_nhds (x := (0 : T.E)))
        · have heq : (fun n => glueW2Rep d A L (ξ n) z) =
              fun n => tubeTransport A (floerPoint m₂.stage.map) (floerPoint d.glued.stage.map)
                (gam2 L) L (ξ n) z := by
            funext n; simp only [glueW2Rep, if_neg h1, if_neg h2]; rfl
          rw [heq]
          exact tubeTransport_tendsto_zero_src A (floerPoint m₂.stage.map) (floerPoint d.glued.stage.map)
            (gam2 L) L hz)

end SourceGlueReps

/-! ### 4. Joint continuity of `tubeMetricEntry` and `L`-uniform `L²` bounds -/

section UniformL2Bound

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem measurableSet_fundStrip : MeasurableSet fundStrip :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet

private theorem measurableSet_endPeriod_src (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)

private theorem restrict_endPeriod_le_endStrip_src (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.restrict_apply', Measure.restrict_apply']
  · have hmeas0 : volume (s ∩ (endPeriod N \ endStrip N)) = 0 := by
      refine measure_mono_null (fun y hy => ?_)
        (show volume {y : PlaneCoord | y 1 = N} = 0 from by
          let L : PlaneCoord →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
          have hker : LinearMap.ker L ≠ ⊤ := fun h => by
            have h1 : planeDir 1 ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
            have h2 : L (planeDir 1) = 1 := by simp [L, planeDir]
            rw [LinearMap.mem_ker] at h1; linarith
          have hsub : {y : PlaneCoord | y 1 = N} = (fun y => y + !₂[0, N]) '' (LinearMap.ker L : Set PlaneCoord) := by
            ext y; constructor
            · intro hy; refine ⟨y - !₂[0, N], ?_, sub_add_cancel _ _⟩
              show (y - !₂[0, N]) 1 = 0
              have hy1 : y 1 = N := hy
              simp [hy1]
            · rintro ⟨z, hz, rfl⟩; show (z + !₂[0, N]) 1 = N
              have hz1 : z 1 = 0 := hz; simp [hz1]
          rw [hsub]
          have hmp := measurePreserving_add_right volume (!₂[0, N] : PlaneCoord)
          rw [← hmp.measure_preimage_emb (measurableEmbedding_addRight _)]
          have hpre : (fun y : PlaneCoord => y + !₂[0, N]) ⁻¹'
              ((fun y : PlaneCoord => y + !₂[0, N]) '' (LinearMap.ker L : Set PlaneCoord)) =
              (LinearMap.ker L : Set PlaneCoord) :=
            Set.preimage_image_eq _ (add_left_injective _)
          rw [hpre]
          exact Measure.addHaar_submodule volume (LinearMap.ker L) hker)
      exact le_antisymm (not_lt.1 fun hlt => hy.2.2 hlt) hy.2.1.2.2
    calc volume (s ∩ endPeriod N)
        ≤ volume ((s ∩ endStrip N) ∪ (s ∩ (endPeriod N \ endStrip N))) :=
          measure_mono fun y ⟨hys, hyp⟩ => by
            by_cases hst : y ∈ endStrip N
            · exact Or.inl ⟨hys, hst⟩
            · exact Or.inr ⟨hys, hyp, hst⟩
      _ ≤ volume (s ∩ endStrip N) + volume (s ∩ (endPeriod N \ endStrip N)) := measure_union_le _ _
      _ = volume (s ∩ endStrip N) := by rw [hmeas0, add_zero]
  · exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.isOpen_endStrip' N).measurableSet
  · exact measurableSet_endPeriod_src N

private theorem setIntegral_union_le_of_nonneg {f : PlaneCoord → ℝ} {s t : Set PlaneCoord}
    (hf : ∀ y, 0 ≤ f y) (hs : IntegrableOn f s volume) (ht : IntegrableOn f t volume) :
    (∫ y in s ∪ t, f y) ≤ (∫ y in s, f y) + (∫ y in t, f y) := by
  have hst : IntegrableOn f (s ∪ t) volume := hs.union ht
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hst.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) hs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) ht.aestronglyMeasurable]
  have hle : (∫⁻ y in s ∪ t, ENNReal.ofReal (f y)) ≤
      (∫⁻ y in s, ENNReal.ofReal (f y)) + (∫⁻ y in t, ENNReal.ofReal (f y)) :=
    lintegral_union_le (fun y => ENNReal.ofReal (f y)) s t
  have hfin_s : (∫⁻ y in s, ENNReal.ofReal (f y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).mp hs.hasFiniteIntegral).ne
  have hfin_t : (∫⁻ y in t, ENNReal.ofReal (f y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).mp ht.hasFiniteIntegral).ne
  calc (∫⁻ y in s ∪ t, ENNReal.ofReal (f y)).toReal
      ≤ ((∫⁻ y in s, ENNReal.ofReal (f y)) + (∫⁻ y in t, ENNReal.ofReal (f y))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_s, hfin_t⟩) hle
    _ = (∫⁻ y in s, ENNReal.ofReal (f y)).toReal + (∫⁻ y in t, ENNReal.ofReal (f y)).toReal :=
        ENNReal.toReal_add hfin_s hfin_t

private theorem setIntegral_finset_biUnion_le_of_nonneg {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {S : ι → Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hI : ∀ i ∈ I, IntegrableOn f (S i) volume) :
    (∫ y in ⋃ i ∈ I, S i, f y) ≤ ∑ i ∈ I, ∫ y in S i, f y := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_int : IntegrableOn f (S a) volume := hI a (Finset.mem_insert_self a s)
    have hs_int : IntegrableOn f (⋃ i ∈ s, S i) volume :=
      integrableOn_finset_iUnion.mpr fun i hi => hI i (Finset.mem_insert_of_mem hi)
    exact (setIntegral_union_le_of_nonneg hf ha_int hs_int).trans
      (add_le_add_left (ih fun i hi => hI i (Finset.mem_insert_of_mem hi)) _)

private theorem l2_patch_coord_le_src {F : FloerCylinderInput} (P : FloerPatch F)
    {ξ : FloerAlong F} (hξ : IsChartSobolevVec P.region F.k 2 (P.expr ξ)) (i : Fin P.dim) :
    (∫ y in P.region, (P.expr ξ y i) ^ 2) ≤
      (chartSobolevNormVec P.region F.k 2 (P.expr ξ)) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices F.k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  obtain ⟨G0, hG0⟩ := hξ i
  have hle_G : ∀ G, HasChartWeakJet P.region F.k 2 (fun y => P.expr ξ y i) G →
      (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) ≤
        chartJetNormPow P.region F.k 2 G := by
    intro G hG
    have hweak : (fun y => P.expr ξ y i) =ᵐ[volume.restrict P.region] G (0, 0) := (hG (0, 0) h00).1
    have hle_pt : (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) =
        ∫⁻ x in P.region, (‖G (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
      refine lintegral_congr_ae ?_
      filter_upwards [hweak] with y hy
      rw [hy, ENNReal.toReal_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      congr 1; simp [NNReal.coe_pow, Real.norm_eq_abs, sq_abs]
    rw [hle_pt]
    exact Finset.single_le_sum (f := fun ab => ∫⁻ x in P.region, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
      (fun _ _ => zero_le _) h00
  have hinf : (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)) ≤
      chartSobolevNormPow P.region F.k 2 (fun y => P.expr ξ y i) :=
    le_iInf₂ hle_G
  have hfin0 : chartJetNormPow P.region F.k 2 G0 < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun ab hab => ?_
    have heq : (∫⁻ x in P.region, (‖G0 ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) =
        eLpNorm (G0 ab) 2 (volume.restrict P.region) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      rfl
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hG0 ab hab).2.eLpNorm_lt_top.ne
  have hfin_inf : chartSobolevNormPow P.region F.k 2 (fun y => P.expr ξ y i) < ⊤ :=
    lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0
  have hmeas : AEStronglyMeasurable (fun y => (P.expr ξ y i) ^ 2) (volume.restrict P.region) :=
    ((hG0 (0, 0) h00).2.aestronglyMeasurable.congr (hG0 (0, 0) h00).1.symm).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hmeas]
  have hto := ENNReal.toReal_mono hfin_inf.ne hinf
  have hrpow : (chartSobolevNormPow P.region F.k 2 (fun y => P.expr ξ y i)).toReal =
      (chartSobolevNorm P.region F.k 2 (fun y => P.expr ξ y i)) ^ 2 := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [ENNReal.toReal_ofNat, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsingle : chartSobolevNorm P.region F.k 2 (fun y => P.expr ξ y i) ≤
      chartSobolevNormVec P.region F.k 2 (P.expr ξ) :=
    Finset.single_le_sum (f := fun j => chartSobolevNorm P.region F.k 2 (fun y => P.expr ξ y j))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have hnn : 0 ≤ chartSobolevNorm P.region F.k 2 (fun y => P.expr ξ y i) := ENNReal.toReal_nonneg
  calc (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)).toReal
      ≤ (chartSobolevNorm P.region F.k 2 (fun y => P.expr ξ y i)) ^ 2 := hrpow ▸ hto
    _ ≤ (chartSobolevNormVec P.region F.k 2 (P.expr ξ)) ^ 2 := by nlinarith

private theorem l2_tail_coord_le_src {n m : ℕ} {w_b N : ℝ} (hw : 0 ≤ w_b) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m w_b N f) (i : Fin n) :
    IntegrableOn (fun y => (f y i) ^ 2) (endPeriod N) volume ∧
    (∫ y in endPeriod N, (f y i) ^ 2) ≤ (floerTailNorm m w_b N f) ^ 2 := by
  have h00 : (0, 0) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  obtain ⟨G0, hG0, hfin0⟩ := hf
  have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
    restrict_endPeriod_le_endStrip_src N
  have hle_G : ∀ G, FloerTailJet m N f G →
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤ floerTailJetPow m w_b N G := by
    intro G hG
    have hweak : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G i (0, 0) :=
      ae_mono hsub_meas (hG i (0, 0) h00).1
    have hle_pt : (fun y => ENNReal.ofReal ((f y i) ^ 2)) ≤ᵐ[volume.restrict (endPeriod N)]
        fun y => ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * w_b * y 1)) := by
      filter_upwards [hweak, ae_restrict_mem (measurableSet_endPeriod_src N)] with y hy hyP
      rw [hy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (2 * w_b * y 1) := Real.one_le_exp (by nlinarith [hyP.2.2])
      nlinarith [sq_nonneg (G i (0, 0) y)]
    refine (lintegral_mono_ae hle_pt).trans ?_
    unfold floerTailJetPow
    refine le_trans (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * w_b * y 1)))
      (fun _ _ => zero_le _) h00) ?_
    exact Finset.single_le_sum
      (f := fun i' => ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * w_b * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)
  set I : ℝ≥0∞ := ⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
    floerTailJetPow m w_b N G
  have hinf : (∫⁻ y in endPeriod N, ENNReal.ofReal ((f y i) ^ 2)) ≤ I := le_iInf₂ hle_G
  have hfin_inf : I < ⊤ := lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0
  have hmeas_f : AEStronglyMeasurable (fun y => (f y i) ^ 2) (volume.restrict (endPeriod N)) := by
    have hweak : (fun y => f y i) =ᵐ[volume.restrict (endPeriod N)] G0 i (0, 0) :=
      ae_mono hsub_meas (hG0 i (0, 0) h00).1
    exact (((hG0 i (0, 0) h00).2.2.mono_measure hsub_meas).congr hweak.symm).pow 2
  have hint : IntegrableOn (fun y => (f y i) ^ 2) (endPeriod N) volume := by
    refine ⟨hmeas_f, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hinf hfin_inf
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hmeas_f]
  have hto := ENNReal.toReal_mono hfin_inf.ne hinf
  have hrpow : I.toReal = (floerTailNorm m w_b N f) ^ 2 := by
    have hfl : floerTailNorm m w_b N f = (I ^ ((1 : ℝ) / 2)).toReal := rfl
    rw [hfl, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rwa [hrpow] at hto

/-- Joint continuity of `(s, t, v) ↦ tubeMetricEntry F A s i j (t, v)` on `ℝ × dom(A)`. -/
private theorem continuousOn_tubeMetricEntry_joint (F : FloerCylinderInput)
    {o : FloerEnd F.target} (A : FloerTube o) (i j : Fin A.n) :
    ContinuousOn (fun p : ℝ × (ℝ × (Fin A.n → ℝ)) => tubeMetricEntry F A p.1 i j p.2)
      (Set.univ ×ˢ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)}) := by
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  letI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  rintro ⟨s₀, z₀⟩ ⟨_, hz₀⟩
  let x₀ : F.target.M := A.exp (z₀.1 : FloerTime) z₀.2
  let U : Set (ℝ × (Fin A.n → ℝ)) :=
    {z | z.2 ∈ A.dom (z.1 : FloerTime) ∧ A.exp (z.1 : FloerTime) z.2 ∈ (extChartAt F.target.I x₀).source}
  have hU_open : IsOpen U :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source x₀)
  have hz₀U : z₀ ∈ U := ⟨hz₀, mem_extChartAt_source x₀⟩
  let φ : ℝ × (Fin A.n → ℝ) → F.target.E :=
    fun z => extChartAt F.target.I x₀ (A.exp (z.1 : FloerTime) z.2)
  have hφ_cd : ContDiffOn ℝ ∞ φ U := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) F.target.I ∞
        (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) U :=
      A.smoothExp.mono fun _ hz => hz.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, F.target.E) ∞ φ U :=
      (contMDiffOn_extChartAt (I := F.target.I) (x := x₀)).comp h1
        (fun _ hz => by simpa [extChartAt_source] using hz.2)
    have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3
  let dφv : (Fin A.n → ℝ) → ℝ × (Fin A.n → ℝ) → F.target.E :=
    fun v z => fderiv ℝ φ z (0, v)
  have hdφv_cd : ∀ v : Fin A.n → ℝ, ContDiffOn ℝ ∞ (dφv v) U := fun v =>
    (hφ_cd.fderiv_of_isOpen (m := ∞) hU_open
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiffOn_const
  let W : Set (ℝ × (ℝ × (Fin A.n → ℝ))) := Set.univ ×ˢ U
  have hW_open : IsOpen W := isOpen_univ.prod hU_open
  let g_loc : ℝ × (ℝ × (Fin A.n → ℝ)) → ℝ := fun p =>
    gAt F p.1 x₀ (φ p.2) (dφv (Pi.single i 1) p.2) (dφv (Pi.single j 1) p.2)
  have hg_cont : ContinuousOn g_loc W :=
    continuousOn_gAt_scalar F x₀ continuousOn_fst
      (hφ_cd.continuousOn.comp continuousOn_snd fun _ hp => hp.2)
      ((hdφv_cd (Pi.single i 1)).continuousOn.comp continuousOn_snd fun _ hp => hp.2)
      ((hdφv_cd (Pi.single j 1)).continuousOn.comp continuousOn_snd fun _ hp => hp.2)
      fun p hp => (extChartAt F.target.I x₀).map_source hp.2.2
  have heq : ∀ p ∈ W, tubeMetricEntry F A p.1 i j p.2 = g_loc p := by
    rintro ⟨s, z⟩ ⟨_, hz⟩
    have htar : φ z ∈ (F.localChart x₀).target := (extChartAt F.target.I x₀).map_source hz.2
    have hleft : (F.localChart x₀).symm (φ z) = A.exp (z.1 : FloerTime) z.2 :=
      (extChartAt F.target.I x₀).left_inv hz.2
    have hdφ_eq : ∀ v : Fin A.n → ℝ,
        dφv v z = mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart x₀) (A.exp (z.1 : FloerTime) z.2)
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 v) := by
      intro v
      have hdiff_φ : DifferentiableAt ℝ φ z :=
        (hφ_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)
      have hcomp_v : HasFDerivAt (fun w : Fin A.n → ℝ => φ (z.1, w))
          ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) z.2 :=
        HasFDerivAt.comp (g := φ) (f := fun w : Fin A.n → ℝ => (z.1, w)) z.2
          hdiff_φ.hasFDerivAt (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
      have hfd : fderiv ℝ (fun w : Fin A.n → ℝ => φ (z.1, w)) z.2 v = dφv v z := by
        rw [hcomp_v.fderiv]; rfl
      have hopenDom : IsOpen (A.dom (z.1 : FloerTime)) :=
        A.openDom.preimage (continuous_const.prod_mk continuous_id)
      have hexp_md : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 := by
        have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) F.target.I ∞ (A.exp (z.1 : FloerTime))
            (A.dom (z.1 : FloerTime)) :=
          A.smoothExp.comp (contMDiffOn_const.prod_mk contMDiffOn_id) (fun _ h => h)
        exact (h1.contMDiffAt (hopenDom.mem_nhds hz.1)).mdifferentiableAt (by exact_mod_cast le_top)
      have hch_md : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart x₀)
          (A.exp (z.1 : FloerTime) z.2) :=
        (contMDiffAt_extChartAt' (I := F.target.I) (n := ∞)
          (by simpa [extChartAt_source] using hz.2)).mdifferentiableAt (by exact_mod_cast le_top)
      have hmc := mfderiv_comp z.2 hch_md hexp_md
      rw [mfderiv_eq_fderiv] at hmc
      exact hfd.symm.trans (DFunLike.congr_fun hmc v)
    have hfrom : ∀ v : Fin A.n → ℝ,
        F.fromCoords x₀ (φ z) (dφv v z) =
          mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 v := by
      intro v; rw [hdφ_eq v]
      exact fromCoords_toCoords F x₀ (by simpa [extChartAt_source] using hz.2) _
    unfold tubeMetricEntry; dsimp only [g_loc]
    rw [← metricAt_eq F s x₀ htar, FloerCylinderInput.metricAt, hfrom, hfrom, hleft]
  refine ((hg_cont.continuousAt (hW_open.mem_nhds ⟨trivial, hz₀U⟩)).congr ?_).continuousWithinAt
  filter_upwards [hW_open.mem_nhds ⟨trivial, hz₀U⟩] with p hp
  exact (heq p hp).symm

/-- For any fixed `MixedWeightPiece m b₀ A C`, the `L²` metric integral on `fundStrip` is
uniformly dominated by `C_m * ‖w‖ ^ 2`. -/
theorem mixedSource_l2_bound
    {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p' q' b₀)) (C : FloerCompactStabilization m)
    (P : MixedWeightPiece m b₀ A C) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ (w : P.W₀) (ξ : FloerAlong m.stage.includeData.1.raw),
      P.srcRel w ξ →
      IntegrableOn (fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
        fundStrip volume ∧
      (∫ y in fundStrip,
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        C_m * ‖w‖ ^ 2 := by
  let x := m.stage.includeData.1
  let c := P.choice
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : T.I.Boundaryless := ⟨T.boundaryless⟩
  -- 1. Patch bounds
  have hpatch_bd : ∀ j : Fin c.m, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ (ξ : FloerAlong x.raw), IsChartSobolevVec (c.patch j).region k 2 ((c.patch j).expr ξ) →
        IntegrableOn (fun y => x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y))
          (c.patch j).region volume ∧
        (∫ y in (c.patch j).region, x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y)) ≤
          Cj * (chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ξ)) ^ 2 := by
    intro j
    let Q := c.patch j
    let u_coord : PlaneCoord → T.E := fun y => x.raw.localChart Q.base (x.raw.liftMap y)
    have hu_cont : ContinuousOn u_coord (closure Q.region) :=
      (continuousOn_extChartAt Q.base).comp (Tube.outward_cont x.raw.map true).continuousOn
        (fun y hy => by simpa only [extChartAt_source] using Q.inPatch hy)
    let M : Fin Q.dim → Fin Q.dim → PlaneCoord → ℝ := fun a b y =>
      gAt x.raw (y 1) Q.base (u_coord y) (Q.frame.symm (Pi.single a 1)) (Q.frame.symm (Pi.single b 1))
    have hM_cont : ∀ a b, ContinuousOn (M a b) (closure Q.region) := fun a b =>
      continuousOn_gAt_scalar x.raw Q.base
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
        hu_cont continuousOn_const continuousOn_const
        fun y hy => (x.raw.localChart Q.base).map_source (Q.inPatch hy)
    choose B hB using fun a b => Q.isCompact_closure.exists_bound_of_continuousOn (hM_cont a b)
    let Bmax : ℝ := ∑ a : Fin Q.dim, ∑ b : Fin Q.dim, max (B a b) 0
    refine ⟨2 * Bmax, by positivity, fun ξ hξ => ?_⟩
    have hexp_all : ∀ y ∈ Q.region,
        x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y) =
          ∑ a : Fin Q.dim, ∑ b : Fin Q.dim, M a b y * Q.expr ξ y a * Q.expr ξ y b := by
      intro y hy
      have hsrc : x.raw.liftMap y ∈ (x.raw.localChart Q.base).source := Q.inPatch (subset_closure hy)
      have htar : u_coord y ∈ (x.raw.localChart Q.base).target := (x.raw.localChart Q.base).map_source hsrc
      have hleft : (x.raw.localChart Q.base).symm (u_coord y) = x.raw.liftMap y :=
        (x.raw.localChart Q.base).left_inv hsrc
      have hfc : x.raw.fromCoords Q.base (u_coord y) (Q.frame.symm (Q.expr ξ y)) = ξ y := by
        show x.raw.fromCoords Q.base (u_coord y)
          (Q.frame.symm (Q.frame (x.raw.toCoords Q.base (x.raw.liftMap y) (ξ y)))) = ξ y
        rw [Q.frame.symm_apply_apply]
        exact fromCoords_toCoords x.raw Q.base
          (by simpa only [FloerCylinderInput.localChart, extChartAt_source] using hsrc) (ξ y)
      rw [← hfc, ← hleft]
      change x.raw.metricAt (y 1) Q.base (u_coord y) (Q.frame.symm (Q.expr ξ y))
          (Q.frame.symm (Q.expr ξ y)) = _
      rw [metricAt_eq x.raw (y 1) Q.base htar]
      have hdecomp : Q.frame.symm (Q.expr ξ y) =
          ∑ a : Fin Q.dim, Q.expr ξ y a • Q.frame.symm (Pi.single a 1) := by
        conv_lhs => rw [← Finset.univ_sum_single (Q.expr ξ y)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs : Pi.single a (Q.expr ξ y a) = Q.expr ξ y a • (Pi.single a 1 : Fin Q.dim → ℝ) := by
          ext b; by_cases hba : b = a
          · subst hba; simp
          · simp [hba]
        rw [hs, _root_.map_smul]
      rw [hdecomp]
      simp only [gAt, map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [M, gAt]; ring
    have hpt : ∀ y ∈ Q.region,
        x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y) ≤
          ∑ a : Fin Q.dim, ∑ b : Fin Q.dim,
            max (B a b) 0 * ((Q.expr ξ y a) ^ 2 + (Q.expr ξ y b) ^ 2) := by
      intro y hy; rw [hexp_all y hy]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hBa : |M a b y| ≤ max (B a b) 0 := (hB a b y (subset_closure hy)).trans (le_max_left _ _)
      have h1 : M a b y * Q.expr ξ y a * Q.expr ξ y b ≤
          |M a b y| * (|Q.expr ξ y a| * |Q.expr ξ y b|) := by
        have hle := le_abs_self (M a b y * Q.expr ξ y a * Q.expr ξ y b)
        rw [abs_mul, abs_mul] at hle; linarith [mul_assoc |M a b y| |Q.expr ξ y a| |Q.expr ξ y b|]
      have h2 : |Q.expr ξ y a| * |Q.expr ξ y b| ≤ (Q.expr ξ y a) ^ 2 + (Q.expr ξ y b) ^ 2 := by
        nlinarith [sq_abs (Q.expr ξ y a), sq_abs (Q.expr ξ y b), sq_nonneg (|Q.expr ξ y a| - |Q.expr ξ y b|)]
      nlinarith [le_max_right (B a b) 0, abs_nonneg (M a b y), mul_nonneg (abs_nonneg (Q.expr ξ y a)) (abs_nonneg (Q.expr ξ y b))]
    have hL2 : ∀ i : Fin Q.dim, IntegrableOn (fun y => (Q.expr ξ y i) ^ 2) Q.region volume := fun i => by
      obtain ⟨G, hG⟩ := hξ i
      have h00 : (0, 0) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      exact ((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).integrable_sq
    have hmeas_expr : ∀ i : Fin Q.dim, AEStronglyMeasurable (fun y => Q.expr ξ y i) (volume.restrict Q.region) := fun i => by
      obtain ⟨G, hG⟩ := hξ i
      have h00 : (0, 0) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      exact (hG (0, 0) h00).2.aestronglyMeasurable.congr (hG (0, 0) h00).1.symm
    have hint_rhs : ∀ a b : Fin Q.dim,
        IntegrableOn (fun y => max (B a b) 0 * ((Q.expr ξ y a) ^ 2 + (Q.expr ξ y b) ^ 2)) Q.region volume :=
      fun a b => ((hL2 a).add (hL2 b)).const_mul _
    have hint_lhs : IntegrableOn (fun y => x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y)) Q.region volume := by
      refine Integrable.mono' (integrable_finset_sum Finset.univ fun a _ => integrable_finset_sum Finset.univ fun b _ => hint_rhs a b) ?_ ?_
      · have hm_sum : AEStronglyMeasurable (fun y => ∑ a : Fin Q.dim, ∑ b : Fin Q.dim,
            M a b y * Q.expr ξ y a * Q.expr ξ y b) (volume.restrict Q.region) :=
          Finset.aestronglyMeasurable_sum _ fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ =>
            ((((hM_cont a b).mono subset_closure).aestronglyMeasurable Q.isOpen_region.measurableSet).mul
              (hmeas_expr a)).mul (hmeas_expr b)
        refine hm_sum.congr ?_
        filter_upwards [ae_restrict_mem Q.isOpen_region.measurableSet] with y hy
        exact (hexp_all y hy).symm
      · filter_upwards [ae_restrict_mem Q.isOpen_region.measurableSet] with y hy
        rw [Real.norm_of_nonneg (floerMetric_nonneg' x.raw _ _ _)]
        exact hpt y hy
    refine ⟨hint_lhs, ?_⟩
    calc (∫ y in Q.region, x.raw.floerMetric (y 1) (x.raw.liftMap y) (ξ y) (ξ y))
        ≤ ∫ y in Q.region, ∑ a : Fin Q.dim, ∑ b : Fin Q.dim,
            max (B a b) 0 * ((Q.expr ξ y a) ^ 2 + (Q.expr ξ y b) ^ 2) :=
          setIntegral_mono_ae_restrict hint_lhs
            (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint_rhs a b)
            (by filter_upwards [ae_restrict_mem Q.isOpen_region.measurableSet] with y hy; exact hpt y hy)
      _ = ∑ a : Fin Q.dim, ∑ b : Fin Q.dim, max (B a b) 0 *
            ((∫ y in Q.region, (Q.expr ξ y a) ^ 2) + (∫ y in Q.region, (Q.expr ξ y b) ^ 2)) := by
          rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint_rhs a b]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finset_sum _ fun b _ => hint_rhs a b]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_left, integral_add (hL2 a) (hL2 b)]
      _ ≤ ∑ a : Fin Q.dim, ∑ b : Fin Q.dim, max (B a b) 0 *
            ((chartSobolevNormVec Q.region k 2 (Q.expr ξ)) ^ 2 +
              (chartSobolevNormVec Q.region k 2 (Q.expr ξ)) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (add_le_add (l2_patch_coord_le_src Q hξ a)
              (l2_patch_coord_le_src Q hξ b)) (le_max_right _ _)
      _ = 2 * Bmax * (chartSobolevNormVec Q.region k 2 (Q.expr ξ)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]; dsimp only [Bmax]; ring
  choose Cj hCj0 hCj using hpatch_bd
  -- 2. End bounds (for both ends `b : Bool`, weight `0` or `δ`)
  have hend_bd : ∀ b : Bool, ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (ξ : FloerAlong x.raw),
        IsFloerTail k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b (c.tube b) ξ) →
        IntegrableOn (fun y => x.raw.floerMetric ((reflectAt b y) 1)
            (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y)))
          (endPeriod c.cut) volume ∧
        (∫ y in endPeriod c.cut,
          x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
            (ξ (reflectAt b y)) (ξ (reflectAt b y))) ≤
          Cb * (floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b (c.tube b) ξ)) ^ 2 := by
    intro b
    let Ab := c.tube b
    obtain ⟨εb, hεb, hdomb⟩ := tube_dom_ball Ab
    obtain ⟨Rb, hRb⟩ := eventually_inTube_norm_lt m.stage.map b Ab (half_pos hεb)
    let M : ℝ := max c.cut (max (m.R : ℝ) Rb)
    let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
    -- Compact set for `c.cut ≤ r ≤ M`
    let Rect : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc c.cut M}
    have hRect_comp : IsCompact Rect := by
      have heq : Rect = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' (Set.pi Set.univ fun i : Fin 2 =>
          if i = 0 then Set.Icc (0 : ℝ) 1 else Set.Icc c.cut M) := by
        ext y; constructor
        · intro ⟨h0, h1⟩; refine ⟨fun i => y i, fun i _ => ?_, by ext i; fin_cases i <;> rfl⟩
          fin_cases i <;> simpa using ‹_›
        · rintro ⟨f, hf, rfl⟩
          exact ⟨by simpa using hf 0 (Set.mem_univ _), by simpa using hf 1 (Set.mem_univ _)⟩
      rw [heq]
      exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    let phi : PlaneCoord → ℝ × (ℝ × (Fin Ab.n → ℝ)) :=
      fun y => ((reflectAt b y) 1, (y 0, x.raw.map.logAt b Ab y))
    have hphi_cont : ContinuousOn phi Rect := by
      have hout : Continuous (x.raw.map.outward b) := Tube.outward_cont x.raw.map b
      have hpair : Continuous (fun y : PlaneCoord => (y 0, x.raw.map.outward b y)) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk hout
      have hlog : ContinuousOn (fun y : PlaneCoord => x.raw.map.logAt b Ab y) Rect :=
        Ab.smoothLog.continuousOn.comp hpair.continuousOn fun y hy => c.inTube b y hy.2.1
      have hr1 : Continuous (fun y : PlaneCoord => (reflectAt b y) 1) := by
        cases b with
        | true => exact (EuclideanSpace.proj (1 : Fin 2)).continuous
        | false =>
          have : (fun y : PlaneCoord => (reflectAt false y) 1) = fun y => -(y 1) := by
            funext y; simp [reflectAt, planeDir]; ring
          rw [this]; exact (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
      exact hr1.continuousOn.prod ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod hlog)
    let K1 : Set (ℝ × (ℝ × (Fin Ab.n → ℝ))) := phi '' Rect
    let K2 : Set (ℝ × (ℝ × (Fin Ab.n → ℝ))) :=
      {s₀} ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ closedBall 0 (εb / 2))
    have hK_comp : IsCompact (K1 ∪ K2) :=
      (hRect_comp.image_of_continuousOn hphi_cont).union
        (isCompact_singleton.prod (isCompact_Icc.prod (isCompact_closedBall 0 (εb / 2))))
    have hK_sub : K1 ∪ K2 ⊆ Set.univ ×ˢ {z : ℝ × (Fin Ab.n → ℝ) | z.2 ∈ Ab.dom (z.1 : FloerTime)} := by
      rintro p (⟨y, hy, rfl⟩ | ⟨_, _, hv⟩)
      · exact ⟨trivial, (Ab.exp_log _ _ (c.inTube b y hy.2.1)).1⟩
      · exact ⟨trivial, hdomb _ _ (by rw [mem_closedBall_zero_iff] at hv; linarith)⟩
    choose Bij hBij using fun i j : Fin Ab.n =>
      hK_comp.exists_bound_of_continuousOn ((continuousOn_tubeMetricEntry_joint x.raw Ab i j).mono hK_sub)
    let Bmax : ℝ := ∑ i : Fin Ab.n, ∑ j : Fin Ab.n, max (Bij i j) 0
    have hw_nn : 0 ≤ mixedEndWeight δ b₀ b := by
      unfold mixedEndWeight; split_ifs
      · exact le_rfl
      · exact x.raw.small.2.1.le
    refine ⟨2 * Bmax, by positivity, fun ξ htail => ?_⟩
    have hE_bd : ∀ (i j : Fin Ab.n) (y : PlaneCoord), y ∈ endPeriod c.cut →
        |tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y)| ≤ max (Bij i j) 0 := by
      intro i j y hy
      by_cases hyM : y 1 ≤ M
      · have hyR : y ∈ Rect := ⟨⟨hy.1, hy.2.1.le⟩, ⟨hy.2.2, hyM⟩⟩
        exact (hBij i j (phi y) (Or.inl ⟨y, hyR, rfl⟩)).trans (le_max_left _ _)
      · have hJ_eq : x.raw.path.J ((reflectAt b y) 1) = x.raw.path.J s₀ := by
          cases b with
          | true =>
            have h1 : (m.R : ℝ) ≤ y 1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_not_ge hyM)
            change m.stage.path.J (y 1) = m.stage.path.J (m.R : ℝ)
            rw [(m.stage.right _ h1).2, (m.stage.right _ le_rfl).2]
          | false =>
            have h1 : -(y 1) ≤ -(m.R : ℝ) := neg_le_neg (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_not_ge hyM))
            have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            change m.stage.path.J ((reflectAt false y) 1) = m.stage.path.J (-(m.R : ℝ))
            rw [hr1, (m.stage.left _ h1).2, (m.stage.left _ le_rfl).2]
        have heq_s : tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y) =
            tubeMetricEntry x.raw Ab s₀ i j (y 0, x.raw.map.logAt b Ab y) := by
          unfold tubeMetricEntry FloerCylinderInput.floerMetric; rw [hJ_eq]
        rw [heq_s]
        have hmem2 : (s₀, (y 0, x.raw.map.logAt b Ab y)) ∈ K2 := by
          refine ⟨rfl, ⟨hy.1, hy.2.1.le⟩, ?_⟩
          rw [mem_closedBall_zero_iff]
          have hRb_le : Rb ≤ y 1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_not_ge hyM)
          exact le_of_lt (hRb y hRb_le).2
        exact (hBij i j _ (Or.inr hmem2)).trans (le_max_left _ _)
    have hexp_end : ∀ y ∈ endPeriod c.cut,
        x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) =
        ∑ i : Fin Ab.n, ∑ j : Fin Ab.n,
          tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y) *
            x.raw.tubeExpr b Ab ξ y i * x.raw.tubeExpr b Ab ξ y j := by
      intro y hy
      have hin : x.raw.map.outward b y ∈ Ab.image (y 0 : FloerTime) := c.inTube b y hy.2.2
      have hpt_eq : floerPoint m.stage.map (reflectAt b y) = Ab.exp (y 0 : FloerTime) (x.raw.map.logAt b Ab y) := by
        have h1 : floerPoint m.stage.map (reflectAt b y) = x.raw.map.outward b y := by
          cases b with
          | true => rfl
          | false =>
            show m.stage.map.u ((reflectAt false y 0 : FloerTime), reflectAt false y 1) =
              m.stage.map.u ((y 0 : FloerTime), -y 1)
            have h0 : reflectAt false y 0 = y 0 := by simp [reflectAt, planeDir]
            have h1' : reflectAt false y 1 = -y 1 := by simp [reflectAt, planeDir]; ring
            rw [h0, h1']
        rw [h1, FloerCylinderMap.logAt, (Ab.exp_log _ _ hin).2]
      letI : ChartedSpace T.B (↑m.stage.includeData : FloerOperatorDatum).raw.target.M :=
        (inferInstance : ChartedSpace T.B T.M)
      have hvec_eq : ξ (reflectAt b y) =
          mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (y 0 : FloerTime)) (x.raw.map.logAt b Ab y)
            (x.raw.tubeExpr b Ab ξ y) := by
        have hin' : m.stage.map.outward b y ∈ Ab.image (y 0 : FloerTime) := hin
        exact (mfderiv_tube_exp_log Ab (y 0 : FloerTime) hin' (ξ (reflectAt b y))).symm
      rw [hpt_eq, hvec_eq]
      dsimp only [x]
      exact floerMetric_tube_expand m.stage.includeData.1.raw Ab ((reflectAt b y) 1)
        (y 0, m.stage.includeData.1.raw.map.logAt b Ab y)
        (m.stage.includeData.1.raw.tubeExpr b Ab ξ y)
        (m.stage.includeData.1.raw.tubeExpr b Ab ξ y)
    have hpt_end : ∀ y ∈ endPeriod c.cut,
        x.raw.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
        ∑ i : Fin Ab.n, ∑ j : Fin Ab.n,
          max (Bij i j) 0 * ((x.raw.tubeExpr b Ab ξ y i) ^ 2 + (x.raw.tubeExpr b Ab ξ y j) ^ 2) := by
      intro y hy; rw [hexp_end y hy]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hB := hE_bd i j y hy
      have h1 : tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y) *
          x.raw.tubeExpr b Ab ξ y i * x.raw.tubeExpr b Ab ξ y j ≤
          |tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y)| *
            (|x.raw.tubeExpr b Ab ξ y i| * |x.raw.tubeExpr b Ab ξ y j|) := by
        have hle := le_abs_self (tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y) *
          x.raw.tubeExpr b Ab ξ y i * x.raw.tubeExpr b Ab ξ y j)
        rw [abs_mul, abs_mul] at hle; linarith [mul_assoc (|tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y)|) (|x.raw.tubeExpr b Ab ξ y i|) (|x.raw.tubeExpr b Ab ξ y j|)]
      have h2 : |x.raw.tubeExpr b Ab ξ y i| * |x.raw.tubeExpr b Ab ξ y j| ≤
          (x.raw.tubeExpr b Ab ξ y i) ^ 2 + (x.raw.tubeExpr b Ab ξ y j) ^ 2 := by
        nlinarith [sq_abs (x.raw.tubeExpr b Ab ξ y i), sq_abs (x.raw.tubeExpr b Ab ξ y j),
          sq_nonneg (|x.raw.tubeExpr b Ab ξ y i| - |x.raw.tubeExpr b Ab ξ y j|)]
      nlinarith [le_max_right (Bij i j) 0,
        abs_nonneg (tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y)),
        mul_nonneg (abs_nonneg (x.raw.tubeExpr b Ab ξ y i)) (abs_nonneg (x.raw.tubeExpr b Ab ξ y j))]
    have hL2_end : ∀ i : Fin Ab.n,
        IntegrableOn (fun y => (x.raw.tubeExpr b Ab ξ y i) ^ 2) (endPeriod c.cut) volume ∧
        (∫ y in endPeriod c.cut, (x.raw.tubeExpr b Ab ξ y i) ^ 2) ≤
          (floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b Ab ξ)) ^ 2 :=
      fun i => l2_tail_coord_le_src hw_nn c.zero_le_cut htail i
    have hmeas_tube : ∀ i : Fin Ab.n,
        AEStronglyMeasurable (fun y => x.raw.tubeExpr b Ab ξ y i) (volume.restrict (endPeriod c.cut)) := by
      intro i; obtain ⟨G, hG, _⟩ := htail
      have h00 : (0, 0) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hsub := restrict_endPeriod_le_endStrip_src c.cut
      exact ((hG i (0, 0) h00).2.2.mono_measure hsub).congr (EventuallyEq.symm (ae_mono hsub (hG i (0, 0) h00).1))
    have hphi_cont_end : ContinuousOn phi (endPeriod c.cut) := by
      have hout : Continuous (x.raw.map.outward b) := Tube.outward_cont x.raw.map b
      have hpair : Continuous (fun y : PlaneCoord => (y 0, x.raw.map.outward b y)) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk hout
      have hlog : ContinuousOn (fun y : PlaneCoord => x.raw.map.logAt b Ab y) (endPeriod c.cut) :=
        Ab.smoothLog.continuousOn.comp hpair.continuousOn fun y hy => c.inTube b y hy.2.2
      have hr1 : Continuous (fun y : PlaneCoord => (reflectAt b y) 1) := by
        cases b with
        | true => exact (EuclideanSpace.proj (1 : Fin 2)).continuous
        | false =>
          have : (fun y : PlaneCoord => (reflectAt false y) 1) = fun y => -(y 1) := by
            funext y; simp [reflectAt, planeDir]; ring
          rw [this]; exact (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
      exact hr1.continuousOn.prod ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod hlog)
    have hint_rhs : ∀ i j : Fin Ab.n,
        IntegrableOn (fun y => max (Bij i j) 0 *
          ((x.raw.tubeExpr b Ab ξ y i) ^ 2 + (x.raw.tubeExpr b Ab ξ y j) ^ 2))
          (endPeriod c.cut) volume :=
      fun i j => ((hL2_end i).1.add (hL2_end j).1).const_mul _
    have hint_lhs : IntegrableOn (fun y => x.raw.floerMetric ((reflectAt b y) 1)
          (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y)))
        (endPeriod c.cut) volume := by
      refine Integrable.mono' (integrable_finset_sum (Finset.univ : Finset (Fin Ab.n)) fun i _ =>
        integrable_finset_sum (Finset.univ : Finset (Fin Ab.n)) fun j _ => hint_rhs i j) ?_ ?_
      · have hm_sum : AEStronglyMeasurable (fun y => ∑ i : Fin Ab.n, ∑ j : Fin Ab.n,
            tubeMetricEntry x.raw Ab ((reflectAt b y) 1) i j (y 0, x.raw.map.logAt b Ab y) *
              x.raw.tubeExpr b Ab ξ y i * x.raw.tubeExpr b Ab ξ y j)
            (volume.restrict (endPeriod c.cut)) :=
          Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
            (((((continuousOn_tubeMetricEntry_joint x.raw Ab i j).comp hphi_cont_end fun y hy =>
              ⟨trivial, (Ab.exp_log _ _ (c.inTube b y hy.2.2)).1⟩).aestronglyMeasurable
                (measurableSet_endPeriod_src c.cut)).mul (hmeas_tube i)).mul (hmeas_tube j))
        refine hm_sum.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod_src c.cut)] with y hy
        exact (hexp_end y hy).symm
      · filter_upwards [ae_restrict_mem (measurableSet_endPeriod_src c.cut)] with y hy
        rw [Real.norm_of_nonneg (floerMetric_nonneg' x.raw _ _ _)]
        exact hpt_end y hy
    refine ⟨hint_lhs, ?_⟩
    calc (∫ y in endPeriod c.cut, x.raw.floerMetric ((reflectAt b y) 1)
            (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y)))
        ≤ ∫ y in endPeriod c.cut, ∑ i : Fin Ab.n, ∑ j : Fin Ab.n,
            max (Bij i j) 0 * ((x.raw.tubeExpr b Ab ξ y i) ^ 2 + (x.raw.tubeExpr b Ab ξ y j) ^ 2) :=
          setIntegral_mono_ae_restrict hint_lhs
            (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint_rhs i j)
            (by filter_upwards [ae_restrict_mem (measurableSet_endPeriod_src c.cut)] with y hy; exact hpt_end y hy)
      _ = ∑ i : Fin Ab.n, ∑ j : Fin Ab.n, max (Bij i j) 0 *
            ((∫ y in endPeriod c.cut, (x.raw.tubeExpr b Ab ξ y i) ^ 2) +
              (∫ y in endPeriod c.cut, (x.raw.tubeExpr b Ab ξ y j) ^ 2)) := by
          rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum _ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_left, integral_add (hL2_end i).1 (hL2_end j).1]
      _ ≤ ∑ i : Fin Ab.n, ∑ j : Fin Ab.n, max (Bij i j) 0 *
            ((floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b Ab ξ)) ^ 2 +
              (floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b Ab ξ)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (add_le_add (hL2_end i).2 (hL2_end j).2) (le_max_right _ _)
      _ = 2 * Bmax * (floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b Ab ξ)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]; dsimp only [Bmax]; ring
  choose Cb hCb0 hCb using hend_bd
  -- 3. Combine compact middle + two ends
  let C_tot : ℝ := (∑ j : Fin c.m, Cj j) + Cb true + Cb false
  have hCtot_nn : 0 ≤ C_tot :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => hCj0 j) (hCb0 true)) (hCb0 false)
  refine ⟨C_tot, hCtot_nn, fun w ξ hw => ?_⟩
  have hmem := P.srcReal.rep_mem w ξ hw
  set f : PlaneCoord → ℝ := fun y => x.raw.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)
  have hf_nn : ∀ y, 0 ≤ f y := fun y => floerMetric_nonneg' x.raw _ _ _
  have hint_pos : IntegrableOn f (endPeriod c.cut) volume := by
    simpa [f, reflectAt] using (hCb true ξ (hmem.2.2 true)).1
  let negEnd : Set PlaneCoord := {y ∈ fundStrip | y 1 ≤ -c.cut}
  have hneg_pre : refl1 ⁻¹' endPeriod c.cut = negEnd := by
    ext y; simp only [Set.mem_preimage, endPeriod, negEnd, fundStrip, Set.mem_setOf_eq,
      refl1_zero, refl1_one]
    constructor
    · intro h; exact ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩
    · intro h; exact ⟨h.1.1, h.1.2, by linarith [h.2]⟩
  have hneg_pre' : refl1 ⁻¹' negEnd = endPeriod c.cut := by
    ext y; simp only [Set.mem_preimage, negEnd, endPeriod, fundStrip, Set.mem_setOf_eq,
      refl1_zero, refl1_one]
    constructor
    · intro h; exact ⟨h.1.1, h.1.2, by linarith [h.2]⟩
    · intro h; exact ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩
  have hint_neg : IntegrableOn f negEnd volume := by
    have h1 := (hCb false ξ (hmem.2.2 false)).1
    have hmp := refl1.measurePreserving
    have h2 : IntegrableOn (f ∘ refl1) (refl1 ⁻¹' negEnd) volume := by
      rw [hneg_pre']
      refine h1.congr_fun (fun y _ => ?_) (measurableSet_endPeriod_src c.cut)
      have href : reflectAt false y = refl1 y := by
        ext i; fin_cases i <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
      change _ = f (refl1 y)
      simp only [f, ← href]
    exact (hmp.integrableOn_comp_preimage refl1.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp h2
  have hint_neg_eq : (∫ y in negEnd, f y) =
      ∫ y in endPeriod c.cut, x.raw.floerMetric ((reflectAt false y) 1)
        (floerPoint m.stage.map (reflectAt false y)) (ξ (reflectAt false y)) (ξ (reflectAt false y)) := by
    have hsym := refl1.measurePreserving.setIntegral_preimage_emb
      refl1.toHomeomorph.toMeasurableEquiv.measurableEmbedding f negEnd
    rw [hneg_pre'] at hsym
    rw [← hsym]
    refine setIntegral_congr_fun (measurableSet_endPeriod_src c.cut) fun y _ => ?_
    have href : reflectAt false y = refl1 y := by
      ext i; fin_cases i <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
    simp only [f, ← href]
  have hint_patch : ∀ j : Fin c.m, IntegrableOn f (c.patch j).region volume :=
    fun j => (hCj j ξ (hmem.2.1 (c.patch j))).1
  let mid : Set PlaneCoord := {y ∈ fundStrip | |y 1| ≤ c.cut}
  have hmid_sub : mid ⊆ ⋃ j : Fin c.m, (c.patch j).region := fun y hy =>
    c.covers ⟨hy.1.1, hy.1.2.le, hy.2⟩
  have hint_union : IntegrableOn f (⋃ j : Fin c.m, (c.patch j).region) volume := by
    have hfin : (⋃ j : Fin c.m, (c.patch j).region) = ⋃ j ∈ (Finset.univ : Finset (Fin c.m)), (c.patch j).region := by
      simp
    rw [hfin]
    exact integrableOn_finset_iUnion.mpr fun j _ => hint_patch j
  have hint_mid : IntegrableOn f mid volume := hint_union.mono_set hmid_sub
  have hfund_sub : fundStrip ⊆ mid ∪ (endPeriod c.cut ∪ negEnd) := fun y hy => by
    by_cases h1 : c.cut ≤ y 1
    · exact Or.inr (Or.inl ⟨hy.1, hy.2, h1⟩)
    · by_cases h2 : y 1 ≤ -c.cut
      · exact Or.inr (Or.inr ⟨hy, h2⟩)
      · exact Or.inl ⟨hy, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hint_fund : IntegrableOn f fundStrip volume :=
    (hint_mid.union (hint_pos.union hint_neg)).mono_set hfund_sub
  refine ⟨hint_fund, ?_⟩
  have hmid_le : (∫ y in mid, f y) ≤ ∑ j : Fin c.m, ∫ y in (c.patch j).region, f y := by
    calc (∫ y in mid, f y)
        ≤ ∫ y in ⋃ j : Fin c.m, (c.patch j).region, f y :=
          setIntegral_mono_set hint_union (Eventually.of_forall hf_nn) hmid_sub.eventuallyLE
      _ ≤ ∑ j : Fin c.m, ∫ y in (c.patch j).region, f y := by
          have hfin : (⋃ j : Fin c.m, (c.patch j).region) = ⋃ j ∈ (Finset.univ : Finset (Fin c.m)), (c.patch j).region := by
            simp
          rw [hfin]
          exact setIntegral_finset_biUnion_le_of_nonneg Finset.univ hf_nn fun j _ => hint_patch j
  have hfund_le : (∫ y in fundStrip, f y) ≤
      (∫ y in mid, f y) + (∫ y in endPeriod c.cut, f y) + (∫ y in negEnd, f y) := by
    calc (∫ y in fundStrip, f y)
        ≤ ∫ y in mid ∪ (endPeriod c.cut ∪ negEnd), f y :=
          setIntegral_mono_set (hint_mid.union (hint_pos.union hint_neg))
            (Eventually.of_forall hf_nn) hfund_sub.eventuallyLE
      _ ≤ (∫ y in mid, f y) + (∫ y in endPeriod c.cut ∪ negEnd, f y) :=
          setIntegral_union_le_of_nonneg hf_nn hint_mid (hint_pos.union hint_neg)
      _ ≤ (∫ y in mid, f y) + ((∫ y in endPeriod c.cut, f y) + (∫ y in negEnd, f y)) :=
          add_le_add_left (setIntegral_union_le_of_nonneg hf_nn hint_pos hint_neg) _
      _ = _ := by ring
  have hnorm_w : ‖w‖ = mixedSourceNorm c b₀ ξ := P.srcReal.norm_rep w ξ hw
  have hpatch_le_norm : ∀ j : Fin c.m,
      chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ξ) ≤ ‖w‖ := fun j => by
    rw [hnorm_w]; unfold mixedSourceNorm mixedAlongNorm
    have h1 : chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ξ) ≤
        ∑ j', chartSobolevNormVec (c.patch j').region k 2 ((c.patch j').expr ξ) :=
      Finset.single_le_sum (f := fun j' => chartSobolevNormVec (c.patch j').region k 2 ((c.patch j').expr ξ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    exact le_add_of_le_of_nonneg h1 (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have htail_le_norm : ∀ b : Bool,
      floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b (c.tube b) ξ) ≤ ‖w‖ := fun b => by
    rw [hnorm_w]; unfold mixedSourceNorm mixedAlongNorm
    have h1 : floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (x.raw.tubeExpr b (c.tube b) ξ) ≤
        ∑ b' : Bool, floerTailNorm k (mixedEndWeight δ b₀ b') c.cut (x.raw.tubeExpr b' (c.tube b') ξ) :=
      Finset.single_le_sum (f := fun b' => floerTailNorm k (mixedEndWeight δ b₀ b') c.cut
          (x.raw.tubeExpr b' (c.tube b') ξ))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) h1
  have hsum_patches : (∑ j : Fin c.m, ∫ y in (c.patch j).region, f y) ≤ (∑ j : Fin c.m, Cj j) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (hCj j ξ (hmem.2.1 (c.patch j))).2
    have h2 : (chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ξ)) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hnn : 0 ≤ chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr ξ) :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      nlinarith [hpatch_le_norm j]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hCj0 j))
  have hpos_le : (∫ y in endPeriod c.cut, f y) ≤ Cb true * ‖w‖ ^ 2 := by
    have h1 : (∫ y in endPeriod c.cut, f y) ≤
        Cb true * (floerTailNorm k (mixedEndWeight δ b₀ true) c.cut (x.raw.tubeExpr true (c.tube true) ξ)) ^ 2 := by
      simpa [f, reflectAt] using (hCb true ξ (hmem.2.2 true)).2
    have h2 : (floerTailNorm k (mixedEndWeight δ b₀ true) c.cut (x.raw.tubeExpr true (c.tube true) ξ)) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hnn : 0 ≤ floerTailNorm k (mixedEndWeight δ b₀ true) c.cut (x.raw.tubeExpr true (c.tube true) ξ) :=
        ENNReal.toReal_nonneg
      nlinarith [htail_le_norm true, hnn]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hCb0 true))
  have hneg_le : (∫ y in negEnd, f y) ≤ Cb false * ‖w‖ ^ 2 := by
    rw [hint_neg_eq]
    have h1 := (hCb false ξ (hmem.2.2 false)).2
    have h2 : (floerTailNorm k (mixedEndWeight δ b₀ false) c.cut (x.raw.tubeExpr false (c.tube false) ξ)) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hnn : 0 ≤ floerTailNorm k (mixedEndWeight δ b₀ false) c.cut (x.raw.tubeExpr false (c.tube false) ξ) :=
        ENNReal.toReal_nonneg
      nlinarith [htail_le_norm false, hnn]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hCb0 false))
  calc (∫ y in fundStrip, f y)
      ≤ (∫ y in mid, f y) + (∫ y in endPeriod c.cut, f y) + (∫ y in negEnd, f y) := hfund_le
    _ ≤ (∑ j : Fin c.m, Cj j) * ‖w‖ ^ 2 + Cb true * ‖w‖ ^ 2 + Cb false * ‖w‖ ^ 2 :=
        add_le_add (add_le_add (hmid_le.trans hsum_patches) hpos_le) hneg_le
    _ = C_tot * ‖w‖ ^ 2 := by dsimp only [C_tot]; ring

private theorem setIntegral_sq_comp_emb {τ : PlaneCoord → PlaneCoord}
    (hτ_mp : MeasurePreserving τ volume volume) (hτ_emb : MeasurableEmbedding τ)
    {S T : Set PlaneCoord} (hsub : τ '' S ⊆ T) {f : PlaneCoord → ℝ}
    (hf : IntegrableOn (fun z => (f z) ^ 2) T volume) :
    IntegrableOn (fun y => (f (τ y)) ^ 2) S volume ∧
      (∫ y in S, (f (τ y)) ^ 2) ≤ ∫ z in T, (f z) ^ 2 := by
  have hpre : τ ⁻¹' (τ '' S) = S := Set.preimage_image_eq _ hτ_emb.injective
  have hint_img : IntegrableOn (fun z => (f z) ^ 2) (τ '' S) volume := hf.mono_set hsub
  have hint_s : IntegrableOn (fun y => (f (τ y)) ^ 2) S volume := by
    rw [← hpre]; exact (hτ_mp.integrableOn_comp_preimage hτ_emb).mpr hint_img
  refine ⟨hint_s, ?_⟩
  have h1 := hτ_emb.setIntegral_map (μ := volume) (s := τ '' S) (g := fun z => (f z) ^ 2)
  rw [hτ_mp.map_eq, hpre] at h1
  rw [← h1]
  exact setIntegral_mono_set hf (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE

set_option maxHeartbeats 2500000 in
private theorem glueW1_l2_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁) (P₁ : MixedWeightPiece m₁ false A C₁)
    {ε : ℝ} (hε : 0 < ε) (hdom : ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < ε → v ∈ A.dom t) :
    ∃ C_g1 : ℝ, 0 ≤ C_g1 ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L →
      max 8 (max (2 * (m₁.R : ℝ) + 4) (max (2 * (m₂.R : ℝ) + 4) (P₁.choice.cut + 2))) ≤ L →
      (∀ (t : FloerTime) (s : ℝ), s ≤ 4 - L / 2 →
        m₁.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₁.stage.map.u (t, s))‖ < ε / 2) →
      (∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 →
        d.glued.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (d.glued.stage.map.u (t, s))‖ < ε / 2) →
      ∀ (w₁ : P₁.W₀) (ξ₁ : FloerAlong m₁.stage.includeData.1.raw),
        P₁.srcRel w₁ ξ₁ →
        IntegrableOn (fun y => d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y))
          fundStrip volume →
        (∫ y in fundStrip, d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y)) ≤
          C_g1 * ‖w₁‖ ^ 2 := by
  let x₁ := m₁.stage.includeData.1
  obtain ⟨C_m1, hCm1_nn, hCm1⟩ := mixedSource_l2_bound m₁ false A C₁ P₁
  let K_tube : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ closedBall 0 (ε / 2)
  have hKt_comp : IsCompact K_tube := isCompact_Icc.prod (isCompact_closedBall 0 (ε / 2))
  have hKt_sub : K_tube ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩; rw [mem_closedBall_zero_iff] at hv; exact hdom _ _ (by linarith)
  choose Bij hBij using fun i j : Fin A.n =>
    hKt_comp.exists_bound_of_continuousOn
      ((continuousOn_tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j).mono hKt_sub)
  let Bmax : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨C_m1 + 2 * Bmax, by linarith, fun L d hd hL hIn1 hIn3 w₁ ξ₁ hw₁ hint3 => ?_⟩
  let x₃ := d.glued.stage.includeData.1
  have hL8 : 8 ≤ L := le_trans (le_max_left _ _) hL
  have hLm1 : 2 * (m₁.R : ℝ) + 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLm2 : 2 * (m₂.R : ℝ) + 4 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hLcut : P₁.choice.cut + 2 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  set f3 : PlaneCoord → ℝ := fun y =>
    x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y)
  have hf3_nn : ∀ y, 0 ≤ f3 y := fun y => floerMetric_nonneg' x₃.raw _ _ _
  let S_hi : Set PlaneCoord := {y ∈ fundStrip | 1 ≤ y 1}
  let S_mid : Set PlaneCoord := {y ∈ fundStrip | -L / 2 < y 1 ∧ y 1 < 1}
  let S_lo : Set PlaneCoord := {y ∈ fundStrip | y 1 ≤ -L / 2}
  have hfund_sub : fundStrip ⊆ S_hi ∪ (S_mid ∪ S_lo) := fun y hy => by
    by_cases h1 : 1 ≤ y 1
    · exact Or.inl ⟨hy, h1⟩
    · by_cases h2 : y 1 ≤ -L / 2
      · exact Or.inr (Or.inr ⟨hy, h2⟩)
      · exact Or.inr (Or.inl ⟨hy, not_le.1 h2, not_le.1 h1⟩)
  have hint_hi : IntegrableOn f3 S_hi volume := hint3.mono_set fun _ h => h.1
  have hint_mid : IntegrableOn f3 S_mid volume := hint3.mono_set fun _ h => h.1
  have hint_lo : IntegrableOn f3 S_lo volume := hint3.mono_set fun _ h => h.1
  -- S_lo integral is 0
  have hlo_zero : (∫ y in S_lo, f3 y) = 0 := by
    have h0 : ∀ y ∈ S_lo, f3 y = 0 := fun y hy => by
      have h1 : glueW1Rep d A L ξ₁ y = 0 := by
        unfold glueW1Rep; rw [if_neg (by linarith [hy.2]), if_pos hy.2]
      simp [f3, h1, FloerCylinderInput.floerMetric]
    exact setIntegral_eq_zero_of_forall_eq_zero h0
  -- S_hi integral ≤ C_m1 * ‖w₁‖ ^ 2
  have hhi_le : (∫ y in S_hi, f3 y) ≤ C_m1 * ‖w₁‖ ^ 2 := by
    let f1 : PlaneCoord → ℝ := fun z =>
      x₁.raw.floerMetric (z 1) (floerPoint m₁.stage.map z) (ξ₁ z) (ξ₁ z)
    have hsh_eq : ∀ y ∈ S_hi, f3 y = f1 (y + !₂[0, -L]) := fun y hy => by
      have h1 : 1 ≤ y 1 := hy.2
      have hsub : y - !₂[0, L] = y + !₂[0, -L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have hrep : glueW1Rep d A L ξ₁ y = ξ₁ (y + !₂[0, -L]) := by
        unfold glueW1Rep; rw [if_pos h1, hsub]
      have hu : floerPoint d.glued.stage.map y = floerPoint m₁.stage.map (y + !₂[0, -L]) := by
        unfold floerPoint
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
      have hJ : x₃.raw.path.J (y 1) = x₁.raw.path.J ((y + !₂[0, -L]) 1) := by
        have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [hy1]; exact (hd.2.2.2.1 (y 1) (by linarith)).2
      show x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y) = _
      unfold FloerCylinderInput.floerMetric
      rw [hJ, hu, hrep]; rfl
    have hmeas_Shi : MeasurableSet S_hi :=
      measurableSet_fundStrip.inter (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
    have himg_sub : (fun y => y + !₂[0, -L]) '' S_hi ⊆ fundStrip := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by simpa using hy.1.1, by simpa using hy.1.2⟩
    have hmp := measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord)
    have hpre : (fun y : PlaneCoord => y + !₂[0, -L]) ⁻¹' ((fun y => y + !₂[0, -L]) '' S_hi) = S_hi :=
      Set.preimage_image_eq _ (add_left_injective _)
    calc (∫ y in S_hi, f3 y)
        = ∫ y in S_hi, f1 (y + !₂[0, -L]) := setIntegral_congr_fun hmeas_Shi hsh_eq
      _ = ∫ z in (fun y => y + !₂[0, -L]) '' S_hi, f1 z := by
          rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) f1, hpre]
      _ ≤ ∫ z in fundStrip, f1 z :=
          setIntegral_mono_set (hCm1 w₁ ξ₁ hw₁).1
            (Eventually.of_forall fun z => floerMetric_nonneg' x₁.raw _ _ _) himg_sub.eventuallyLE
      _ ≤ C_m1 * ‖w₁‖ ^ 2 := (hCm1 w₁ ξ₁ hw₁).2
  -- S_mid integral ≤ 2 * Bmax * ‖w₁‖ ^ 2
  have hmid_le : (∫ y in S_mid, f3 y) ≤ 2 * Bmax * ‖w₁‖ ^ 2 := by
    have hmeas_Smid : MeasurableSet S_mid :=
      measurableSet_fundStrip.inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet)
    let τ : PlaneCoord → PlaneCoord := fun y => refl1 (y + !₂[0, -L])
    have hτ_mp : MeasurePreserving τ volume volume :=
      refl1.measurePreserving.comp (measurePreserving_add_right volume (!₂[0, -L] : PlaneCoord))
    have hτ_emb : MeasurableEmbedding τ :=
      refl1.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp (measurableEmbedding_addRight _)
    have hτ_sub : τ '' S_mid ⊆ endPeriod P₁.choice.cut := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨by simpa [τ, refl1_zero] using hy.1.1, by simpa [τ, refl1_zero] using hy.1.2, ?_⟩
      have : τ y 1 = L - y 1 := by simp [τ, refl1_one]; ring
      linarith [hy.2.2]
    have hpt_mid : ∀ y ∈ S_mid, f3 y ≤ ∑ i : Fin A.n, ∑ j : Fin A.n,
        max (Bij i j) 0 * ((x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2 +
          (x₁.raw.tubeExpr false A ξ₁ (τ y) j) ^ 2) := by
      intro y hy
      have hJ_eq : x₃.raw.path.J (y 1) = x₁.raw.path.J (-(m₁.R : ℝ)) := by
        by_cases hy0 : 0 ≤ y 1
        · change d.glued.stage.path.J (y 1) = _
          rw [(hd.2.2.2.1 (y 1) hy0).2]
          have h1 : y 1 - L ≤ -(m₁.R : ℝ) := by linarith [hy.2.2]
          exact (m₁.stage.left _ h1).2.trans (m₁.stage.left _ le_rfl).2.symm
        · change d.glued.stage.path.J (y 1) = _
          rw [(hd.2.2.2.2.1 (y 1) (le_of_not_ge hy0)).2]
          have h2 : (m₂.R : ℝ) ≤ y 1 + L := by linarith [hy.2.1]
          have hq : m₂.stage.path.plus = m₁.stage.path.minus := hm.symm
          exact ((m₂.stage.right _ h2).2.trans hq).trans (m₁.stage.left _ le_rfl).2.symm
      have hy_abs : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      have hin3 := hIn3 (y 0 : FloerTime) (y 1) hy_abs
      have hlog_K : (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) ∈ K_tube :=
        ⟨⟨hy.1.1, hy.1.2.le⟩, by rw [mem_closedBall_zero_iff]; exact le_of_lt hin3.2⟩
      have hrep : glueW1Rep d A L ξ₁ y =
          tubeTransport A x₁.raw.liftMap x₃.raw.liftMap (gam1 L) (-L) ξ₁ y := by
        unfold glueW1Rep; rw [if_neg (not_le.2 hy.2.2), if_neg (not_le.2 hy.2.1)]
      set v : Fin A.n → ℝ := x₁.raw.tubeExpr false A ξ₁ (τ y)
      have hv_eq : v = mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (x₁.raw.liftMap (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])) := by
        have hτ0 : (τ y 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp [τ, refl1_zero]
        have href_τ : reflectAt false (τ y) = y + !₂[0, -L] := by
          ext i; fin_cases i <;> simp [τ, reflectAt, planeDir, refl1_zero, refl1_one]; ring
        have hout_τ : x₁.raw.map.outward false (τ y) = x₁.raw.liftMap (y + !₂[0, -L]) := by
          change m₁.stage.map.u ((τ y 0 : FloerTime), -(τ y 1)) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          have h0' : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : -(τ y 1) = (y + !₂[0, -L]) 1 := by simp [τ, refl1_one]; ring
          rw [hτ0, h0', h1']
        unfold v FloerCylinderInput.tubeExpr
        rw [hτ0, hout_τ, href_τ]; rfl
      have hf3_exp : f3 y =
          ∑ i : Fin A.n, ∑ j : Fin A.n,
            tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
              (gam1 L (y 1) * v i) * (gam1 L (y 1) * v j) := by
        set v3 : Fin A.n → ℝ := A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)
        have hpt3 : floerPoint d.glued.stage.map y = A.exp (y 0 : FloerTime) v3 :=
          (A.exp_log _ _ hin3.1).2.symm
        have hvec3 : glueW1Rep d A L ξ₁ y =
            mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime)) v3 (gam1 L (y 1) • v) := by
          rw [hrep]; unfold tubeTransport; rw [← hv_eq, _root_.map_smul]; rfl
        have hm_eq : x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y) =
            x₁.raw.floerMetric (-(m₁.R : ℝ)) (floerPoint d.glued.stage.map y)
              (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y) := by
          unfold FloerCylinderInput.floerMetric; rw [hJ_eq]; rfl
        change x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y) = _
        rw [hm_eq, hvec3, hpt3]
        simpa [Pi.smul_apply, smul_eq_mul] using
          floerMetric_tube_expand x₁.raw A (-(m₁.R : ℝ)) (y 0, v3)
            (gam1 L (y 1) • v) (gam1 L (y 1) • v)
      rw [hf3_exp]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hB : |tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j
          (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| ≤ max (Bij i j) 0 :=
        (hBij i j _ hlog_K).trans (le_max_left _ _)
      have hg_sq : (gam1 L (y 1)) ^ 2 ≤ 1 := by
        have hgam := abs_gam1_le_one L (y 1)
        have hsq : (gam1 L (y 1)) ^ 2 = |gam1 L (y 1)| ^ 2 := (sq_abs _).symm
        rw [hsq]; nlinarith [abs_nonneg (gam1 L (y 1))]
      have h1 : tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
            (gam1 L (y 1) * v i) * (gam1 L (y 1) * v j) ≤
          max (Bij i j) 0 * ((gam1 L (y 1)) ^ 2 * (|v i| * |v j|)) := by
        have hle := le_abs_self (tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j
          (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
          (gam1 L (y 1) * v i) * (gam1 L (y 1) * v j))
        rw [abs_mul, abs_mul, abs_mul, abs_mul] at hle
        have hsq : |gam1 L (y 1)| * |gam1 L (y 1)| = (gam1 L (y 1)) ^ 2 := by rw [← sq, sq_abs]
        have heq : |tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| *
            (|gam1 L (y 1)| * |v i|) * (|gam1 L (y 1)| * |v j|) =
            |tubeMetricEntry x₁.raw A (-(m₁.R : ℝ)) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| *
            ((gam1 L (y 1)) ^ 2 * (|v i| * |v j|)) := by rw [← hsq]; ring
        rw [heq] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hB (by positivity))
      have h2 : (gam1 L (y 1)) ^ 2 * (|v i| * |v j|) ≤ (v i) ^ 2 + (v j) ^ 2 := by
        have h2a : |v i| * |v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
          nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
        nlinarith [sq_nonneg (gam1 L (y 1)), mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
    have htail1 : IsFloerTail k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁) := by
      have h := (P₁.srcReal.rep_mem w₁ ξ₁ hw₁).2.2 false
      have ht : P₁.choice.tube false = A := P₁.tube_eq
      change IsFloerTail k 0 P₁.choice.cut (x₁.raw.tubeExpr false (P₁.choice.tube false) ξ₁) at h
      rwa [ht] at h
    have hL2_i : ∀ i : Fin A.n,
        IntegrableOn (fun y => (x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2) S_mid volume ∧
        (∫ y in S_mid, (x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2) ≤
          (floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁)) ^ 2 := by
      intro i
      have hi := l2_tail_coord_le_src le_rfl P₁.choice.zero_le_cut htail1 i
      have hcomp := setIntegral_sq_comp_emb hτ_mp hτ_emb hτ_sub hi.1
      exact ⟨hcomp.1, hcomp.2.trans hi.2⟩
    have hint_rhs : ∀ i j : Fin A.n,
        IntegrableOn (fun y => max (Bij i j) 0 * ((x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2 +
          (x₁.raw.tubeExpr false A ξ₁ (τ y) j) ^ 2)) S_mid volume :=
      fun i j => ((hL2_i i).1.add (hL2_i j).1).const_mul _
    have htail_le_w1 : floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁) ≤ ‖w₁‖ := by
      have h1 : floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false (P₁.choice.tube false) ξ₁) ≤ ‖w₁‖ := by
        rw [P₁.srcReal.norm_rep w₁ ξ₁ hw₁]
        unfold mixedSourceNorm mixedAlongNorm
        refine le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
        exact Finset.single_le_sum (f := fun b' => floerTailNorm k (mixedEndWeight δ false b') P₁.choice.cut
            (x₁.raw.tubeExpr b' (P₁.choice.tube b') ξ₁))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ false)
      rwa [P₁.tube_eq] at h1
    calc (∫ y in S_mid, f3 y)
        ≤ ∫ y in S_mid, ∑ i : Fin A.n, ∑ j : Fin A.n,
            max (Bij i j) 0 * ((x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2 +
              (x₁.raw.tubeExpr false A ξ₁ (τ y) j) ^ 2) :=
          setIntegral_mono_ae_restrict hint_mid
            (integrable_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hint_rhs i j)
            (by filter_upwards [ae_restrict_mem hmeas_Smid] with y hy; exact hpt_mid y hy)
      _ = ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((∫ y in S_mid, (x₁.raw.tubeExpr false A ξ₁ (τ y) i) ^ 2) +
              (∫ y in S_mid, (x₁.raw.tubeExpr false A ξ₁ (τ y) j) ^ 2)) := by
          rw [integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum Finset.univ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_left, integral_add (hL2_i i).1 (hL2_i j).1]
      _ ≤ ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁)) ^ 2 +
              (floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (add_le_add (hL2_i i).2 (hL2_i j).2) (le_max_right _ _)
      _ = 2 * Bmax * (floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]; dsimp only [Bmax]; ring
      _ ≤ 2 * Bmax * ‖w₁‖ ^ 2 := by
          have hnn : 0 ≤ floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁) := ENNReal.toReal_nonneg
          have hsq : (floerTailNorm k 0 P₁.choice.cut (x₁.raw.tubeExpr false A ξ₁)) ^ 2 ≤ ‖w₁‖ ^ 2 := by
            nlinarith [htail_le_w1, hnn]
          exact mul_le_mul_of_nonneg_left hsq (by linarith)
  calc (∫ y in fundStrip, f3 y)
      ≤ ∫ y in S_hi ∪ (S_mid ∪ S_lo), f3 y :=
        setIntegral_mono_set (hint_hi.union (hint_mid.union hint_lo))
          (Eventually.of_forall hf3_nn) hfund_sub.eventuallyLE
    _ ≤ (∫ y in S_hi, f3 y) + (∫ y in S_mid ∪ S_lo, f3 y) :=
        setIntegral_union_le_of_nonneg hf3_nn hint_hi (hint_mid.union hint_lo)
    _ ≤ (∫ y in S_hi, f3 y) + ((∫ y in S_mid, f3 y) + (∫ y in S_lo, f3 y)) :=
        add_le_add_left (setIntegral_union_le_of_nonneg hf3_nn hint_mid hint_lo) _
    _ ≤ C_m1 * ‖w₁‖ ^ 2 + (2 * Bmax * ‖w₁‖ ^ 2 + 0) := by
        rw [hlo_zero]; exact add_le_add hhi_le (add_le_add_right hmid_le 0)
    _ = (C_m1 + 2 * Bmax) * ‖w₁‖ ^ 2 := by ring

set_option maxHeartbeats 2500000 in
private theorem glueW2_l2_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q) (C₂ : FloerCompactStabilization m₂) (P₂ : MixedWeightPiece m₂ true A C₂)
    {ε : ℝ} (hε : 0 < ε) (hdom : ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < ε → v ∈ A.dom t) :
    ∃ C_g2 : ℝ, 0 ≤ C_g2 ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L →
      max 8 (max (2 * (m₁.R : ℝ) + 4) (max (2 * (m₂.R : ℝ) + 4) (P₂.choice.cut + 2))) ≤ L →
      (∀ (t : FloerTime) (s : ℝ), L / 2 - 4 ≤ s →
        m₂.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (m₂.stage.map.u (t, s))‖ < ε / 2) →
      (∀ (t : FloerTime) (s : ℝ), |s| ≤ L / 2 + 2 →
        d.glued.stage.map.u (t, s) ∈ A.image t ∧ ‖A.log t (d.glued.stage.map.u (t, s))‖ < ε / 2) →
      ∀ (w₂ : P₂.W₀) (ξ₂ : FloerAlong m₂.stage.includeData.1.raw),
        P₂.srcRel w₂ ξ₂ →
        IntegrableOn (fun y => d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y))
          fundStrip volume →
        (∫ y in fundStrip, d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y)) ≤
          C_g2 * ‖w₂‖ ^ 2 := by
  let x₂ := m₂.stage.includeData.1
  obtain ⟨C_m2, hCm2_nn, hCm2⟩ := mixedSource_l2_bound m₂ true A C₂ P₂
  let K_tube : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ closedBall 0 (ε / 2)
  have hKt_comp : IsCompact K_tube := isCompact_Icc.prod (isCompact_closedBall 0 (ε / 2))
  have hKt_sub : K_tube ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩; rw [mem_closedBall_zero_iff] at hv; exact hdom _ _ (by linarith)
  choose Bij hBij using fun i j : Fin A.n =>
    hKt_comp.exists_bound_of_continuousOn
      ((continuousOn_tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j).mono hKt_sub)
  let Bmax : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨C_m2 + 2 * Bmax, by linarith, fun L d hd hL hIn2 hIn3 w₂ ξ₂ hw₂ hint3 => ?_⟩
  let x₃ := d.glued.stage.includeData.1
  have hL8 : 8 ≤ L := le_trans (le_max_left _ _) hL
  have hLm1 : 2 * (m₁.R : ℝ) + 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hLm2 : 2 * (m₂.R : ℝ) + 4 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hLcut : P₂.choice.cut + 2 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  set f3 : PlaneCoord → ℝ := fun y =>
    x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y)
  have hf3_nn : ∀ y, 0 ≤ f3 y := fun y => floerMetric_nonneg' x₃.raw _ _ _
  let S_lo : Set PlaneCoord := {y ∈ fundStrip | y 1 ≤ -1}
  let S_mid : Set PlaneCoord := {y ∈ fundStrip | -1 < y 1 ∧ y 1 < L / 2}
  let S_hi : Set PlaneCoord := {y ∈ fundStrip | L / 2 ≤ y 1}
  have hfund_sub : fundStrip ⊆ S_lo ∪ (S_mid ∪ S_hi) := fun y hy => by
    by_cases h1 : y 1 ≤ -1
    · exact Or.inl ⟨hy, h1⟩
    · by_cases h2 : L / 2 ≤ y 1
      · exact Or.inr (Or.inr ⟨hy, h2⟩)
      · exact Or.inr (Or.inl ⟨hy, not_le.1 h1, not_le.1 h2⟩)
  have hint_lo : IntegrableOn f3 S_lo volume := hint3.mono_set fun _ h => h.1
  have hint_mid : IntegrableOn f3 S_mid volume := hint3.mono_set fun _ h => h.1
  have hint_hi : IntegrableOn f3 S_hi volume := hint3.mono_set fun _ h => h.1
  have hhi_zero : (∫ y in S_hi, f3 y) = 0 := by
    have h0 : ∀ y ∈ S_hi, f3 y = 0 := fun y hy => by
      have h1 : glueW2Rep d A L ξ₂ y = 0 := by
        unfold glueW2Rep; rw [if_neg (by linarith [hy.2]), if_pos hy.2]
      simp [f3, h1, FloerCylinderInput.floerMetric]
    exact setIntegral_eq_zero_of_forall_eq_zero h0
  have hlo_le : (∫ y in S_lo, f3 y) ≤ C_m2 * ‖w₂‖ ^ 2 := by
    let f2 : PlaneCoord → ℝ := fun z =>
      x₂.raw.floerMetric (z 1) (floerPoint m₂.stage.map z) (ξ₂ z) (ξ₂ z)
    have hsh_eq : ∀ y ∈ S_lo, f3 y = f2 (y + !₂[0, L]) := fun y hy => by
      have h1 : y 1 ≤ -1 := hy.2
      have hrep : glueW2Rep d A L ξ₂ y = ξ₂ (y + !₂[0, L]) := by
        unfold glueW2Rep; rw [if_pos h1]
      have hu : floerPoint d.glued.stage.map y = floerPoint m₂.stage.map (y + !₂[0, L]) := by
        unfold floerPoint
        have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1]
      have hJ : x₃.raw.path.J (y 1) = x₂.raw.path.J ((y + !₂[0, L]) 1) := by
        have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [hy1]; exact (hd.2.2.2.2.1 (y 1) (by linarith)).2
      show x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y) = _
      unfold FloerCylinderInput.floerMetric
      rw [hJ, hu, hrep]; rfl
    have hmeas_Slo : MeasurableSet S_lo :=
      measurableSet_fundStrip.inter (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet
    have himg_sub : (fun y => y + !₂[0, L]) '' S_lo ⊆ fundStrip := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by simpa using hy.1.1, by simpa using hy.1.2⟩
    have hmp := measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)
    have hpre : (fun y : PlaneCoord => y + !₂[0, L]) ⁻¹' ((fun y => y + !₂[0, L]) '' S_lo) = S_lo :=
      Set.preimage_image_eq _ (add_left_injective _)
    calc (∫ y in S_lo, f3 y)
        = ∫ y in S_lo, f2 (y + !₂[0, L]) := setIntegral_congr_fun hmeas_Slo hsh_eq
      _ = ∫ z in (fun y => y + !₂[0, L]) '' S_lo, f2 z := by
          rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) f2, hpre]
      _ ≤ ∫ z in fundStrip, f2 z :=
          setIntegral_mono_set (hCm2 w₂ ξ₂ hw₂).1
            (Eventually.of_forall fun z => floerMetric_nonneg' x₂.raw _ _ _) himg_sub.eventuallyLE
      _ ≤ C_m2 * ‖w₂‖ ^ 2 := (hCm2 w₂ ξ₂ hw₂).2
  have hmid_le : (∫ y in S_mid, f3 y) ≤ 2 * Bmax * ‖w₂‖ ^ 2 := by
    have hmeas_Smid : MeasurableSet S_mid :=
      measurableSet_fundStrip.inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet)
    let τ : PlaneCoord → PlaneCoord := fun y => y + !₂[0, L]
    have hτ_mp : MeasurePreserving τ volume volume :=
      measurePreserving_add_right volume (!₂[0, L] : PlaneCoord)
    have hτ_emb : MeasurableEmbedding τ := measurableEmbedding_addRight _
    have hτ_sub : τ '' S_mid ⊆ endPeriod P₂.choice.cut := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨by simpa [τ] using hy.1.1, by simpa [τ] using hy.1.2, ?_⟩
      have : τ y 1 = y 1 + L := rfl
      linarith [hy.2.1]
    have hpt_mid : ∀ y ∈ S_mid, f3 y ≤ ∑ i : Fin A.n, ∑ j : Fin A.n,
        max (Bij i j) 0 * ((x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2 +
          (x₂.raw.tubeExpr true A ξ₂ (τ y) j) ^ 2) := by
      intro y hy
      have hJ_eq : x₃.raw.path.J (y 1) = x₂.raw.path.J (m₂.R : ℝ) := by
        by_cases hy0 : y 1 ≤ 0
        · change d.glued.stage.path.J (y 1) = _
          rw [(hd.2.2.2.2.1 (y 1) hy0).2]
          have h2 : (m₂.R : ℝ) ≤ y 1 + L := by linarith [hy.2.1]
          exact (m₂.stage.right _ h2).2.trans (m₂.stage.right _ le_rfl).2.symm
        · change d.glued.stage.path.J (y 1) = _
          rw [(hd.2.2.2.1 (y 1) (le_of_not_ge hy0)).2]
          have h1 : y 1 - L ≤ -(m₁.R : ℝ) := by linarith [hy.2.2]
          have hq : m₁.stage.path.minus = m₂.stage.path.plus := hm
          exact ((m₁.stage.left _ h1).2.trans hq).trans (m₂.stage.right _ le_rfl).2.symm
      have hy_abs : |y 1| ≤ L / 2 + 2 := abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      have hin3 := hIn3 (y 0 : FloerTime) (y 1) hy_abs
      have hlog_K : (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) ∈ K_tube :=
        ⟨⟨hy.1.1, hy.1.2.le⟩, by rw [mem_closedBall_zero_iff]; exact le_of_lt hin3.2⟩
      have hrep : glueW2Rep d A L ξ₂ y =
          tubeTransport A x₂.raw.liftMap x₃.raw.liftMap (gam2 L) L ξ₂ y := by
        unfold glueW2Rep; rw [if_neg (not_le.2 hy.2.1), if_neg (not_le.2 hy.2.2)]
      set v : Fin A.n → ℝ := x₂.raw.tubeExpr true A ξ₂ (τ y)
      have hv_eq : v = mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (x₂.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        have hτ0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        unfold v FloerCylinderInput.tubeExpr
        simp only [reflectAt, ↓reduceIte, τ, x₂]
        rw [hτ0]; rfl
      have hf3_exp : f3 y =
          ∑ i : Fin A.n, ∑ j : Fin A.n,
            tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
              (gam2 L (y 1) * v i) * (gam2 L (y 1) * v j) := by
        set v3 : Fin A.n → ℝ := A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)
        have hpt3 : floerPoint d.glued.stage.map y = A.exp (y 0 : FloerTime) v3 :=
          (A.exp_log _ _ hin3.1).2.symm
        have hvec3 : glueW2Rep d A L ξ₂ y =
            mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (y 0 : FloerTime)) v3 (gam2 L (y 1) • v) := by
          rw [hrep]; unfold tubeTransport; rw [← hv_eq, _root_.map_smul]; rfl
        have hm_eq : x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y)
              (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y) =
            x₂.raw.floerMetric (m₂.R : ℝ) (floerPoint d.glued.stage.map y)
              (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y) := by
          unfold FloerCylinderInput.floerMetric; rw [hJ_eq]; rfl
        change x₃.raw.floerMetric (y 1) (floerPoint d.glued.stage.map y)
            (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y) = _
        rw [hm_eq, hvec3, hpt3]
        simpa [Pi.smul_apply, smul_eq_mul] using
          floerMetric_tube_expand x₂.raw A (m₂.R : ℝ) (y 0, v3)
            (gam2 L (y 1) • v) (gam2 L (y 1) • v)
      rw [hf3_exp]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hB : |tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j
          (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| ≤ max (Bij i j) 0 :=
        (hBij i j _ hlog_K).trans (le_max_left _ _)
      have hg_sq : (gam2 L (y 1)) ^ 2 ≤ 1 := by
        have hgam := abs_gam2_le_one L (y 1)
        have hsq : (gam2 L (y 1)) ^ 2 = |gam2 L (y 1)| ^ 2 := (sq_abs _).symm
        rw [hsq]; nlinarith [abs_nonneg (gam2 L (y 1))]
      have h1 : tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
            (gam2 L (y 1) * v i) * (gam2 L (y 1) * v j) ≤
          max (Bij i j) 0 * ((gam2 L (y 1)) ^ 2 * (|v i| * |v j|)) := by
        have hle := le_abs_self (tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j
          (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y)) *
          (gam2 L (y 1) * v i) * (gam2 L (y 1) * v j))
        rw [abs_mul, abs_mul, abs_mul, abs_mul] at hle
        have hsq : |gam2 L (y 1)| * |gam2 L (y 1)| = (gam2 L (y 1)) ^ 2 := by rw [← sq, sq_abs]
        have heq : |tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| *
            (|gam2 L (y 1)| * |v i|) * (|gam2 L (y 1)| * |v j|) =
            |tubeMetricEntry x₂.raw A (m₂.R : ℝ) i j
            (y 0, A.log (y 0 : FloerTime) (floerPoint d.glued.stage.map y))| *
            ((gam2 L (y 1)) ^ 2 * (|v i| * |v j|)) := by rw [← hsq]; ring
        rw [heq] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hB (by positivity))
      have h2 : (gam2 L (y 1)) ^ 2 * (|v i| * |v j|) ≤ (v i) ^ 2 + (v j) ^ 2 := by
        have h2a : |v i| * |v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
          nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
        nlinarith [sq_nonneg (gam2 L (y 1)), mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
    have htail2 : IsFloerTail k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂) := by
      have h := (P₂.srcReal.rep_mem w₂ ξ₂ hw₂).2.2 true
      have ht : P₂.choice.tube true = A := P₂.tube_eq
      change IsFloerTail k 0 P₂.choice.cut (x₂.raw.tubeExpr true (P₂.choice.tube true) ξ₂) at h
      rwa [ht] at h
    have hL2_i : ∀ i : Fin A.n,
        IntegrableOn (fun y => (x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2) S_mid volume ∧
        (∫ y in S_mid, (x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2) ≤
          (floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂)) ^ 2 := by
      intro i
      have hi := l2_tail_coord_le_src le_rfl P₂.choice.zero_le_cut htail2 i
      have hcomp := setIntegral_sq_comp_emb hτ_mp hτ_emb hτ_sub hi.1
      exact ⟨hcomp.1, hcomp.2.trans hi.2⟩
    have hint_rhs : ∀ i j : Fin A.n,
        IntegrableOn (fun y => max (Bij i j) 0 * ((x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2 +
          (x₂.raw.tubeExpr true A ξ₂ (τ y) j) ^ 2)) S_mid volume :=
      fun i j => ((hL2_i i).1.add (hL2_i j).1).const_mul _
    have htail_le_w2 : floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂) ≤ ‖w₂‖ := by
      have h1 : floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true (P₂.choice.tube true) ξ₂) ≤ ‖w₂‖ := by
        rw [P₂.srcReal.norm_rep w₂ ξ₂ hw₂]
        unfold mixedSourceNorm mixedAlongNorm
        refine le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_
        exact Finset.single_le_sum (f := fun b' => floerTailNorm k (mixedEndWeight δ true b') P₂.choice.cut
            (x₂.raw.tubeExpr b' (P₂.choice.tube b') ξ₂))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ true)
      rwa [P₂.tube_eq] at h1
    calc (∫ y in S_mid, f3 y)
        ≤ ∫ y in S_mid, ∑ i : Fin A.n, ∑ j : Fin A.n,
            max (Bij i j) 0 * ((x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2 +
              (x₂.raw.tubeExpr true A ξ₂ (τ y) j) ^ 2) :=
          setIntegral_mono_ae_restrict hint_mid
            (integrable_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hint_rhs i j)
            (by filter_upwards [ae_restrict_mem hmeas_Smid] with y hy; exact hpt_mid y hy)
      _ = ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((∫ y in S_mid, (x₂.raw.tubeExpr true A ξ₂ (τ y) i) ^ 2) +
              (∫ y in S_mid, (x₂.raw.tubeExpr true A ξ₂ (τ y) j) ^ 2)) := by
          rw [integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum Finset.univ fun j _ => hint_rhs i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_left, integral_add (hL2_i i).1 (hL2_i j).1]
      _ ≤ ∑ i : Fin A.n, ∑ j : Fin A.n, max (Bij i j) 0 *
            ((floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂)) ^ 2 +
              (floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (add_le_add (hL2_i i).2 (hL2_i j).2) (le_max_right _ _)
      _ = 2 * Bmax * (floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂)) ^ 2 := by
          simp_rw [← two_mul, ← mul_assoc, ← Finset.sum_mul]; dsimp only [Bmax]; ring
      _ ≤ 2 * Bmax * ‖w₂‖ ^ 2 := by
          have hnn : 0 ≤ floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂) := ENNReal.toReal_nonneg
          have hsq : (floerTailNorm k 0 P₂.choice.cut (x₂.raw.tubeExpr true A ξ₂)) ^ 2 ≤ ‖w₂‖ ^ 2 := by
            nlinarith [htail_le_w2, hnn]
          exact mul_le_mul_of_nonneg_left hsq (by linarith)
  calc (∫ y in fundStrip, f3 y)
      ≤ ∫ y in S_lo ∪ (S_mid ∪ S_hi), f3 y :=
        setIntegral_mono_set (hint_lo.union (hint_mid.union hint_hi))
          (Eventually.of_forall hf3_nn) hfund_sub.eventuallyLE
    _ ≤ (∫ y in S_lo, f3 y) + (∫ y in S_mid ∪ S_hi, f3 y) :=
        setIntegral_union_le_of_nonneg hf3_nn hint_lo (hint_mid.union hint_hi)
    _ ≤ (∫ y in S_lo, f3 y) + ((∫ y in S_mid, f3 y) + (∫ y in S_hi, f3 y)) :=
        add_le_add_left (setIntegral_union_le_of_nonneg hf3_nn hint_mid hint_hi) _
    _ ≤ C_m2 * ‖w₂‖ ^ 2 + (2 * Bmax * ‖w₂‖ ^ 2 + 0) := by
        rw [hhi_zero]; exact add_le_add hlo_le (add_le_add_right hmid_le 0)
    _ = (C_m2 + 2 * Bmax) * ‖w₂‖ ^ 2 := by ring

/-- Bundled source gluing operators `GlueW₁`, `GlueW₂` with representative formulas and
`L`-uniform `L²` bound. -/
structure GluingSourceData
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) (A : FloerTube q) (L : ℝ)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂)
    (C_W : ℝ) where
  GlueW₁ : P₁.W₀ →L[ℝ] d.glued.W
  GlueW₂ : P₂.W₀ →L[ℝ] d.glued.W
  glueW1_rep : ∀ w₁ ξ₁, P₁.srcRel w₁ ξ₁ → d.glued.src.rel (GlueW₁ w₁) (glueW1Rep d A L ξ₁)
  glueW2_rep : ∀ w₂ ξ₂, P₂.srcRel w₂ ξ₂ → d.glued.src.rel (GlueW₂ w₂) (glueW2Rep d A L ξ₂)
  l2_bound : ∀ (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
    (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
    ∀ (a₁ : Aux C₁.n) (w₁ : P₁.W₀) (a₂ : Aux C₂.n) (w₂ : P₂.W₀),
      gluedL2NormSq d hL2 I (e.toLinearMap (a₁, a₂), GlueW₁ w₁ + GlueW₂ w₂) ≤
        C_W * (‖(a₁, w₁)‖ ^ 2 + ‖(a₂, w₂)‖ ^ 2)

/-- Existence of `GluingSourceData` with an `L`-uniform `L²` constant `C_W`. -/
theorem exists_gluingSourceData
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∃ L₀ : ℝ, 8 ≤ L₀ ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
      Nonempty (GluingSourceData d hL2 A L I P₁ P₂ C_W) := by
  obtain ⟨ε, hε, hdom, L_t, hLt8, hTube⟩ := exists_halfNeck_inTube m₁ m₂ A
  obtain ⟨C_g1, hCg1_nn, hCg1⟩ := glueW1_l2_bound m₁ m₂ hm A C₁ P₁ hε hdom
  obtain ⟨C_g2, hCg2_nn, hCg2⟩ := glueW2_l2_bound m₁ m₂ hm A C₂ P₂ hε hdom
  -- Bound `I.inner` on `Aux (C₁.n + C₂.n)`
  let n_sum := C₁.n + C₂.n
  let C_I : ℝ := ∑ i : Fin n_sum, ∑ j : Fin n_sum, |I.inner (Pi.single i 1) (Pi.single j 1)|
  have hI_bd : ∀ a : Aux n_sum, I.inner a a ≤ C_I * ‖a‖ ^ 2 := fun a => by
    have ha : a = ∑ i : Fin n_sum, a i • (Pi.single i 1 : Aux n_sum) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    simp only [map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i : Fin n_sum, ∑ j : Fin n_sum, a j * (a i * I.inner (Pi.single i 1) (Pi.single j 1))
        ≤ ∑ i : Fin n_sum, ∑ j : Fin n_sum,
            |I.inner (Pi.single i 1) (Pi.single j 1)| * ‖a‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hai : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
          have haj : |a j| ≤ ‖a‖ := norm_le_pi_norm a j
          have h1 : a j * (a i * I.inner (Pi.single i 1) (Pi.single j 1)) ≤
              |a j| * |a i| * |I.inner (Pi.single i 1) (Pi.single j 1)| := by
            have := le_abs_self (a j * (a i * I.inner (Pi.single i 1) (Pi.single j 1)))
            rw [abs_mul, abs_mul] at this; linarith
          have h2 : |a j| * |a i| ≤ ‖a‖ ^ 2 := by nlinarith [abs_nonneg (a i), abs_nonneg (a j)]
          nlinarith [abs_nonneg (I.inner (Pi.single i 1) (Pi.single j 1))]
      _ = C_I * ‖a‖ ^ 2 := by simp_rw [← Finset.sum_mul]; rfl
  let C_W : ℝ := C_I + 2 * C_g1 + 2 * C_g2 + 1
  let L₀ : ℝ := max L_t (max (2 * (m₁.R : ℝ) + 4) (max (2 * (m₂.R : ℝ) + 4)
    (max (P₁.choice.cut + 2) (P₂.choice.cut + 2))))
  refine ⟨C_W, by positivity, L₀, le_trans hLt8 (le_max_left _ _), fun L d hd hL2 hL => ?_⟩
  have hL_t : L_t ≤ L := le_trans (le_max_left _ _) hL
  have hL8 : 8 ≤ L := le_trans hLt8 hL_t
  obtain ⟨hIn1, hIn2, hIn3⟩ := hTube L d hd hL_t
  obtain ⟨GlueW₁, hGW1⟩ := exists_glueW1_clm m₁ m₂ A C₁ P₁ L d hd hL8 (fun t s hs => (hIn1 t s hs).1)
    (fun t s hs => (hIn3 t s hs).1)
  obtain ⟨GlueW₂, hGW2⟩ := exists_glueW2_clm m₁ m₂ A C₂ P₂ L d hd hL8 (fun t s hs => (hIn2 t s hs).1)
    (fun t s hs => (hIn3 t s hs).1)
  refine ⟨⟨GlueW₁, GlueW₂, hGW1, hGW2, fun e he a₁ w₁ a₂ w₂ => ?_⟩⟩
  unfold gluedL2NormSq gluedL2Inner
  obtain ⟨ξ₁, hξ₁⟩ := P₁.srcReal.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := P₂.srcReal.exists_rep w₂
  have hg1 := hGW1 w₁ ξ₁ hξ₁
  have hg2 := hGW2 w₂ ξ₂ hξ₂
  have hgsum := d.glued.src.isRealization.rel_add _ _ _ _ hg1 hg2
  have hl2_sum := d.inner_l2 _ _ _ _ (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top)
    hgsum hgsum
  have hl2_1 := d.inner_l2 _ _ _ _ (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top) hg1 hg1
  have hl2_2 := d.inner_l2 _ _ _ _ (hL2.symm ▸ Submodule.mem_top) (hL2.symm ▸ Submodule.mem_top) hg2 hg2
  have h1_bd := hCg1 L d hd (by
    refine max_le hL8 (max_le ?_ (max_le ?_ ?_))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hL)))) hIn1 hIn3 w₁ ξ₁ hξ₁ hl2_1.1
  have h2_bd := hCg2 L d hd (by
    refine max_le hL8 (max_le ?_ (max_le ?_ ?_))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hL)))) hIn2 hIn3 w₂ ξ₂ hξ₂ hl2_2.1
  have hW_bd : d.inner ⟨GlueW₁ w₁ + GlueW₂ w₂, hL2.symm ▸ Submodule.mem_top⟩
      ⟨GlueW₁ w₁ + GlueW₂ w₂, hL2.symm ▸ Submodule.mem_top⟩ ≤
      2 * C_g1 * ‖w₁‖ ^ 2 + 2 * C_g2 * ‖w₂‖ ^ 2 := by
    rw [hl2_sum.2]
    calc (∫ y in fundStrip, d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) ((glueW1Rep d A L ξ₁ + glueW2Rep d A L ξ₂) y)
            ((glueW1Rep d A L ξ₁ + glueW2Rep d A L ξ₂) y))
        ≤ ∫ y in fundStrip, (2 * d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y) +
            2 * d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y)) :=
          setIntegral_mono_ae_restrict hl2_sum.1 ((hl2_1.1.const_mul 2).add (hl2_2.1.const_mul 2))
            (Eventually.of_forall fun y => floerMetric_add_sq_le _ _ _ _ _)
      _ = 2 * (∫ y in fundStrip, d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW1Rep d A L ξ₁ y) (glueW1Rep d A L ξ₁ y)) +
          2 * (∫ y in fundStrip, d.glued.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint d.glued.stage.map y) (glueW2Rep d A L ξ₂ y) (glueW2Rep d A L ξ₂ y)) := by
          dsimp only [fundStrip]
          rw [integral_add (hl2_1.1.const_mul 2) (hl2_2.1.const_mul 2),
            integral_mul_left, integral_mul_left]
      _ ≤ 2 * (C_g1 * ‖w₁‖ ^ 2) + 2 * (C_g2 * ‖w₂‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_bd (by norm_num))
            (mul_le_mul_of_nonneg_left h2_bd (by norm_num))
      _ = 2 * C_g1 * ‖w₁‖ ^ 2 + 2 * C_g2 * ‖w₂‖ ^ 2 := by ring
  have he_norm : ‖e.toLinearMap (a₁, a₂)‖ ^ 2 ≤ ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
    have hle : ‖e.toLinearMap (a₁, a₂)‖ ≤ max ‖a₁‖ ‖a₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg a₁) (le_max_left _ _))]
      intro i; rw [he a₁ a₂ i]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.addCases_left]
        exact (norm_le_pi_norm a₁ j).trans (le_max_left _ _)
      · simp only [Fin.addCases_right]
        exact (norm_le_pi_norm a₂ j).trans (le_max_right _ _)
    have hsq : ‖e.toLinearMap (a₁, a₂)‖ ^ 2 ≤ (max ‖a₁‖ ‖a₂‖) ^ 2 := by
      nlinarith [norm_nonneg (e.toLinearMap (a₁, a₂))]
    have hmax : (max ‖a₁‖ ‖a₂‖) ^ 2 ≤ ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
      rcases le_total ‖a₁‖ ‖a₂‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖a₁‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖a₂‖]
    exact hsq.trans hmax
  have ha1 : ‖a₁‖ ^ 2 ≤ ‖(a₁, w₁)‖ ^ 2 := by nlinarith [norm_fst_le (a₁, w₁), norm_nonneg a₁]
  have hw1 : ‖w₁‖ ^ 2 ≤ ‖(a₁, w₁)‖ ^ 2 := by nlinarith [norm_snd_le (a₁, w₁), norm_nonneg w₁]
  have ha2 : ‖a₂‖ ^ 2 ≤ ‖(a₂, w₂)‖ ^ 2 := by nlinarith [norm_fst_le (a₂, w₂), norm_nonneg a₂]
  have hw2 : ‖w₂‖ ^ 2 ≤ ‖(a₂, w₂)‖ ^ 2 := by nlinarith [norm_snd_le (a₂, w₂), norm_nonneg w₂]
  have hCI_nn : 0 ≤ C_I := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc I.inner (e.toLinearMap (a₁, a₂)) (e.toLinearMap (a₁, a₂)) +
        d.inner ⟨GlueW₁ w₁ + GlueW₂ w₂, hL2.symm ▸ Submodule.mem_top⟩
          ⟨GlueW₁ w₁ + GlueW₂ w₂, hL2.symm ▸ Submodule.mem_top⟩
      ≤ C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) + (2 * C_g1 * ‖w₁‖ ^ 2 + 2 * C_g2 * ‖w₂‖ ^ 2) :=
        add_le_add ((hI_bd _).trans (mul_le_mul_of_nonneg_left he_norm hCI_nn)) hW_bd
    _ ≤ C_I * (‖(a₁, w₁)‖ ^ 2 + ‖(a₂, w₂)‖ ^ 2) +
        (2 * C_g1 * ‖(a₁, w₁)‖ ^ 2 + 2 * C_g2 * ‖(a₂, w₂)‖ ^ 2) := by
        nlinarith
    _ ≤ C_W * (‖(a₁, w₁)‖ ^ 2 + ‖(a₂, w₂)‖ ^ 2) := by
        dsimp only [C_W]; nlinarith [sq_nonneg ‖(a₁, w₁)‖, sq_nonneg ‖(a₂, w₂)‖]

end UniformL2Bound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
