import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner

/-!
# Section Gluing Operator (`StabHom.RightInvGlueSec`)

Constructs the half-neck tube containment bundle `HalfNeckTubeProp` and the bounded linear
section-gluing map `glueSec : m₁.W × m₂.W →L[ℝ] d.glued.W` using half-neck cutoffs
`floerCut (s + L / 2)` and `floerCut (-s + L / 2)` together with `tubeTransport`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet_change four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   chartWeakDerivWord_comp_add_right isChartSobolev_comp_add_right isChartSobolevVec_smul_smooth
   exists_tube_ball exists_end_log_small)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-! ### 1. Half-neck tube containment and constant `(H, J)` -/

section HalfNeck

/-- Bundle of tube containment and constant `(H, J)` properties on the half-neck `|y 1| ≤ L / 2 + 2`. -/
structure HalfNeckTubeProp (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ : ℝ) : Prop where
  u1_in : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
    m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
    ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤ ρ / 2
  u2_in : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
    m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
    ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ ρ / 2
  uL_in : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
    d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
    ‖A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1))‖ ≤ ρ / 2
  HJ1 : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
    m₁.stage.path.H (s - L) = q.H ∧ m₁.stage.path.J (s - L) = m₁.stage.path.minus
  HJ2 : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
    m₂.stage.path.H (s + L) = q.H ∧ m₂.stage.path.J (s + L) = m₁.stage.path.minus
  HJL : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
    d.glued.stage.path.H s = q.H ∧ d.glued.stage.path.J s = m₁.stage.path.minus

theorem exists_half_neck_inTube
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hmatch : m₁.stage.path.matches m₂.stage.path) (A : FloerTube q) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t) ∧
    ∃ L_half : ℝ, 10 ≤ L_half ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_half ≤ L → HalfNeckTubeProp d A L ρ := by
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_ball A
  obtain ⟨N₁, -, hN₁⟩ := exists_end_log_small m₁.stage.map false A hρ_pos
  obtain ⟨N₂, -, hN₂⟩ := exists_end_log_small m₂.stage.map true A hρ_pos
  let M : ℝ := max (max (m₁.R : ℝ) (m₂.R : ℝ)) (max N₁ N₂)
  let L_half : ℝ := max 10 (2 * (M + 3))
  refine ⟨ρ, hρ_pos, hρ_dom, L_half, le_max_left _ _, fun L d hd hL => ?_⟩
  have hL_M : 2 * (M + 3) ≤ L := (le_max_right _ _).trans hL
  have hR1 : (m₁.R : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : (m₂.R : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hN1M : N₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hN2M : N₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hu1 : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤ ρ / 2 := by
    intro y hy
    have hhi : y 1 ≤ L / 2 + 2 := (abs_le.1 hy).2
    have hr : N₁ ≤ L - y 1 := by linarith
    have h := hN₁ (y 0 : FloerTime) (L - y 1) hr
    have heq : -(L - y 1) = y 1 - L := by ring
    simpa only [Bool.false_eq_true, ↓reduceIte, heq] using h
  have hu2 : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ ρ / 2 := by
    intro y hy
    have hlo : -(L / 2 + 2) ≤ y 1 := (abs_le.1 hy).1
    have hr : N₂ ≤ y 1 + L := by linarith
    simpa only [↓reduceIte] using hN₂ (y 0 : FloerTime) (y 1 + L) hr
  have huL : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 2 →
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1))‖ ≤ ρ / 2 := by
    intro y hy
    by_cases h1 : 1 ≤ y 1
    · rw [hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h1]
      exact hu1 y hy
    · by_cases h2 : y 1 ≤ -1
      · rw [hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h2]
        exact hu2 y hy
      · have habs : |y 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have hmid := (hd.2.2.2.2.2.2.2 (y 0 : FloerTime) (y 1) habs).2.2
        rw [hmid]
        let a : ℝ := floerStep (y 1)
        have ha0 : 0 ≤ a := floerStep_nonneg (y 1)
        have ha1 : a ≤ 1 := floerStep_le_one (y 1)
        let v : Fin A.n → ℝ :=
          a • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
          (1 - a) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))
        have hv_norm : ‖v‖ ≤ ρ / 2 := by
          calc
            ‖v‖ ≤ ‖a • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
                  ‖(1 - a) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ :=
                norm_add_le _ _
            _ = a * ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
                (1 - a) * ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg (by linarith)]
            _ ≤ a * (ρ / 2) + (1 - a) * (ρ / 2) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hu1 y hy).2 ha0)
                    (mul_le_mul_of_nonneg_left (hu2 y hy).2 (by linarith))
            _ = ρ / 2 := by ring
        have hv_dom : v ∈ A.dom (y 0 : FloerTime) := hρ_dom _ v (by linarith)
        have hle := A.log_exp (y 0 : FloerTime) v hv_dom
        exact ⟨hle.1, by rw [hle.2]; exact hv_norm⟩
  have hHJ1 : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
      m₁.stage.path.H (s - L) = q.H ∧ m₁.stage.path.J (s - L) = m₁.stage.path.minus := by
    intro s hs
    have hhi : s ≤ L / 2 + 2 := (abs_le.1 hs).2
    exact m₁.stage.left (s - L) (by linarith)
  have hHJ2 : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
      m₂.stage.path.H (s + L) = q.H ∧ m₂.stage.path.J (s + L) = m₁.stage.path.minus := by
    intro s hs
    have hlo : -(L / 2 + 2) ≤ s := (abs_le.1 hs).1
    have h := m₂.stage.right (s + L) (by linarith)
    exact ⟨h.1, h.2.trans hmatch.symm⟩
  have hHJL : ∀ s : ℝ, |s| ≤ L / 2 + 2 →
      d.glued.stage.path.H s = q.H ∧ d.glued.stage.path.J s = m₁.stage.path.minus := by
    intro s hs
    by_cases hs0 : 0 ≤ s
    · have h := hd.2.2.2.1 s hs0
      rw [h.1, h.2]
      exact hHJ1 s hs
    · have h := hd.2.2.2.2.1 s (le_of_not_ge hs0)
      rw [h.1, h.2]
      exact hHJ2 s hs
  exact ⟨hu1, hu2, huL, hHJ1, hHJ2, hHJL⟩

end HalfNeck

/-! ### 2. Local Sobolev, tail, and T2 helpers -/

section Helpers

private def t2OfNormed (E : Type*) [NormedAddCommGroup E] : T2Space E :=
  ⟨fun a b hab => by
    have hd_pos : 0 < dist a b := dist_pos.2 hab
    exact ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun u ha hb => by
        have h1 := Metric.mem_ball.1 ha
        have h2 := Metric.mem_ball.1 hb
        have h3 := dist_triangle a u b
        rw [dist_comm a u] at h3; linarith⟩⟩

private theorem isFloerTail_shift_any {n m : ℕ} {δ N M c : ℝ} (hNM : N ≤ M + c)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ M (fun y => f (y + !₂[0, c])) := by
  obtain ⟨G, hG, hlt⟩ := hf
  let v : PlaneCoord := !₂[0, c]
  have him : (fun y : PlaneCoord => y + v) '' endStrip M = endStrip (M + c) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      change M + c < (y + v) 1
      rw [h1]; linarith [show M < y 1 from hy]
    · intro hx
      refine ⟨x - v, ?_, sub_add_cancel x v⟩
      have h1 : (x - v) 1 = x 1 - c := by simp [v]
      change M < (x - v) 1
      rw [h1]; linarith [show M + c < x 1 from hx]
  have hsub_strip : endStrip (M + c) ⊆ endStrip N := fun x hx => by
    change N < x 1; linarith [show M + c < x 1 from hx]
  have hO_Mc : IsOpen (endStrip (M + c)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hO_N : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hres_strip : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endStrip M)) (volume.restrict (endStrip (M + c))) := by
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endStrip (M + c) = endStrip M := by
      rw [← him]; exact Set.preimage_image_eq _ (add_left_injective v)
    have := hmp.restrict_preimage_emb hme (endStrip (M + c))
    rwa [hpre] at this
  refine ⟨fun i ab y => G i ab (y + v), fun i ab hab => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hw_sub : chartWeakDerivMulti (endStrip (M + c)) ab (fun y => f y i) (G i ab) :=
        word_restrict hO_Mc hO_N hsub_strip _ _ _ (hG i ab hab).1
      rw [← him] at hw_sub
      exact chartWeakDerivWord_comp_add_right _ hw_sub
    · intro y
      dsimp only
      have hcomm : y + planeDir 0 + v = (y + v) + planeDir 0 := by abel
      rw [hcomm]
      exact (hG i ab hab).2.1 (y + v)
    · exact ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)).comp_quasiMeasurePreserving
        hres_strip.quasiMeasurePreserving
  · have hpre_per : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (M + c) = endPeriod M := by
      ext y
      have hv0 : v 0 = 0 := by simp [v]
      have hv1 : v 1 = c := by simp [v]
      simp only [Set.mem_preimage, endPeriod, Set.mem_setOf_eq, PiLp.add_apply, hv0, hv1, add_zero]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
    have hres_per : MeasurePreserving (fun y : PlaneCoord => y + v)
        (volume.restrict (endPeriod M)) (volume.restrict (endPeriod (M + c))) := by
      have := hmp.restrict_preimage_emb hme (endPeriod (M + c))
      rwa [hpre_per] at this
    have hsub_per : endPeriod (M + c) ⊆ endPeriod N := fun x hx =>
      ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
    have hfin_each : ∀ i ab, ab ∈ chartMultiIndices m →
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      intro i ab hab
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hlt
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hexp_eq : ∀ y : PlaneCoord,
        ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)) =
          ENNReal.ofReal (Real.exp (-(2 * δ * c))) *
            ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1)) := by
      intro y
      have hv1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [hv1]
      have hadd : -(2 * δ * c) + 2 * δ * (y 1 + c) = 2 * δ * y 1 := by ring
      calc (G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)
          = (G i ab (y + v)) ^ 2 * (Real.exp (-(2 * δ * c)) * Real.exp (2 * δ * (y 1 + c))) := by
            rw [← Real.exp_add, hadd]
        _ = Real.exp (-(2 * δ * c)) * ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y 1 + c))) := by ring
    simp_rw [hexp_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hch : (∫⁻ y in endPeriod M, ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1))) =
        ∫⁻ x in endPeriod (M + c), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) :=
      hres_per.lintegral_comp_emb hme
        (fun x => ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
    rw [hch]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab))

private theorem isFloerTail_zero_on_strip {n m : ℕ} {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : ∀ y : PlaneCoord, N < y 1 → f y = 0) :
    IsFloerTail m δ N f := by
  obtain ⟨G, hG, hlt⟩ := FloerEndMap.Topo.tail_zero m δ N n ENNReal.zero_lt_top
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
  refine (chartWeakDerivWord_congr (endStrip N) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
  exact congrFun (hf y hy) i

private theorem isChartSobolev_zero_on {U : Set PlaneCoord} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] fun _ => (0 : ℝ)) :
    IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin 1) U m 0
  refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ hf _).2 (hG ab hab).1, (hG ab hab).2⟩⟩

private theorem transport_local_sobolev {p₁ q₁ p₂ q₂ : FloerEnd T}
    (m_from : FloerModelledDatum T p₁ q₁ k δ) (m_to : FloerModelledDatum T p₂ q₂ k δ)
    (A : FloerTube q)
    (shift : PlaneCoord) (hshift0 : shift 0 = 0)
    {U_to : Set PlaneCoord} (hU_to : IsOpen U_to)
    (hin_to : ∀ z ∈ U_to, m_to.stage.map.outward true z ∈ A.image (z 0 : FloerTime))
    (hin_from : ∀ z ∈ U_to,
      m_from.stage.map.outward true (z + shift) ∈ A.image (z 0 : FloerTime))
    {a : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : FloerAlong m_from.stage.includeData.1.raw} (hf : m_from.stage.includeData.1.raw.IsLocalSobolev k f)
    (P : FloerPatch m_to.stage.includeData.1.raw) {z₀ : PlaneCoord} (hzP : z₀ ∈ closure P.region) (hzU : z₀ ∈ U_to) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z₀ ∈ V ∧
      IsChartSobolevVec V k 2 (P.expr (fun z =>
        a z • tubeTransport A (z 0 : FloerTime)
          (m_from.stage.map.outward true (z + shift))
          (m_to.stage.map.outward true z)
          (f (z + shift)))) := by
  have h4k : 4 ≤ k := by
    have hk : 4 ≤ k - 1 := four_le_pred_order m_to.stage.includeData.1
    omega
  have hsrc_open : IsOpen ((m_to.stage.map.outward true) ⁻¹'
      (extChartAt m_to.stage.includeData.1.raw.target.I P.base).source) :=
    (isOpen_extChartAt_source (I := m_to.stage.includeData.1.raw.target.I) P.base).preimage
      (Tube.outward_cont m_to.stage.map true)
  obtain ⟨r_loc, hr_loc, hball_loc⟩ := Metric.isOpen_iff.1 hsrc_open z₀ (P.inPatch hzP)
  let P_loc : FloerPatch m_to.stage.includeData.1.raw :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := ball z₀ (r_loc / 2)
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall z₀ (r_loc / 2)).of_isClosed_subset
        isClosed_closure closure_ball_subset_closedBall
      inPatch := fun y hy => hball_loc ((closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (by linarith))) hy) }
  let U_from : Set PlaneCoord := (fun z => z + shift) '' U_to
  have hU_from : IsOpen U_from := (Homeomorph.addRight shift).isOpenMap _ hU_to
  have hin_from' : ∀ y ∈ U_from, m_from.stage.map.outward true y ∈ A.image (y 0 : FloerTime) := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have h0 : (z + shift) 0 = z 0 := by simp [hshift0]
    rw [h0]
    exact hin_from z hz
  obtain ⟨V₁, hV₁_open, hzV₁, hV₁_sub, hV₁_sob⟩ :=
    tubeCoord_local_sobolev (x := m_from.stage.includeData.1) A h4k le_rfl hU_from hin_from' hf
      (Set.mem_image_of_mem _ hzU)
  let V₂ : Set PlaneCoord := (fun z => z + shift) ⁻¹' V₁
  have hV₂_open : IsOpen V₂ := hV₁_open.preimage (continuous_id.add continuous_const)
  have hzV₂ : z₀ ∈ V₂ := hzV₁
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.1 (hV₂_open.inter hU_to) z₀ ⟨hzV₂, hzU⟩
  let B : Set PlaneCoord := ball z₀ (ρ / 2)
  have hB_open : IsOpen B := isOpen_ball
  have hB_comp : IsCompact (closure B) :=
    (isCompact_closedBall z₀ (ρ / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hB_sub : B ⊆ V₂ ∩ U_to := (ball_subset_ball (by linarith)).trans hball_sub
  have hshift_B : (fun z => z + shift) '' B ⊆ V₁ := by
    rintro _ ⟨z, hz, rfl⟩; exact (hB_sub hz).1
  have hcoord_B : IsChartSobolevVec B k 2 (fun z =>
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift))) := by
    intro i
    obtain ⟨G, hG⟩ := hV₁_sob i
    have hO_im : IsOpen ((fun z => z + shift) '' B) := (Homeomorph.addRight shift).isOpenMap _ hB_open
    have hsob_im : IsChartSobolev ((fun z => z + shift) '' B) k 2 (fun y =>
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m_from.stage.map.outward true y) (f y) i) :=
      ⟨G, fun ab hab => ⟨word_restrict hO_im hV₁_open hshift_B _ _ _ (hG ab hab).1,
        (hG ab hab).2.mono_measure (Measure.restrict_mono hshift_B le_rfl)⟩⟩
    have hsh := isChartSobolev_comp_add_right hsob_im
    have heq_fn : (fun z => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((z + shift) 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift)) i) =
        (fun z => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift)) i) := by
      funext z
      have h0 : (z + shift) 0 = z 0 := by simp [hshift0]
      rw [h0]
    rwa [heq_fn] at hsh
  have hsmul_B : IsChartSobolevVec B k 2 (fun z =>
      a z • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift))) :=
    isChartSobolevVec_smul_smooth hB_open hB_comp ha hcoord_B
  obtain ⟨V, hV_open, hzV, _, hV_sob⟩ :=
    tubeExp_local_sobolev (x := m_to.stage.includeData.1) A h4k le_rfl hB_open
      (fun z hz => hin_to z (hB_sub hz).2) hsmul_B P_loc (mem_ball_self (by positivity)) (mem_ball_self (by positivity))
  refine ⟨V, hV_open, hzV, fun i => ?_⟩
  have hP_eq : P_loc.expr (fun z => mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z 0 : FloerTime))
      (A.log (z 0 : FloerTime) (m_to.stage.map.outward true z))
      (a z • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift)))) =
      P.expr (fun z => a z • tubeTransport A (z 0 : FloerTime)
        (m_from.stage.map.outward true (z + shift))
        (m_to.stage.map.outward true z) (f (z + shift))) := by
    funext z
    simp only [FloerPatch.expr, P_loc, tubeTransport, _root_.map_smul, ContinuousLinearMap.comp_apply]
    rfl
  rw [← hP_eq]
  exact hV_sob i

end Helpers

/-! ### 3. Section gluing operator `glueSec : m₁.W × m₂.W →L[ℝ] d.glued.W` -/

section GlueSec

/-- Left half of the glued section using `floerCut (s + L / 2)` and `tubeTransport`. -/
def glueSecLeft (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ₁ : FloerAlong m₁.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  floerCut (y 1 + L / 2) •
    if 1 ≤ y 1 then ξ₁ (y + !₂[0, -L])
    else if -(L / 2 + 1) ≤ y 1 then
      tubeTransport A (y 0 : FloerTime)
        (m₁.stage.map.outward true (y + !₂[0, -L]))
        (d.glued.stage.map.outward true y)
        (ξ₁ (y + !₂[0, -L]))
    else 0

/-- Right half of the glued section using `floerCut (-s + L / 2)` and `tubeTransport`. -/
def glueSecRight (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ₂ : FloerAlong m₂.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  floerCut (-(y 1) + L / 2) •
    if y 1 ≤ -1 then ξ₂ (y + !₂[0, L])
    else if y 1 ≤ L / 2 + 1 then
      tubeTransport A (y 0 : FloerTime)
        (m₂.stage.map.outward true (y + !₂[0, L]))
        (d.glued.stage.map.outward true y)
        (ξ₂ (y + !₂[0, L]))
    else 0

/-- Representative of the glued section `glueSec (w₁, w₂)`. -/
def glueSecRep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (ξ₁ : FloerAlong m₁.stage.includeData.1.raw)
    (ξ₂ : FloerAlong m₂.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  glueSecLeft d A L ξ₁ y + glueSecRight d A L ξ₂ y

theorem glueSecLeft_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ : ℝ)
    (hd : d.IsPregluing A L) (hL10 : 10 ≤ L) (htube : HalfNeckTubeProp d A L ρ)
    {ξ₁ : FloerAlong m₁.stage.includeData.1.raw} (hξ₁ : ξ₁ ∈ m₁.src.choice.sourceCarrier) :
    glueSecLeft d A L ξ₁ ∈ d.glued.src.choice.sourceCarrier := by
  let cg_cut : ℝ := max (max (L / 2 + 2) (m₁.src.choice.cut + L)) (max d.glued.src.choice.cut (m₂.src.choice.cut + L))
  have hcg_nonneg : 0 ≤ cg_cut :=
    le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  let tubeGlued : ∀ b : Bool, FloerTube (floerOrbitAt d.glued.stage.includeData.1.raw.p d.glued.stage.includeData.1.raw.q b) :=
    fun b => match b with
    | true => m₁.src.choice.tube true
    | false => m₂.src.choice.tube false
  have hcut_inTube : ∀ b : Bool, d.glued.stage.map.inTube b (tubeGlued b) cg_cut := by
    intro b
    cases b with
    | true =>
      intro y hy
      have hs1 : 1 ≤ y 1 := by
        have : L / 2 + 2 ≤ cg_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hs_m1 : m₁.src.choice.cut ≤ (y + !₂[0, -L]) 1 := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have : m₁.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
      change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ (m₁.src.choice.tube true).image (y 0 : FloerTime)
      rw [hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hs1, ← h0, ← h1]
      exact m₁.src.choice.inTube true (y + !₂[0, -L]) hs_m1
    | false =>
      intro y hy
      have hs1 : -(y 1) ≤ -1 := by
        have : L / 2 + 2 ≤ cg_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hs_m2 : m₂.src.choice.cut ≤ (y + !₂[0, -L]) 1 := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have : m₂.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      have h1 : -((y + !₂[0, -L]) 1) = -(y 1) + L := by simp; ring
      change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) ∈ (m₂.src.choice.tube false).image (y 0 : FloerTime)
      rw [hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (-(y 1)) hs1, ← h0, ← h1]
      exact m₂.src.choice.inTube false (y + !₂[0, -L]) hs_m2
  obtain ⟨cg, hcg_cut, hcg_tube⟩ :=
    mkAdaptedNormChoice d.glued.stage.includeData.1 cg_cut hcg_nonneg tubeGlued hcut_inTube
  have hmem_cg : glueSecLeft d A L ξ₁ ∈ cg.sourceCarrier := by
    refine ⟨?_, ?_, ?_⟩
    · -- Periodic a.e.
      have hsh := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hξ₁.1
      filter_upwards [hsh] with y hy
      have hy0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
        have h : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
        rw [h, AddCircle.coe_add, AddCircle.coe_period, add_zero]
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hcomm : y + planeDir 0 + !₂[0, -L] = (y + !₂[0, -L]) + planeDir 0 := by abel
      have hm1 : m₁.stage.map.outward true (y + planeDir 0 + !₂[0, -L]) =
          m₁.stage.map.outward true (y + !₂[0, -L]) := by
        change m₁.stage.map.u (((y + planeDir 0 + !₂[0, -L]) 0 : FloerTime), (y + planeDir 0 + !₂[0, -L]) 1) =
          m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
        have h0a : (y + planeDir 0 + !₂[0, -L]) 0 = (y + !₂[0, -L]) 0 + 1 := by simp [planeDir]
        have h1a : (y + planeDir 0 + !₂[0, -L]) 1 = (y + !₂[0, -L]) 1 := by simp [planeDir]
        rw [h0a, AddCircle.coe_add, AddCircle.coe_period, add_zero, h1a]
      have hmg : d.glued.stage.map.outward true (y + planeDir 0) = d.glued.stage.map.outward true y := by
        change d.glued.stage.map.u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
          d.glued.stage.map.u ((y 0 : FloerTime), y 1)
        rw [hy0, hy1]
      unfold glueSecLeft
      rw [hy1, hy0, hcomm, hy, ← hcomm, hm1, hmg]
    · -- Local Sobolev `k`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hgt : 1 < y₀ 1
      · -- Shifted patch region `y 1 > 1`
        let v : PlaneCoord := !₂[0, -L]
        have hU1_open : IsOpen {y : PlaneCoord | (1 : ℝ) < y 1} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        have hsrc_open : IsOpen ((d.glued.stage.map.outward true) ⁻¹'
            (extChartAt d.glued.stage.includeData.1.raw.target.I P.base).source) :=
          (isOpen_extChartAt_source (I := d.glued.stage.includeData.1.raw.target.I) P.base).preimage
            (Tube.outward_cont d.glued.stage.map true)
        obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 (hU1_open.inter hsrc_open) y₀ ⟨hgt, P.inPatch hy₀⟩
        let P₁ : FloerPatch m₁.stage.includeData.1.raw :=
          { base := P.base
            dim := P.dim
            frame := P.frame
            region := ball (y₀ + v) (ρ₀ / 2)
            isOpen_region := isOpen_ball
            isCompact_closure := (isCompact_closedBall _ _).of_isClosed_subset
              isClosed_closure closure_ball_subset_closedBall
            inPatch := fun z hz => by
              have hzm : z - v ∈ ball y₀ ρ₀ := by
                have h1 : z ∈ closedBall (y₀ + v) (ρ₀ / 2) := closure_ball_subset_closedBall hz
                rw [mem_ball, dist_eq_norm]
                rw [mem_closedBall, dist_eq_norm] at h1
                have heq : z - v - y₀ = z - (y₀ + v) := by abel
                rw [heq]; linarith
              have hgt1 : (1 : ℝ) < (z - v) 1 := (hball₀ hzm).1
              have hmap : m₁.stage.map.outward true z = d.glued.stage.map.outward true (z - v) := by
                have h0 : (z - v) 0 = z 0 := by simp [v]
                have h1 : (z - v) 1 - L = z 1 := by simp [v]
                change m₁.stage.map.u ((z 0 : FloerTime), z 1) =
                  d.glued.stage.map.u (((z - v) 0 : FloerTime), (z - v) 1)
                rw [hd.2.2.2.2.2.1 _ _ (le_of_lt hgt1), h0, h1]
              change m₁.stage.map.outward true z ∈
                (extChartAt d.glued.stage.includeData.1.raw.target.I P.base).source
              rw [hmap]
              exact (hball₀ hzm).2 }
        have hsob₁ : IsChartSobolevVec (ball y₀ (ρ₀ / 2)) k 2 (fun y => P₁.expr ξ₁ (y + v)) := by
          intro j
          have him : (fun y : PlaneCoord => y + v) '' ball y₀ (ρ₀ / 2) = ball (y₀ + v) (ρ₀ / 2) := by
            ext z; simp [mem_ball, dist_eq_norm]
          have hsob_im : IsChartSobolev ((fun y : PlaneCoord => y + v) '' ball y₀ (ρ₀ / 2)) k 2
              (fun z => P₁.expr ξ₁ z j) := by
            rw [him]; exact hξ₁.2.1 P₁ j
          exact isChartSobolev_comp_add_right hsob_im
        have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (y 1 + L / 2)) :=
          contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const)
        have hcomp_b : IsCompact (closure (ball y₀ (ρ₀ / 2))) :=
          (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        have hsm := isChartSobolevVec_smul_smooth isOpen_ball hcomp_b ha hsob₁ i
        refine ⟨ball y₀ (ρ₀ / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
        obtain ⟨G, hG⟩ := hsm
        have heq : (fun y => (floerCut (y 1 + L / 2) • P₁.expr ξ₁ (y + v)) i) =ᵐ[volume.restrict (ball y₀ (ρ₀ / 2))]
            (fun y => P.expr (glueSecLeft d A L ξ₁) y i) := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hy_b : y ∈ ball y₀ ρ₀ := ball_subset_ball (by linarith) hy
          have h1 : 1 ≤ y 1 := le_of_lt (hball₀ hy_b).1
          have hmap : m₁.stage.map.outward true (y + v) = d.glued.stage.map.outward true y := by
            have h0 : (y + v) 0 = y 0 := by simp [v]
            have h1' : (y + v) 1 = y 1 - L := by simp [v]; ring
            change m₁.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
          dsimp only [FloerPatch.expr, P₁, glueSecLeft]
          rw [if_pos h1]
          have hto : d.glued.stage.includeData.1.raw.toCoords P.base (d.glued.stage.map.outward true y)
              (floerCut (y 1 + L / 2) • ξ₁ (y + v)) =
              floerCut (y 1 + L / 2) • m₁.stage.includeData.1.raw.toCoords P.base
                (m₁.stage.map.outward true (y + v)) (ξ₁ (y + v)) := by
            rw [hmap]
            exact map_smul _ _ _
          change (floerCut (y 1 + L / 2) • P.frame (m₁.stage.includeData.1.raw.toCoords P.base
            (m₁.stage.map.outward true (y + v)) (ξ₁ (y + v)))) i =
            (P.frame (d.glued.stage.includeData.1.raw.toCoords P.base
              (d.glued.stage.map.outward true y) (floerCut (y 1 + L / 2) • ξ₁ (y + v)))) i
          rw [hto, _root_.map_smul]
        exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ (chartDirectionWord ab) heq _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
      · by_cases hlt : y₀ 1 < 1 - L / 2
        · -- Zero region `y 1 < 1 - L / 2`
          let U0 : Set PlaneCoord := {y : PlaneCoord | y 1 < 1 - L / 2}
          have hU0 : IsOpen U0 :=
            isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
          refine ⟨U0, hU0, hlt, isChartSobolev_zero_on ?_⟩
          filter_upwards [ae_restrict_mem hU0.measurableSet] with y hy
          have hle : y 1 + L / 2 ≤ 1 := by linarith [show y 1 < 1 - L / 2 from hy]
          simp [FloerPatch.expr, glueSecLeft, floerCut_zero_of_le_one hle]
        · -- Tube transport region `-(L / 2 + 1) < y 1 < L / 2 + 2`
          let U : Set PlaneCoord := {y : PlaneCoord | -(L / 2 + 1) < y 1 ∧ y 1 < L / 2 + 2}
          have hU : IsOpen U :=
            (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
          have hyU : y₀ ∈ U := ⟨by linarith, by linarith⟩
          have hU_abs : ∀ y ∈ U, |y 1| ≤ L / 2 + 2 := fun y hy => abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hin_to : ∀ y ∈ U, d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) :=
            fun y hy => (htube.uL_in y (hU_abs y hy)).1
          have hin_from : ∀ y ∈ U, m₁.stage.map.outward true (y + !₂[0, -L]) ∈ A.image (y 0 : FloerTime) := by
            intro y hy
            have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
            change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
            rw [h0, h1]
            exact (htube.u1_in y (hU_abs y hy)).1
          have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (y 1 + L / 2)) :=
            contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const)
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            transport_local_sobolev m₁ d.glued A !₂[0, -L] (by simp) hU hin_to hin_from ha hξ₁.2.1 P hy₀ hyU
          obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hyU⟩
          refine ⟨ball y₀ ρ₀, isOpen_ball, mem_ball_self hρ₀, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ₀ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' =>
              floerCut (y' 1 + L / 2) • tubeTransport A (y' 0 : FloerTime)
                (m₁.stage.map.outward true (y' + !₂[0, -L]))
                (d.glued.stage.map.outward true y')
                (ξ₁ (y' + !₂[0, -L]))) y i) =ᵐ[volume.restrict (ball y₀ ρ₀)]
              (fun y => P.expr (glueSecLeft d A L ξ₁) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hyU' : y ∈ U := (hball hy).2
            have hge_lo : -(L / 2 + 1) ≤ y 1 := le_of_lt hyU'.1
            have hval : floerCut (y 1 + L / 2) • tubeTransport A (y 0 : FloerTime)
                (m₁.stage.map.outward true (y + !₂[0, -L]))
                (d.glued.stage.map.outward true y) (ξ₁ (y + !₂[0, -L])) =
                glueSecLeft d A L ξ₁ y := by
              unfold glueSecLeft
              split_ifs with h1
              · have hmap : m₁.stage.map.outward true (y + !₂[0, -L]) = d.glued.stage.map.outward true y := by
                  have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
                  have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
                  change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
                    d.glued.stage.map.u ((y 0 : FloerTime), y 1)
                  rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
                rw [hmap, tubeTransport_self A (y 0 : FloerTime) (hin_to y hyU')]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · -- Tails at `cg.cut = cg_cut`
      intro b
      cases b with
      | true =>
        have hshift_tail : IsFloerTail k δ cg.cut
            (fun y => m₁.stage.includeData.1.raw.tubeExpr true (m₁.src.choice.tube true) ξ₁ (y + !₂[0, -L])) := by
          refine isFloerTail_shift_any ?_ (hξ₁.2.2 true)
          have h1 : m₁.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_left _ _)
          linarith [hcg_cut]
        have hcg_t : cg.tube true = m₁.src.choice.tube true := congrFun hcg_tube true
        rw [hcg_t]
        obtain ⟨G, hG, hlt⟩ := hshift_tail
        refine ⟨G, fun j ab hab => ⟨?_, (hG j ab hab).2.1, (hG j ab hab).2.2⟩, hlt⟩
        have hO : IsOpen (endStrip cg.cut) :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        refine (chartWeakDerivWord_congr (endStrip cg.cut) (chartDirectionWord ab) ?_ (G j ab)).2 (hG j ab hab).1
        filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
        have hcut_ge : L / 2 + 2 ≤ cg.cut := by
          rw [hcg_cut]; exact (le_max_left _ _).trans (le_max_left _ _)
        have hy1 : 1 ≤ y 1 := by linarith [show cg.cut < y 1 from hy]
        have hcut2 : 2 ≤ y 1 + L / 2 := by linarith [show cg.cut < y 1 from hy]
        have hgl_eq : glueSecLeft d A L ξ₁ y = ξ₁ (y + !₂[0, -L]) := by
          unfold glueSecLeft
          rw [if_pos hy1, floerCut_one_of_two_le hcut2, one_smul]
        have hmap : d.glued.stage.map.outward true y = m₁.stage.map.outward true (y + !₂[0, -L]) := by
          have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          rw [h0, h1', hd.2.2.2.2.2.1 _ _ hy1]
        have h0_eq : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by simp
        have hmap' : d.glued.stage.includeData.1.raw.map.outward true y =
            m₁.stage.includeData.1.raw.map.outward true (y + !₂[0, -L]) := hmap
        change (d.glued.stage.includeData.1.raw.tubeExpr true (m₁.src.choice.tube true) (glueSecLeft d A L ξ₁) y) j =
          (m₁.stage.includeData.1.raw.tubeExpr true (m₁.src.choice.tube true) ξ₁ (y + !₂[0, -L])) j
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte]
        rw [hgl_eq, hmap', h0_eq]
        rfl
      | false =>
        refine isFloerTail_zero_on_strip fun y hy => ?_
        have hcut_ge : L / 2 + 2 ≤ cg.cut := by
          rw [hcg_cut]; exact (le_max_left _ _).trans (le_max_left _ _)
        have hrefl1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hle : (reflectAt false y) 1 + L / 2 ≤ 1 := by
          rw [hrefl1]; linarith [show cg.cut < y 1 from hy]
        change mfderiv _ _ ((cg.tube false).log (y 0 : FloerTime))
            (d.glued.stage.map.outward false y) (glueSecLeft d A L ξ₁ (reflectAt false y)) = 0
        simp [glueSecLeft, floerCut_zero_of_le_one hle]
  exact alongSet_change cg d.glued.src.choice k
    (by have hk : 4 ≤ k - 1 := four_le_pred_order d.glued.stage.includeData.1; omega) le_rfl hmem_cg

theorem glueSecRight_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ : ℝ)
    (hd : d.IsPregluing A L) (hL10 : 10 ≤ L) (htube : HalfNeckTubeProp d A L ρ)
    {ξ₂ : FloerAlong m₂.stage.includeData.1.raw} (hξ₂ : ξ₂ ∈ m₂.src.choice.sourceCarrier) :
    glueSecRight d A L ξ₂ ∈ d.glued.src.choice.sourceCarrier := by
  let cg_cut : ℝ := max (max (L / 2 + 2) (m₁.src.choice.cut + L)) (max d.glued.src.choice.cut (m₂.src.choice.cut + L))
  have hcg_nonneg : 0 ≤ cg_cut :=
    le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  let tubeGlued : ∀ b : Bool, FloerTube (floerOrbitAt d.glued.stage.includeData.1.raw.p d.glued.stage.includeData.1.raw.q b) :=
    fun b => match b with
    | true => m₁.src.choice.tube true
    | false => m₂.src.choice.tube false
  have hcut_inTube : ∀ b : Bool, d.glued.stage.map.inTube b (tubeGlued b) cg_cut := by
    intro b
    cases b with
    | true =>
      intro y hy
      have hs1 : 1 ≤ y 1 := by
        have : L / 2 + 2 ≤ cg_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hs_m1 : m₁.src.choice.cut ≤ (y + !₂[0, -L]) 1 := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have : m₁.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
      change d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ (m₁.src.choice.tube true).image (y 0 : FloerTime)
      rw [hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hs1, ← h0, ← h1]
      exact m₁.src.choice.inTube true (y + !₂[0, -L]) hs_m1
    | false =>
      intro y hy
      have hs1 : -(y 1) ≤ -1 := by
        have : L / 2 + 2 ≤ cg_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hs_m2 : m₂.src.choice.cut ≤ (y + !₂[0, -L]) 1 := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have : m₂.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      have h1 : -((y + !₂[0, -L]) 1) = -(y 1) + L := by simp; ring
      change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) ∈ (m₂.src.choice.tube false).image (y 0 : FloerTime)
      rw [hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (-(y 1)) hs1, ← h0, ← h1]
      exact m₂.src.choice.inTube false (y + !₂[0, -L]) hs_m2
  obtain ⟨cg, hcg_cut, hcg_tube⟩ :=
    mkAdaptedNormChoice d.glued.stage.includeData.1 cg_cut hcg_nonneg tubeGlued hcut_inTube
  have hmem_cg : glueSecRight d A L ξ₂ ∈ cg.sourceCarrier := by
    refine ⟨?_, ?_, ?_⟩
    · -- Periodic a.e.
      have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hξ₂.1
      filter_upwards [hsh] with y hy
      have hy0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
        have h : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
        rw [h, AddCircle.coe_add, AddCircle.coe_period, add_zero]
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hcomm : y + planeDir 0 + !₂[0, L] = (y + !₂[0, L]) + planeDir 0 := by abel
      have hm2 : m₂.stage.map.outward true (y + planeDir 0 + !₂[0, L]) =
          m₂.stage.map.outward true (y + !₂[0, L]) := by
        change m₂.stage.map.u (((y + planeDir 0 + !₂[0, L]) 0 : FloerTime), (y + planeDir 0 + !₂[0, L]) 1) =
          m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
        have h0a : (y + planeDir 0 + !₂[0, L]) 0 = (y + !₂[0, L]) 0 + 1 := by simp [planeDir]
        have h1a : (y + planeDir 0 + !₂[0, L]) 1 = (y + !₂[0, L]) 1 := by simp [planeDir]
        rw [h0a, AddCircle.coe_add, AddCircle.coe_period, add_zero, h1a]
      have hmg : d.glued.stage.map.outward true (y + planeDir 0) = d.glued.stage.map.outward true y := by
        change d.glued.stage.map.u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
          d.glued.stage.map.u ((y 0 : FloerTime), y 1)
        rw [hy0, hy1]
      unfold glueSecRight
      rw [hy1, hy0, hcomm, hy, ← hcomm, hm2, hmg]
    · -- Local Sobolev `k`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hlt1 : y₀ 1 < -1
      · -- Shifted patch region `y 1 < -1`
        let v : PlaneCoord := !₂[0, L]
        have hU1_open : IsOpen {y : PlaneCoord | y 1 < (-1 : ℝ)} :=
          isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
        have hsrc_open : IsOpen ((d.glued.stage.map.outward true) ⁻¹'
            (extChartAt d.glued.stage.includeData.1.raw.target.I P.base).source) :=
          (isOpen_extChartAt_source (I := d.glued.stage.includeData.1.raw.target.I) P.base).preimage
            (Tube.outward_cont d.glued.stage.map true)
        obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 (hU1_open.inter hsrc_open) y₀ ⟨hlt1, P.inPatch hy₀⟩
        let P₂ : FloerPatch m₂.stage.includeData.1.raw :=
          { base := P.base
            dim := P.dim
            frame := P.frame
            region := ball (y₀ + v) (ρ₀ / 2)
            isOpen_region := isOpen_ball
            isCompact_closure := (isCompact_closedBall _ _).of_isClosed_subset
              isClosed_closure closure_ball_subset_closedBall
            inPatch := fun z hz => by
              have hzm : z - v ∈ ball y₀ ρ₀ := by
                have h1 : z ∈ closedBall (y₀ + v) (ρ₀ / 2) := closure_ball_subset_closedBall hz
                rw [mem_ball, dist_eq_norm]
                rw [mem_closedBall, dist_eq_norm] at h1
                have heq : z - v - y₀ = z - (y₀ + v) := by abel
                rw [heq]; linarith
              have hlt1' : (z - v) 1 < -1 := (hball₀ hzm).1
              have hmap : m₂.stage.map.outward true z = d.glued.stage.map.outward true (z - v) := by
                have h0 : (z - v) 0 = z 0 := by simp [v]
                have h1 : (z - v) 1 + L = z 1 := by simp [v]
                change m₂.stage.map.u ((z 0 : FloerTime), z 1) =
                  d.glued.stage.map.u (((z - v) 0 : FloerTime), (z - v) 1)
                rw [hd.2.2.2.2.2.2.1 _ _ (le_of_lt hlt1'), h0, h1]
              change m₂.stage.map.outward true z ∈
                (extChartAt d.glued.stage.includeData.1.raw.target.I P.base).source
              rw [hmap]
              exact (hball₀ hzm).2 }
        have hsob₂ : IsChartSobolevVec (ball y₀ (ρ₀ / 2)) k 2 (fun y => P₂.expr ξ₂ (y + v)) := by
          intro j
          have him : (fun y : PlaneCoord => y + v) '' ball y₀ (ρ₀ / 2) = ball (y₀ + v) (ρ₀ / 2) := by
            ext z; simp [mem_ball, dist_eq_norm]
          have hsob_im : IsChartSobolev ((fun y : PlaneCoord => y + v) '' ball y₀ (ρ₀ / 2)) k 2
              (fun z => P₂.expr ξ₂ z j) := by
            rw [him]; exact hξ₂.2.1 P₂ j
          exact isChartSobolev_comp_add_right hsob_im
        have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (-(y 1) + L / 2)) :=
          contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg.add contDiff_const)
        have hcomp_b : IsCompact (closure (ball y₀ (ρ₀ / 2))) :=
          (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        have hsm := isChartSobolevVec_smul_smooth isOpen_ball hcomp_b ha hsob₂ i
        refine ⟨ball y₀ (ρ₀ / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
        obtain ⟨G, hG⟩ := hsm
        have heq : (fun y => (floerCut (-(y 1) + L / 2) • P₂.expr ξ₂ (y + v)) i) =ᵐ[volume.restrict (ball y₀ (ρ₀ / 2))]
            (fun y => P.expr (glueSecRight d A L ξ₂) y i) := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hy_b : y ∈ ball y₀ ρ₀ := ball_subset_ball (by linarith) hy
          have h1 : y 1 ≤ -1 := le_of_lt (hball₀ hy_b).1
          have hmap : m₂.stage.map.outward true (y + v) = d.glued.stage.map.outward true y := by
            have h0 : (y + v) 0 = y 0 := by simp [v]
            have h1' : (y + v) 1 = y 1 + L := by simp [v]
            change m₂.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ h1]
          dsimp only [FloerPatch.expr, P₂, glueSecRight]
          rw [if_pos h1]
          have hto : d.glued.stage.includeData.1.raw.toCoords P.base (d.glued.stage.map.outward true y)
              (floerCut (-(y 1) + L / 2) • ξ₂ (y + v)) =
              floerCut (-(y 1) + L / 2) • m₂.stage.includeData.1.raw.toCoords P.base
                (m₂.stage.map.outward true (y + v)) (ξ₂ (y + v)) := by
            rw [hmap]
            exact map_smul _ _ _
          change (floerCut (-(y 1) + L / 2) • P.frame (m₂.stage.includeData.1.raw.toCoords P.base
            (m₂.stage.map.outward true (y + v)) (ξ₂ (y + v)))) i =
            (P.frame (d.glued.stage.includeData.1.raw.toCoords P.base
              (d.glued.stage.map.outward true y) (floerCut (-(y 1) + L / 2) • ξ₂ (y + v)))) i
          rw [hto, _root_.map_smul]
        exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ (chartDirectionWord ab) heq _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
      · by_cases hgt : L / 2 - 1 < y₀ 1
        · -- Zero region `y 1 > L / 2 - 1`
          let U0 : Set PlaneCoord := {y : PlaneCoord | L / 2 - 1 < y 1}
          have hU0 : IsOpen U0 :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
          refine ⟨U0, hU0, hgt, isChartSobolev_zero_on ?_⟩
          filter_upwards [ae_restrict_mem hU0.measurableSet] with y hy
          have hle : -(y 1) + L / 2 ≤ 1 := by linarith [show L / 2 - 1 < y 1 from hy]
          simp [FloerPatch.expr, glueSecRight, floerCut_zero_of_le_one hle]
        · -- Tube transport region `-(L / 2 + 2) < y 1 < L / 2 + 1`
          let U : Set PlaneCoord := {y : PlaneCoord | -(L / 2 + 2) < y 1 ∧ y 1 < L / 2 + 1}
          have hU : IsOpen U :=
            (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
          have hyU : y₀ ∈ U := ⟨by linarith, by linarith⟩
          have hU_abs : ∀ y ∈ U, |y 1| ≤ L / 2 + 2 := fun y hy => abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hin_to : ∀ y ∈ U, d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) :=
            fun y hy => (htube.uL_in y (hU_abs y hy)).1
          have hin_from : ∀ y ∈ U, m₂.stage.map.outward true (y + !₂[0, L]) ∈ A.image (y 0 : FloerTime) := by
            intro y hy
            have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
            rw [h0, h1]
            exact (htube.u2_in y (hU_abs y hy)).1
          have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (-(y 1) + L / 2)) :=
            contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg.add contDiff_const)
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            transport_local_sobolev m₂ d.glued A !₂[0, L] (by simp) hU hin_to hin_from ha hξ₂.2.1 P hy₀ hyU
          obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hyU⟩
          refine ⟨ball y₀ ρ₀, isOpen_ball, mem_ball_self hρ₀, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ₀ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' =>
              floerCut (-(y' 1) + L / 2) • tubeTransport A (y' 0 : FloerTime)
                (m₂.stage.map.outward true (y' + !₂[0, L]))
                (d.glued.stage.map.outward true y')
                (ξ₂ (y' + !₂[0, L]))) y i) =ᵐ[volume.restrict (ball y₀ ρ₀)]
              (fun y => P.expr (glueSecRight d A L ξ₂) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hyU' : y ∈ U := (hball hy).2
            have hle_hi : y 1 ≤ L / 2 + 1 := le_of_lt hyU'.2
            have hval : floerCut (-(y 1) + L / 2) • tubeTransport A (y 0 : FloerTime)
                (m₂.stage.map.outward true (y + !₂[0, L]))
                (d.glued.stage.map.outward true y) (ξ₂ (y + !₂[0, L])) =
                glueSecRight d A L ξ₂ y := by
              unfold glueSecRight
              split_ifs with h1
              · have hmap : m₂.stage.map.outward true (y + !₂[0, L]) = d.glued.stage.map.outward true y := by
                  have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
                  have h1' : (y + !₂[0, L]) 1 = y 1 + L := by simp
                  change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
                    d.glued.stage.map.u ((y 0 : FloerTime), y 1)
                  rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ h1]
                rw [hmap, tubeTransport_self A (y 0 : FloerTime) (hin_to y hyU')]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · -- Tails at `cg.cut = cg_cut`
      intro b
      cases b with
      | true =>
        refine isFloerTail_zero_on_strip fun y hy => ?_
        have hcut_ge : L / 2 + 2 ≤ cg.cut := by
          rw [hcg_cut]; exact (le_max_left _ _).trans (le_max_left _ _)
        have hle : -(y 1) + L / 2 ≤ 1 := by linarith [show cg.cut < y 1 from hy]
        change mfderiv _ _ ((cg.tube true).log (y 0 : FloerTime))
            (d.glued.stage.map.outward true y) (glueSecRight d A L ξ₂ y) = 0
        simp [glueSecRight, floerCut_zero_of_le_one hle]
      | false =>
        have hshift_tail : IsFloerTail k δ cg.cut
            (fun y => m₂.stage.includeData.1.raw.tubeExpr false (m₂.src.choice.tube false) ξ₂ (y + !₂[0, -L])) := by
          refine isFloerTail_shift_any ?_ (hξ₂.2.2 false)
          have h1 : m₂.src.choice.cut + L ≤ cg_cut := (le_max_right _ _).trans (le_max_right _ _)
          linarith [hcg_cut]
        have hcg_f : cg.tube false = m₂.src.choice.tube false := congrFun hcg_tube false
        rw [hcg_f]
        obtain ⟨G, hG, hlt⟩ := hshift_tail
        refine ⟨G, fun j ab hab => ⟨?_, (hG j ab hab).2.1, (hG j ab hab).2.2⟩, hlt⟩
        have hO : IsOpen (endStrip cg.cut) :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        refine (chartWeakDerivWord_congr (endStrip cg.cut) (chartDirectionWord ab) ?_ (G j ab)).2 (hG j ab hab).1
        filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
        have hcut_ge : L / 2 + 2 ≤ cg.cut := by
          rw [hcg_cut]; exact (le_max_left _ _).trans (le_max_left _ _)
        have hrefl1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hy1 : (reflectAt false y) 1 ≤ -1 := by rw [hrefl1]; linarith [show cg.cut < y 1 from hy]
        have hcut2 : 2 ≤ -((reflectAt false y) 1) + L / 2 := by rw [hrefl1]; linarith [show cg.cut < y 1 from hy]
        have hgl_eq : glueSecRight d A L ξ₂ (reflectAt false y) = ξ₂ (reflectAt false y + !₂[0, L]) := by
          unfold glueSecRight
          rw [if_pos hy1, floerCut_one_of_two_le hcut2, one_smul]
        have hrefl_shift : reflectAt false (y + !₂[0, -L]) = reflectAt false y + !₂[0, L] := by
          ext j; fin_cases j <;> (simp [reflectAt, planeDir]; try ring)
        have hmap : d.glued.stage.map.outward false y = m₂.stage.map.outward false (y + !₂[0, -L]) := by
          have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
          change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
          rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ (by linarith [show cg.cut < y 1 from hy])]
          congr 2; ring
        have h0_eq : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by simp
        have hmap' : d.glued.stage.includeData.1.raw.map.outward false y =
            m₂.stage.includeData.1.raw.map.outward false (y + !₂[0, -L]) := hmap
        change (d.glued.stage.includeData.1.raw.tubeExpr false (m₂.src.choice.tube false) (glueSecRight d A L ξ₂) y) j =
          (m₂.stage.includeData.1.raw.tubeExpr false (m₂.src.choice.tube false) ξ₂ (y + !₂[0, -L])) j
        simp only [FloerCylinderInput.tubeExpr]
        rw [hgl_eq, hrefl_shift, hmap', h0_eq]
        rfl
  exact alongSet_change cg d.glued.src.choice k
    (by have hk : 4 ≤ k - 1 := four_le_pred_order d.glued.stage.includeData.1; omega) le_rfl hmem_cg

theorem glueSecRep_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ : ℝ)
    (hd : d.IsPregluing A L) (hL10 : 10 ≤ L) (htube : HalfNeckTubeProp d A L ρ)
    {ξ₁ : FloerAlong m₁.stage.includeData.1.raw} (hξ₁ : ξ₁ ∈ m₁.src.choice.sourceCarrier)
    {ξ₂ : FloerAlong m₂.stage.includeData.1.raw} (hξ₂ : ξ₂ ∈ m₂.src.choice.sourceCarrier) :
    glueSecRep d A L ξ₁ ξ₂ ∈ d.glued.src.choice.sourceCarrier := by
  obtain ⟨w₁, hw₁⟩ := d.glued.src.isRealization.surj _ (glueSecLeft_mem d A L ρ hd hL10 htube hξ₁)
  obtain ⟨w₂, hw₂⟩ := d.glued.src.isRealization.surj _ (glueSecRight_mem d A L ρ hd hL10 htube hξ₂)
  exact d.glued.src.isRealization.rep_mem (w₁ + w₂) _
    (d.glued.src.isRealization.rel_add _ _ _ _ hw₁ hw₂)

/-- Continuous linear section-gluing map `G : m₁.W × m₂.W →L[ℝ] d.glued.W` represented by `glueSecRep`. -/
theorem exists_glueSec (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ : ℝ)
    (hd : d.IsPregluing A L) (hL10 : 10 ≤ L) (htube : HalfNeckTubeProp d A L ρ) :
    ∃ G : m₁.W × m₂.W →L[ℝ] d.glued.W,
      ∀ (w₁ : m₁.W) (w₂ : m₂.W)
        (ξ₁ : FloerAlong m₁.stage.includeData.1.raw)
        (ξ₂ : FloerAlong m₂.stage.includeData.1.raw),
        m₁.src.rel w₁ ξ₁ → m₂.src.rel w₂ ξ₂ →
        d.glued.src.rel (G (w₁, w₂)) (glueSecRep d A L ξ₁ ξ₂) := by
  have hex : ∀ p : m₁.W × m₂.W, ∃ w : d.glued.W,
      ∀ ξ₁ ξ₂, m₁.src.rel p.1 ξ₁ → m₂.src.rel p.2 ξ₂ →
        d.glued.src.rel w (glueSecRep d A L ξ₁ ξ₂) := by
    rintro ⟨w₁, w₂⟩
    obtain ⟨ξ₁₀, hξ₁₀⟩ := m₁.src.isRealization.exists_rep w₁
    obtain ⟨ξ₂₀, hξ₂₀⟩ := m₂.src.isRealization.exists_rep w₂
    have hm₀ := glueSecRep_mem d A L ρ hd hL10 htube
      (m₁.src.isRealization.rep_mem w₁ ξ₁₀ hξ₁₀) (m₂.src.isRealization.rep_mem w₂ ξ₂₀ hξ₂₀)
    obtain ⟨w, hw⟩ := d.glued.src.isRealization.surj _ hm₀
    refine ⟨w, fun ξ₁ ξ₂ h₁ h₂ => ?_⟩
    have hae1 := sourceModel_rel_ae_eq m₁.src h₁ hξ₁₀
    have hae2 := sourceModel_rel_ae_eq m₂.src h₂ hξ₂₀
    have hsh1 := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hae1
    have hsh2 := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae2
    have hm := glueSecRep_mem d A L ρ hd hL10 htube
      (m₁.src.isRealization.rep_mem w₁ ξ₁ h₁) (m₂.src.isRealization.rep_mem w₂ ξ₂ h₂)
    refine d.glued.src.ae_rep w _ _ hw ?_ hm
    filter_upwards [hsh1, hsh2] with y hy1 hy2
    simp only [glueSecRep, glueSecLeft, glueSecRight, hy1, hy2]
    rfl
  choose Gfun hGfun using hex
  let GLin : m₁.W × m₂.W →ₗ[ℝ] d.glued.W :=
    { toFun := Gfun
      map_add' := fun a b => by
        obtain ⟨ξa₁, hξa₁⟩ := m₁.src.isRealization.exists_rep a.1
        obtain ⟨ξa₂, hξa₂⟩ := m₂.src.isRealization.exists_rep a.2
        obtain ⟨ξb₁, hξb₁⟩ := m₁.src.isRealization.exists_rep b.1
        obtain ⟨ξb₂, hξb₂⟩ := m₂.src.isRealization.exists_rep b.2
        have ha := hGfun a ξa₁ ξa₂ hξa₁ hξa₂
        have hb := hGfun b ξb₁ ξb₂ hξb₁ hξb₂
        have hab := hGfun (a + b) (ξa₁ + ξb₁) (ξa₂ + ξb₂)
          (m₁.src.isRealization.rel_add _ _ _ _ hξa₁ hξb₁)
          (m₂.src.isRealization.rel_add _ _ _ _ hξa₂ hξb₂)
        have hadd := d.glued.src.isRealization.rel_add _ _ _ _ ha hb
        have heq : glueSecRep d A L (ξa₁ + ξb₁) (ξa₂ + ξb₂) =
            glueSecRep d A L ξa₁ ξa₂ + glueSecRep d A L ξb₁ ξb₂ := by
          funext y
          simp only [glueSecRep, glueSecLeft, glueSecRight, Pi.add_apply]
          have hL : (floerCut (y 1 + L / 2) • if 1 ≤ y 1 then ξa₁ (y + !₂[0, -L]) + ξb₁ (y + !₂[0, -L])
              else if -(L / 2 + 1) ≤ y 1 then tubeTransport A (y 0 : FloerTime)
                (m₁.stage.map.outward true (y + !₂[0, -L])) (d.glued.stage.map.outward true y)
                (ξa₁ (y + !₂[0, -L]) + ξb₁ (y + !₂[0, -L])) else 0) =
              (floerCut (y 1 + L / 2) • if 1 ≤ y 1 then ξa₁ (y + !₂[0, -L])
                else if -(L / 2 + 1) ≤ y 1 then tubeTransport A (y 0 : FloerTime)
                  (m₁.stage.map.outward true (y + !₂[0, -L])) (d.glued.stage.map.outward true y)
                  (ξa₁ (y + !₂[0, -L])) else 0) +
              (floerCut (y 1 + L / 2) • if 1 ≤ y 1 then ξb₁ (y + !₂[0, -L])
                else if -(L / 2 + 1) ≤ y 1 then tubeTransport A (y 0 : FloerTime)
                  (m₁.stage.map.outward true (y + !₂[0, -L])) (d.glued.stage.map.outward true y)
                  (ξb₁ (y + !₂[0, -L])) else 0) := by
            split_ifs
            · rw [smul_add]
            · rw [map_add, smul_add]
            · simp
          have hR : (floerCut (-(y 1) + L / 2) • if y 1 ≤ -1 then ξa₂ (y + !₂[0, L]) + ξb₂ (y + !₂[0, L])
              else if y 1 ≤ L / 2 + 1 then tubeTransport A (y 0 : FloerTime)
                (m₂.stage.map.outward true (y + !₂[0, L])) (d.glued.stage.map.outward true y)
                (ξa₂ (y + !₂[0, L]) + ξb₂ (y + !₂[0, L])) else 0) =
              (floerCut (-(y 1) + L / 2) • if y 1 ≤ -1 then ξa₂ (y + !₂[0, L])
                else if y 1 ≤ L / 2 + 1 then tubeTransport A (y 0 : FloerTime)
                  (m₂.stage.map.outward true (y + !₂[0, L])) (d.glued.stage.map.outward true y)
                  (ξa₂ (y + !₂[0, L])) else 0) +
              (floerCut (-(y 1) + L / 2) • if y 1 ≤ -1 then ξb₂ (y + !₂[0, L])
                else if y 1 ≤ L / 2 + 1 then tubeTransport A (y 0 : FloerTime)
                  (m₂.stage.map.outward true (y + !₂[0, L])) (d.glued.stage.map.outward true y)
                  (ξb₂ (y + !₂[0, L])) else 0) := by
            split_ifs
            · rw [smul_add]
            · rw [map_add, smul_add]
            · simp
          rw [hL, hR]; abel
        rw [heq] at hab
        exact d.glued.src.isRealization.unique _ _ _ hab hadd
      map_smul' := fun c a => by
        obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep a.1
        obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep a.2
        have ha := hGfun a ξ₁ ξ₂ hξ₁ hξ₂
        have hc := hGfun (c • a) (c • ξ₁) (c • ξ₂)
          (m₁.src.isRealization.rel_smul c _ _ hξ₁)
          (m₂.src.isRealization.rel_smul c _ _ hξ₂)
        have hsm := d.glued.src.isRealization.rel_smul c _ _ ha
        have heq : glueSecRep d A L (c • ξ₁) (c • ξ₂) = c • glueSecRep d A L ξ₁ ξ₂ := by
          funext y
          simp only [glueSecRep, glueSecLeft, glueSecRight, Pi.smul_apply]
          have hL : (floerCut (y 1 + L / 2) • if 1 ≤ y 1 then c • ξ₁ (y + !₂[0, -L])
              else if -(L / 2 + 1) ≤ y 1 then tubeTransport A (y 0 : FloerTime)
                (m₁.stage.map.outward true (y + !₂[0, -L])) (d.glued.stage.map.outward true y)
                (c • ξ₁ (y + !₂[0, -L])) else 0) =
              c • (floerCut (y 1 + L / 2) • if 1 ≤ y 1 then ξ₁ (y + !₂[0, -L])
                else if -(L / 2 + 1) ≤ y 1 then tubeTransport A (y 0 : FloerTime)
                  (m₁.stage.map.outward true (y + !₂[0, -L])) (d.glued.stage.map.outward true y)
                  (ξ₁ (y + !₂[0, -L])) else 0) := by
            split_ifs
            · rw [smul_comm]
            · rw [_root_.map_smul, smul_comm]
            · simp
          have hR : (floerCut (-(y 1) + L / 2) • if y 1 ≤ -1 then c • ξ₂ (y + !₂[0, L])
              else if y 1 ≤ L / 2 + 1 then tubeTransport A (y 0 : FloerTime)
                (m₂.stage.map.outward true (y + !₂[0, L])) (d.glued.stage.map.outward true y)
                (c • ξ₂ (y + !₂[0, L])) else 0) =
              c • (floerCut (-(y 1) + L / 2) • if y 1 ≤ -1 then ξ₂ (y + !₂[0, L])
                else if y 1 ≤ L / 2 + 1 then tubeTransport A (y 0 : FloerTime)
                  (m₂.stage.map.outward true (y + !₂[0, L])) (d.glued.stage.map.outward true y)
                  (ξ₂ (y + !₂[0, L])) else 0) := by
            split_ifs
            · rw [smul_comm]
            · rw [_root_.map_smul, smul_comm]
            · simp
          rw [hL, hR, smul_add]
        rw [heq] at hc
        exact d.glued.src.isRealization.unique _ _ _ hc hsm }
  have hcont : Continuous GLin := GLin.continuous_of_seq_closed_graph fun u a w hu hw => by
    haveI : T2Space T.E := t2OfNormed T.E
    have hu1 : Tendsto (fun n => (u n).1) atTop (𝓝 a.1) := continuous_fst.continuousAt.tendsto.comp hu
    have hu2 : Tendsto (fun n => (u n).2) atTop (𝓝 a.2) := continuous_snd.continuousAt.tendsto.comp hu
    have hξ₁s : ∀ n, ∃ ξ, m₁.src.rel (u n).1 ξ := fun n => m₁.src.isRealization.exists_rep (u n).1
    have hξ₂s : ∀ n, ∃ ξ, m₂.src.rel (u n).2 ξ := fun n => m₂.src.isRealization.exists_rep (u n).2
    choose ξ₁s hξ₁s using hξ₁s
    choose ξ₂s hξ₂s using hξ₂s
    obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep a.1
    obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep a.2
    obtain ⟨ξw, hξw⟩ := d.glued.src.isRealization.exists_rep w
    obtain ⟨φ₁, hφ₁, hae₁⟩ := source_subseq_ae_tendsto m₁.src hu1 hξ₁s hξ₁
    have hu2' : Tendsto (fun n => (u (φ₁ n)).2) atTop (𝓝 a.2) := hu2.comp hφ₁.tendsto_atTop
    obtain ⟨φ₂, hφ₂, hae₂⟩ := source_subseq_ae_tendsto m₂.src hu2'
      (fun n => hξ₂s (φ₁ n)) hξ₂
    have hw' : Tendsto (fun n => GLin (u (φ₁ (φ₂ n)))) atTop (𝓝 w) :=
      hw.comp (hφ₁.comp hφ₂).tendsto_atTop
    obtain ⟨φ₃, hφ₃, hae₃⟩ := source_subseq_ae_tendsto d.glued.src hw'
      (fun n => hGfun (u (φ₁ (φ₂ n))) (ξ₁s (φ₁ (φ₂ n))) (ξ₂s (φ₁ (φ₂ n)))
        (hξ₁s (φ₁ (φ₂ n))) (hξ₂s (φ₁ (φ₂ n)))) hξw
    have hsh₁ := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hae₁
    have hsh₂ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae₂
    have hae_eq : ∀ᵐ y : PlaneCoord, glueSecRep d A L ξ₁ ξ₂ y = ξw y := by
      filter_upwards [hsh₁, hsh₂, hae₃] with y hy1 hy2 hy3
      have hev1 : Tendsto (fun n => ξ₁s (φ₁ (φ₂ (φ₃ n))) (y + !₂[0, -L])) atTop (𝓝 (ξ₁ (y + !₂[0, -L]))) :=
        hy1.comp (hφ₂.comp hφ₃).tendsto_atTop
      have hev2 : Tendsto (fun n => ξ₂s (φ₁ (φ₂ (φ₃ n))) (y + !₂[0, L])) atTop (𝓝 (ξ₂ (y + !₂[0, L]))) :=
        hy2.comp hφ₃.tendsto_atTop
      have hL : Tendsto (fun n => glueSecLeft d A L (ξ₁s (φ₁ (φ₂ (φ₃ n)))) y) atTop
          (𝓝 (glueSecLeft d A L ξ₁ y)) := by
        unfold glueSecLeft
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp hev1
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (y 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp hev1
        · exact tendsto_const_nhds
      have hR : Tendsto (fun n => glueSecRight d A L (ξ₂s (φ₁ (φ₂ (φ₃ n)))) y) atTop
          (𝓝 (glueSecRight d A L ξ₂ y)) := by
        unfold glueSecRight
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp hev2
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (y 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp hev2
        · exact tendsto_const_nhds
      exact tendsto_nhds_unique (hL.add hR) hy3
    have hrel_w : d.glued.src.rel w (glueSecRep d A L ξ₁ ξ₂) :=
      d.glued.src.ae_rep w ξw (glueSecRep d A L ξ₁ ξ₂) hξw
        (by filter_upwards [hae_eq] with y hy; exact hy.symm)
        (glueSecRep_mem d A L ρ hd hL10 htube
          (m₁.src.isRealization.rep_mem a.1 ξ₁ hξ₁) (m₂.src.isRealization.rep_mem a.2 ξ₂ hξ₂))
    exact d.glued.src.isRealization.unique w (Gfun a) (glueSecRep d A L ξ₁ ξ₂)
      hrel_w (hGfun a ξ₁ ξ₂ hξ₁ hξ₂)
  exact ⟨⟨GLin, hcont⟩, fun w₁ w₂ ξ₁ ξ₂ h₁ h₂ => hGfun (w₁, w₂) ξ₁ ξ₂ h₁ h₂⟩

end GlueSec

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec

end
