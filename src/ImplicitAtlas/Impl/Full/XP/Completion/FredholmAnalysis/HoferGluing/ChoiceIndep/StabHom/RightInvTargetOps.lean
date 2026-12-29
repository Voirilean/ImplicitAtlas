import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic

/-!
# Target Splitting and Recombination Operators (`StabHom.RightInvTargetOps`)

For a pregluing diagram `d` with `d.IsPregluing A L` and neck tube containment on `|s| ≤ 3`,
constructs bounded linear operators:
- `split₁ : d.glued.Y →L[ℝ] m₁.Y`
- `split₂ : d.glued.Y →L[ℝ] m₂.Y`
- `recombine : m₁.Y × m₂.Y →L[ℝ] d.glued.Y`
satisfying `recombine (split₁ y, split₂ y) = y`, so `y ↦ ‖split₁ y‖ + ‖split₂ y‖` is an
equivalent norm on `d.glued.Y`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (componentSpace component four_le_pred_order alongSet_change)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   chartWeakDerivWord_comp_add_right isChartSobolev_comp_add_right isChartSobolevVec_smul_smooth)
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
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Reusable Sobolev and tail helpers -/

section Helpers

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

/-- Local Sobolev regularity of a shifted, cutoff-weighted `tubeTransport` between two Floer
data on a neck region where both maps stay inside `A.image`. -/
private theorem transport_local_sobolev {T : FloerTarget} {p₁ q₁ p₂ q₂ q : FloerEnd T}
    {k : ℕ} {δ : ℝ}
    (m_from : FloerModelledDatum T p₁ q₁ k δ) (m_to : FloerModelledDatum T p₂ q₂ k δ)
    (A : FloerTube q)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    (shift : PlaneCoord) (hshift0 : shift 0 = 0)
    {U_to : Set PlaneCoord} (hU_to : IsOpen U_to)
    (hin_to : ∀ z ∈ U_to, m_to.stage.map.outward true z ∈ A.image (z 0 : FloerTime))
    (hin_from : ∀ z ∈ U_to,
      m_from.stage.map.outward true (z + shift) ∈ A.image (z 0 : FloerTime))
    {a : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : FloerAlong m_from.stage.includeData.1.raw} (hf : m_from.stage.includeData.1.raw.IsLocalSobolev m f)
    (P : FloerPatch m_to.stage.includeData.1.raw) {z₀ : PlaneCoord} (hzP : z₀ ∈ closure P.region) (hzU : z₀ ∈ U_to) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z₀ ∈ V ∧
      IsChartSobolevVec V m 2 (P.expr (fun z =>
        a z • tubeTransport A (z 0 : FloerTime)
          (m_from.stage.map.outward true (z + shift))
          (m_to.stage.map.outward true z)
          (f (z + shift)))) := by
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
    tubeCoord_local_sobolev (x := m_from.stage.includeData.1) A hm hmk hU_from hin_from' hf
      (Set.mem_image_of_mem _ hzU)
  let V₂ : Set PlaneCoord := (fun z => z + shift) ⁻¹' V₁
  have hV₂_open : IsOpen V₂ := hV₁_open.preimage (continuous_id.add continuous_const)
  have hzV₂ : z₀ ∈ V₂ := hzV₁
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.1 (hV₂_open.inter hU_to) z₀ ⟨hzV₂, hzU⟩
  let B : Set PlaneCoord := ball z₀ (ρ / 2)
  have hB_open : IsOpen B := isOpen_ball
  have hB_comp : IsCompact (closure B) :=
    (isCompact_closedBall z₀ (ρ / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hB_sub : B ⊆ V₂ ∩ U_to :=
    (ball_subset_ball (by linarith)).trans hball_sub
  have hshift_B : (fun z => z + shift) '' B ⊆ V₁ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hB_sub hz).1
  have hcoord_B : IsChartSobolevVec B m 2 (fun z =>
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift))) := by
    intro i
    obtain ⟨G, hG⟩ := hV₁_sob i
    have hO_im : IsOpen ((fun z => z + shift) '' B) := (Homeomorph.addRight shift).isOpenMap _ hB_open
    have hsob_im : IsChartSobolev ((fun z => z + shift) '' B) m 2 (fun y =>
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m_from.stage.map.outward true y) (f y) i) :=
      ⟨G, fun ab hab => ⟨word_restrict hO_im hV₁_open hshift_B _ _ _ (hG ab hab).1,
        (hG ab hab).2.mono_measure (Measure.restrict_mono hshift_B le_rfl)⟩⟩
    have hsh := isChartSobolev_comp_add_right hsob_im
    have heq : (fun z => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((z + shift) 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift)) i) =
      (fun z => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift)) i) := by
      funext z
      have h0 : (z + shift) 0 = z 0 := by simp [hshift0]
      rw [h0]
    rwa [heq] at hsh
  have hsmul_B : IsChartSobolevVec B m 2 (fun z =>
      a z • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
        (m_from.stage.map.outward true (z + shift)) (f (z + shift))) :=
    isChartSobolevVec_smul_smooth hB_open hB_comp ha hcoord_B
  obtain ⟨V, hV_open, hzV, _, hV_sob⟩ :=
    tubeExp_local_sobolev (x := m_to.stage.includeData.1) A hm hmk hB_open
      (fun z hz => hin_to z (hB_sub hz).2) hsmul_B P_loc (mem_ball_self (by positivity)) (mem_ball_self (by positivity))
  refine ⟨V, hV_open, hzV, fun i => ?_⟩
  have hpt : (fun z => P.expr (fun z' =>
      mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (z' 0 : FloerTime))
        (A.log (z' 0 : FloerTime) (m_to.stage.map.outward true z'))
        (a z' • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z' 0 : FloerTime))
          (m_from.stage.map.outward true (z' + shift)) (f (z' + shift)))) z i) =
    (fun z => P.expr (fun z' =>
      a z' • tubeTransport A (z' 0 : FloerTime)
        (m_from.stage.map.outward true (z' + shift))
        (m_to.stage.map.outward true z')
        (f (z' + shift))) z i) := by
    funext z
    simp only [FloerPatch.expr, tubeTransport, _root_.map_smul, Pi.smul_apply]
    rfl
  rw [← hpt]
  exact hV_sob i

/-- Pure shift local Sobolev regularity when two Floer maps agree on a ball. -/
private theorem shift_local_sobolev {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {k : ℕ} {δ : ℝ}
    (m_from : FloerModelledDatum T p₁ q₁ k δ) (m_to : FloerModelledDatum T p₂ q₂ k δ)
    {m : ℕ} (shift : PlaneCoord)
    {U_to : Set PlaneCoord} (hU_to : IsOpen U_to)
    (hmap : ∀ z ∈ U_to, m_from.stage.map.outward true (z + shift) = m_to.stage.map.outward true z)
    {f : FloerAlong m_from.stage.includeData.1.raw} (hf : m_from.stage.includeData.1.raw.IsLocalSobolev m f)
    (P : FloerPatch m_to.stage.includeData.1.raw) {z₀ : PlaneCoord} (hzP : z₀ ∈ closure P.region) (hzU : z₀ ∈ U_to) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z₀ ∈ V ∧
      IsChartSobolevVec V m 2 (P.expr (fun z => f (z + shift))) := by
  have hsrc_open : IsOpen ((m_to.stage.map.outward true) ⁻¹'
      (extChartAt m_to.stage.includeData.1.raw.target.I P.base).source) :=
    (isOpen_extChartAt_source (I := m_to.stage.includeData.1.raw.target.I) P.base).preimage
      (Tube.outward_cont m_to.stage.map true)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hsrc_open.inter hU_to) z₀ ⟨P.inPatch hzP, hzU⟩
  let B : Set PlaneCoord := ball z₀ (r / 2)
  have hcl_sub : closure B ⊆ ((m_to.stage.map.outward true) ⁻¹'
      (extChartAt m_to.stage.includeData.1.raw.target.I P.base).source) ∩ U_to :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hball)
  let B_from : Set PlaneCoord := (fun z => z + shift) '' B
  have hB_from_eq : B_from = ball (z₀ + shift) (r / 2) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [B, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hz
    · intro hx
      refine ⟨x - shift, ?_, sub_add_cancel _ _⟩
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hsub : (x - shift) - z₀ = x - (z₀ + shift) := by abel
      rwa [hsub]
  have hP_from_in : m_from.stage.map.inPatch P.base B_from := by
    intro y hy
    rw [hB_from_eq, closure_ball _ (by positivity)] at hy
    have hz : y - shift ∈ closure B := by
      rw [closure_ball _ (by positivity), mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hy
      have hsub : (y - shift) - z₀ = y - (z₀ + shift) := by abel
      rwa [hsub]
    have hmem := hcl_sub hz
    have hpt : m_from.stage.map.outward true y = m_to.stage.map.outward true (y - shift) := by
      have := hmap (y - shift) hmem.2
      simpa [sub_add_cancel] using this
    rw [hpt]
    exact hmem.1
  let P_from : FloerPatch m_from.stage.includeData.1.raw :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := B_from
      isOpen_region := by rw [hB_from_eq]; exact isOpen_ball
      isCompact_closure := by
        rw [hB_from_eq, closure_ball _ (by positivity)]; exact isCompact_closedBall _ _
      inPatch := hP_from_in }
  refine ⟨B, isOpen_ball, mem_ball_self (by positivity), fun i => ?_⟩
  have hsh := isChartSobolev_comp_add_right (v := shift) (U := B) (hf P_from i)
  have heq : (fun z => P_from.expr f (z + shift) i) =ᵐ[volume.restrict B]
      (fun z => P.expr (fun z' => f (z' + shift)) z i) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hpt : m_from.stage.includeData.1.raw.liftMap (z + shift) = m_to.stage.includeData.1.raw.liftMap z :=
      hmap z (hcl_sub (subset_closure hz)).2
    dsimp only [FloerPatch.expr, P_from]
    rw [hpt]
    rfl
  obtain ⟨G, hG⟩ := hsh
  exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (hG ab hab).1, (hG ab hab).2⟩⟩

private lemma tubeTransport_congr {q : FloerEnd T} (A : FloerTube q) (t : FloerTime)
    {p₁ p₂ q₁ q₂ : T.M} (hp : p₁ = p₂) (hq : q₁ = q₂) (v : T.E) :
    tubeTransport A t p₁ q₁ v = tubeTransport A t p₂ q₂ v := by
  subst hp; subst hq; rfl

private lemma mfderiv_log_congr {q : FloerEnd T} (A : FloerTube q)
    {t₁ t₂ : FloerTime} {p₁ p₂ : T.M} {v₁ v₂ : T.E}
    (ht : t₁ = t₂) (hp : p₁ = p₂) (hv : v₁ = v₂) :
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) p₁ v₁ =
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) p₂ v₂ := by
  subst ht; subst hp; subst hv; rfl

end Helpers

/-! ### 2. `split₁`, `split₂`, and `recombine` -/

section TargetOps

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- The `∂_s`-component of `split₁` on `m₁`. -/
def split₁Dir1 (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  let y : PlaneCoord := z + !₂[0, L]
  floerStep (y 1) •
    if 1 ≤ y 1 then η y (planeDir 1)
    else tubeTransport A (z 0 : FloerTime) (d.glued.stage.map.outward true y)
      (m₁.stage.map.outward true z) (η y (planeDir 1))

/-- The `(0, 1)`-form representative of `split₁` on `m₁`. -/
def split₁Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) : FloerForms m₁.stage.includeData.1.raw :=
  fun z => mkAntiLinear (m₁.stage.path.J (z 1)) (m₁.stage.includeData.1.raw.liftMap z) (split₁Dir1 d A L η z)

/-- The `∂_s`-component of `split₂` on `m₂`. -/
def split₂Dir1 (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) (z : PlaneCoord) : T.E :=
  let y : PlaneCoord := z + !₂[0, -L]
  (1 - floerStep (y 1)) •
    if y 1 ≤ -1 then η y (planeDir 1)
    else tubeTransport A (z 0 : FloerTime) (d.glued.stage.map.outward true y)
      (m₂.stage.map.outward true z) (η y (planeDir 1))

/-- The `(0, 1)`-form representative of `split₂` on `m₂`. -/
def split₂Rep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η : FloerForms d.glued.stage.includeData.1.raw) : FloerForms m₂.stage.includeData.1.raw :=
  fun z => mkAntiLinear (m₂.stage.path.J (z 1)) (m₂.stage.includeData.1.raw.liftMap z) (split₂Dir1 d A L η z)

/-- First summand of `recombineDir1` on `d.glued` (from `m₁`). -/
def recombineDir1Left (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₁ : FloerForms m₁.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  floerCut (y 1 + 3) •
    if 1 ≤ y 1 then η₁ (y + !₂[0, -L]) (planeDir 1)
    else tubeTransport A (y 0 : FloerTime) (m₁.stage.map.outward true (y + !₂[0, -L]))
      (d.glued.stage.map.outward true y) (η₁ (y + !₂[0, -L]) (planeDir 1))

/-- Second summand of `recombineDir1` on `d.glued` (from `m₂`). -/
def recombineDir1Right (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₂ : FloerForms m₂.stage.includeData.1.raw) (y : PlaneCoord) : T.E :=
  floerCut (-(y 1) + 3) •
    if y 1 ≤ -1 then η₂ (y + !₂[0, L]) (planeDir 1)
    else tubeTransport A (y 0 : FloerTime) (m₂.stage.map.outward true (y + !₂[0, L]))
      (d.glued.stage.map.outward true y) (η₂ (y + !₂[0, L]) (planeDir 1))

/-- The `∂_s`-component of `recombine` on `d.glued`. -/
def recombineDir1 (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₁ : FloerForms m₁.stage.includeData.1.raw) (η₂ : FloerForms m₂.stage.includeData.1.raw)
    (y : PlaneCoord) : T.E :=
  recombineDir1Left d A L η₁ y + recombineDir1Right d A L η₂ y

/-- The `(0, 1)`-form representative of `recombine` on `d.glued`. -/
def recombineRep (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (η₁ : FloerForms m₁.stage.includeData.1.raw) (η₂ : FloerForms m₂.stage.includeData.1.raw) :
    FloerForms d.glued.stage.includeData.1.raw :=
  fun y => mkAntiLinear (d.glued.stage.path.J (y 1)) (d.glued.stage.includeData.1.raw.liftMap y)
    (recombineDir1 d A L η₁ η₂ y)

/-- Helper: `planeDir 0` shift leaves `(z 0 : FloerTime)` and `z 1` unchanged. -/
private theorem planeDir0_time (z : PlaneCoord) :
    ((z + planeDir 0) 0 : FloerTime) = (z 0 : FloerTime) := by
  have h0 : (z + planeDir 0) 0 = z 0 + 1 := by simp [planeDir]
  rw [h0]
  exact QuotientAddGroup.eq.mpr (by simp [AddSubgroup.mem_zmultiples_iff])

private theorem outward_true_periodic {p' q' : FloerEnd T} (u : FloerCylinderMap T p' q')
    (z : PlaneCoord) : u.outward true (z + planeDir 0) = u.outward true z := by
  change u.u (((z + planeDir 0) 0 : FloerTime), (z + planeDir 0) 1) = u.u ((z 0 : FloerTime), z 1)
  have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
  rw [planeDir0_time z, h1]

/-- `split₁Rep d A L η` lies in `m₁.tgt.choice.targetCarrier`. -/
theorem split₁Rep_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime))
    {η : FloerForms d.glued.stage.includeData.1.raw}
    (hη : η ∈ d.glued.tgt.choice.targetCarrier) :
    split₁Rep d A L η ∈ m₁.tgt.choice.targetCarrier := by
  refine mkAntiLinear_mem_targetCarrier m₁.tgt.choice ?_
  -- Build an adapted norm choice `c₁` for `m₁` matching `d.glued`'s positive tube
  let M : ℝ := max (max 2 (|L| + 2)) (max (d.glued.tgt.choice.cut + |L| + 2) (m₁.tgt.choice.cut + 2))
  have hM0 : 0 ≤ M := le_trans (by norm_num) ((le_max_left 2 _).trans (le_max_left _ _))
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt p q b) := fun b =>
    match b with
    | true => d.glued.tgt.choice.tube true
    | false => m₁.tgt.choice.tube false
  have hin : ∀ b : Bool, m₁.stage.map.inTube b (tubes b) M := by
    intro b z hz
    cases b with
    | true =>
      have h1 : 1 ≤ z 1 + L := by
        have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hcut : d.glued.tgt.choice.cut ≤ z 1 + L := by
        have : d.glued.tgt.choice.cut + |L| + 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hpt : m₁.stage.map.outward true z = d.glued.stage.map.outward true (z + !₂[0, L]) := by
        change m₁.stage.map.u ((z 0 : FloerTime), z 1) =
          d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
        have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
        have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
        rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
        congr 2; ring
      change m₁.stage.map.outward true z ∈ (d.glued.tgt.choice.tube true).image (z 0 : FloerTime)
      rw [hpt]
      have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
      rw [← h0]
      exact d.glued.tgt.choice.inTube true (z + !₂[0, L]) (by simp; linarith)
    | false =>
      have hcut : m₁.tgt.choice.cut ≤ z 1 := by
        have : m₁.tgt.choice.cut + 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      exact m₁.tgt.choice.inTube false z hcut
  obtain ⟨c₁, hcut₁, htube₁⟩ := mkAdaptedNormChoice m₁.stage.includeData.1 M hM0 tubes hin
  have hmem_c₁ : split₁Dir1 d A L η ∈ (componentSpace c₁).sub := by
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `IsPeriodicAE`
      have hsh : ∀ᵐ z : PlaneCoord, η (z + !₂[0, L] + planeDir 0) = η (z + !₂[0, L]) :=
        (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη.1
      filter_upwards [hsh] with z hz
      have hc : z + planeDir 0 + !₂[0, L] = z + !₂[0, L] + planeDir 0 := by abel
      have hy1 : (z + planeDir 0 + !₂[0, L]) 1 = (z + !₂[0, L]) 1 := by simp [planeDir]
      have hp1 : d.glued.stage.map.outward true (z + planeDir 0 + !₂[0, L]) =
          d.glued.stage.map.outward true (z + !₂[0, L]) := by rw [hc, outward_true_periodic]
      have hp2 : m₁.stage.map.outward true (z + planeDir 0) = m₁.stage.map.outward true z :=
        outward_true_periodic _ _
      simp only [split₁Dir1, hc, hy1, hz, planeDir0_time]
      congr 1; split_ifs
      · rfl
      · exact tubeTransport_congr A _ hp1 hp2 _
    · -- 2. `IsLocalSobolev (k - 1)`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z₀ hz₀ => ?_
      by_cases hneg : z₀ 1 + L < -1
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const)
            continuous_const) z₀ hneg
        refine ⟨ball z₀ r₀, isOpen_ball, mem_ball_self hr₀, ?_⟩
        refine isChartSobolev_zero_on ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        have hlt : z 1 + L ≤ -1 := by linarith [show z 1 + L < -1 from hball hz]
        simp [FloerPatch.expr, split₁Dir1, floerStep_zero_of_le_neg_one hlt]
      · by_cases hpos : 1 < z₀ 1 + L
        · let U : Set PlaneCoord := {z : PlaneCoord | 1 < z 1 + L}
          have hU : IsOpen U :=
            isOpen_lt continuous_const
              ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const)
          have hmap : ∀ z ∈ U,
              d.glued.stage.map.outward true (z + !₂[0, L]) = m₁.stage.map.outward true z := by
            intro z hz
            change d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) =
              m₁.stage.map.u ((z 0 : FloerTime), z 1)
            have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
            have h1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
            rw [h0, h1, hd.2.2.2.2.2.1 _ _ (le_of_lt hz)]
            congr 2; ring
          obtain ⟨V, hV_open, hzV, hV_sob⟩ :=
            shift_local_sobolev d.glued m₁ !₂[0, L] hU hmap (hη.2.2 1).1 P hz₀ hpos
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) z₀ ⟨hzV, hpos⟩
          refine ⟨ball z₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball z₀ ρ ⊆ V := fun z hz => (hball hz).1
          have heq : (fun z => P.expr (fun z' => η (z' + !₂[0, L]) (planeDir 1)) z i) =ᵐ[volume.restrict (ball z₀ ρ)]
              (fun z => P.expr (split₁Dir1 d A L η) z i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
            have h1 : 1 ≤ (z + !₂[0, L]) 1 := by simp; linarith [show 1 < z 1 + L from (hball hz).2]
            dsimp only [FloerPatch.expr, split₁Dir1]
            rw [if_pos h1, floerStep_one_of_one_le h1, one_smul]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
        · -- Middle neck: `-1 ≤ z₀ 1 + L ≤ 1`, hence `|z₀ 1 + L| < 3`
          have hz_mid : |z₀ 1 + L| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
          let U : Set PlaneCoord := {z : PlaneCoord | |z 1 + L| < 3}
          have hU : IsOpen U :=
            isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const).abs
              continuous_const
          have hin_to : ∀ z ∈ U, m₁.stage.map.outward true z ∈ A.image (z 0 : FloerTime) := by
            intro z hz
            have ht := (htube (z + !₂[0, L]) (by simp; exact le_of_lt hz)).1
            have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
            have h1 : (z + !₂[0, L]) 1 - L = z 1 := by simp
            rwa [h0, h1] at ht
          have hin_from : ∀ z ∈ U, d.glued.stage.map.outward true (z + !₂[0, L]) ∈ A.image (z 0 : FloerTime) := by
            intro z hz
            have ht := (htube (z + !₂[0, L]) (by simp; exact le_of_lt hz)).2.2
            have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
            change d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) ∈ A.image (z 0 : FloerTime)
            rw [h0]
            rwa [h0] at ht
          have ha : ContDiff ℝ ∞ (fun z : PlaneCoord => floerStep (z 1 + L)) :=
            contDiff_floerStep.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const)
          obtain ⟨V, hV_open, hzV, hV_sob⟩ :=
            transport_local_sobolev d.glued m₁ A (four_le_pred_order m₁.stage.includeData.1)
              (Nat.sub_le _ _) !₂[0, L] (by simp) hU hin_to hin_from ha (hη.2.2 1).1 P hz₀ hz_mid
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) z₀ ⟨hzV, hz_mid⟩
          refine ⟨ball z₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball z₀ ρ ⊆ V := fun z hz => (hball hz).1
          have heq : (fun z => P.expr (fun z' =>
              floerStep (z' 1 + L) • tubeTransport A (z' 0 : FloerTime)
                (d.glued.stage.map.outward true (z' + !₂[0, L]))
                (m₁.stage.map.outward true z')
                (η (z' + !₂[0, L]) (planeDir 1))) z i) =ᵐ[volume.restrict (ball z₀ ρ)]
              (fun z => P.expr (split₁Dir1 d A L η) z i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
            have hzU : z ∈ U := (hball hz).2
            have hy1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
            have hval : floerStep (z 1 + L) • tubeTransport A (z 0 : FloerTime)
                (d.glued.stage.map.outward true (z + !₂[0, L]))
                (m₁.stage.map.outward true z)
                (η (z + !₂[0, L]) (planeDir 1)) = split₁Dir1 d A L η z := by
              unfold split₁Dir1
              dsimp only
              rw [hy1]
              split_ifs with h1
              · have hmap : d.glued.stage.map.outward true (z + !₂[0, L]) = m₁.stage.map.outward true z := by
                  change d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) =
                    m₁.stage.map.u ((z 0 : FloerTime), z 1)
                  have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
                  rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
                  congr 2; ring
                rw [hmap, tubeTransport_self A (z 0 : FloerTime) (hin_to z hzU)]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · -- 3. `IsFloerTail (k - 1)`
      intro b
      cases b with
      | true =>
        rw [show c₁.tube true = d.glued.tgt.choice.tube true from congrFun htube₁ true]
        have htail_g := (hη.2.2 1).2 true
        have hNM : d.glued.tgt.choice.cut ≤ c₁.cut + L := by
          have : d.glued.tgt.choice.cut + |L| + 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
          linarith [hcut₁, le_abs_self L, neg_le_abs L]
        have hsh := isFloerTail_shift_any (c := L) hNM htail_g
        obtain ⟨G, hG, hlt⟩ := hsh
        refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
        refine (chartWeakDerivWord_congr (endStrip c₁.cut) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with z hz
        have h1 : 1 ≤ z 1 + L := by
          have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
          linarith [hcut₁, show c₁.cut < z 1 from hz, le_abs_self L, neg_le_abs L]
        have hy1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
        have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
        have hmap : m₁.stage.map.outward true z = d.glued.stage.map.outward true (z + !₂[0, L]) := by
          change m₁.stage.map.u ((z 0 : FloerTime), z 1) =
            d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
          rw [h0, hy1, hd.2.2.2.2.2.1 _ _ h1]
          congr 2; ring
        have hpt : m₁.stage.includeData.1.raw.tubeExpr true (d.glued.tgt.choice.tube true) (split₁Dir1 d A L η) z =
            d.glued.stage.includeData.1.raw.tubeExpr true (d.glued.tgt.choice.tube true)
              (fun y => η y (planeDir 1)) (z + !₂[0, L]) :=
          mfderiv_log_congr (d.glued.tgt.choice.tube true) (by rw [h0]) hmap (by
            dsimp only [split₁Dir1, reflectAt]
            simp only [↓reduceIte]
            rw [hy1, if_pos h1, floerStep_one_of_one_le h1, one_smul])
        exact congrFun hpt i
      | false =>
        refine isFloerTail_zero_on_strip fun z hz => ?_
        have hneg : (reflectAt false z + !₂[0, L]) 1 ≤ -1 := by
          have h1' : (reflectAt false z + !₂[0, L]) 1 = -(z 1) + L := by simp [reflectAt, planeDir]; ring
          have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
          linarith [h1', hcut₁, show c₁.cut < z 1 from hz, le_abs_self L, neg_le_abs L]
        have hval : split₁Dir1 d A L η (reflectAt false z) = 0 := by
          dsimp only [split₁Dir1]
          rw [floerStep_zero_of_le_neg_one hneg, zero_smul]
        change mfderiv _ _ ((c₁.tube false).log (z 0 : FloerTime))
            (m₁.stage.map.outward false z) (split₁Dir1 d A L η (reflectAt false z)) = 0
        rw [hval, map_zero]
  exact alongSet_change c₁ m₁.tgt.choice (k - 1) (four_le_pred_order m₁.stage.includeData.1)
    (Nat.sub_le _ _) hmem_c₁

/-- `split₂Rep d A L η` lies in `m₂.tgt.choice.targetCarrier`. -/
theorem split₂Rep_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime))
    {η : FloerForms d.glued.stage.includeData.1.raw}
    (hη : η ∈ d.glued.tgt.choice.targetCarrier) :
    split₂Rep d A L η ∈ m₂.tgt.choice.targetCarrier := by
  refine mkAntiLinear_mem_targetCarrier m₂.tgt.choice ?_
  let M : ℝ := max (max 2 (|L| + 2)) (max (d.glued.tgt.choice.cut + |L| + 2) (m₂.tgt.choice.cut + 2))
  have hM0 : 0 ≤ M := le_trans (by norm_num) ((le_max_left 2 _).trans (le_max_left _ _))
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt q r b) := fun b =>
    match b with
    | true => m₂.tgt.choice.tube true
    | false => d.glued.tgt.choice.tube false
  have hin : ∀ b : Bool, m₂.stage.map.inTube b (tubes b) M := by
    intro b z hz
    cases b with
    | true =>
      have hcut : m₂.tgt.choice.cut ≤ z 1 := by
        have : m₂.tgt.choice.cut + 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      exact m₂.tgt.choice.inTube true z hcut
    | false =>
      have h1 : -(z 1) - L ≤ -1 := by
        have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hcut : d.glued.tgt.choice.cut ≤ z 1 + L := by
        have : d.glued.tgt.choice.cut + |L| + 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hpt : m₂.stage.map.outward false z = d.glued.stage.map.outward false (z + !₂[0, L]) := by
        change m₂.stage.map.u ((z 0 : FloerTime), -(z 1)) =
          d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), -((z + !₂[0, L]) 1))
        have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
        have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
        rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ (by linarith)]
        congr 2; ring
      change m₂.stage.map.outward false z ∈ (d.glued.tgt.choice.tube false).image (z 0 : FloerTime)
      rw [hpt]
      have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
      rw [← h0]
      exact d.glued.tgt.choice.inTube false (z + !₂[0, L]) (by simp; linarith)
  obtain ⟨c₂, hcut₂, htube₂⟩ := mkAdaptedNormChoice m₂.stage.includeData.1 M hM0 tubes hin
  have hmem_c₂ : split₂Dir1 d A L η ∈ (componentSpace c₂).sub := by
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `IsPeriodicAE`
      have hsh : ∀ᵐ z : PlaneCoord, η (z + !₂[0, -L] + planeDir 0) = η (z + !₂[0, -L]) :=
        (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hη.1
      filter_upwards [hsh] with z hz
      have hc : z + planeDir 0 + !₂[0, -L] = z + !₂[0, -L] + planeDir 0 := by abel
      have hy1 : (z + planeDir 0 + !₂[0, -L]) 1 = (z + !₂[0, -L]) 1 := by simp [planeDir]
      have hp1 : d.glued.stage.map.outward true (z + planeDir 0 + !₂[0, -L]) =
          d.glued.stage.map.outward true (z + !₂[0, -L]) := by rw [hc, outward_true_periodic]
      have hp2 : m₂.stage.map.outward true (z + planeDir 0) = m₂.stage.map.outward true z :=
        outward_true_periodic _ _
      simp only [split₂Dir1, hc, hy1, hz, planeDir0_time]
      congr 1; split_ifs
      · rfl
      · exact tubeTransport_congr A _ hp1 hp2 _
    · -- 2. `IsLocalSobolev (k - 1)`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z₀ hz₀ => ?_
      by_cases hpos : 1 < z₀ 1 - L
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt continuous_const
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub continuous_const)) z₀ hpos
        refine ⟨ball z₀ r₀, isOpen_ball, mem_ball_self hr₀, ?_⟩
        refine isChartSobolev_zero_on ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        have hge : 1 ≤ z 1 + -L := by linarith [show 1 < z 1 - L from hball hz]
        simp [FloerPatch.expr, split₂Dir1, floerStep_one_of_one_le hge]
      · by_cases hneg : z₀ 1 - L < -1
        · let U : Set PlaneCoord := {z : PlaneCoord | z 1 - L < -1}
          have hU : IsOpen U :=
            isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub continuous_const)
              continuous_const
          have hmap : ∀ z ∈ U,
              d.glued.stage.map.outward true (z + !₂[0, -L]) = m₂.stage.map.outward true z := by
            intro z hz
            change d.glued.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) =
              m₂.stage.map.u ((z 0 : FloerTime), z 1)
            have h0 : (z + !₂[0, -L]) 0 = z 0 := by simp
            have h1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
            rw [h0, h1, hd.2.2.2.2.2.2.1 _ _ (le_of_lt hz)]
            congr 2; ring
          obtain ⟨V, hV_open, hzV, hV_sob⟩ :=
            shift_local_sobolev d.glued m₂ !₂[0, -L] hU hmap (hη.2.2 1).1 P hz₀ hneg
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) z₀ ⟨hzV, hneg⟩
          refine ⟨ball z₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball z₀ ρ ⊆ V := fun z hz => (hball hz).1
          have heq : (fun z => P.expr (fun z' => η (z' + !₂[0, -L]) (planeDir 1)) z i) =ᵐ[volume.restrict (ball z₀ ρ)]
              (fun z => P.expr (split₂Dir1 d A L η) z i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
            have h1 : (z + !₂[0, -L]) 1 ≤ -1 := by simp; linarith [show z 1 - L < -1 from (hball hz).2]
            dsimp only [FloerPatch.expr, split₂Dir1]
            rw [if_pos h1, floerStep_zero_of_le_neg_one h1, sub_zero, one_smul]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
        · have hz_mid : |z₀ 1 - L| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
          let U : Set PlaneCoord := {z : PlaneCoord | |z 1 - L| < 3}
          have hU : IsOpen U :=
            isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub continuous_const).abs
              continuous_const
          have hin_to : ∀ z ∈ U, m₂.stage.map.outward true z ∈ A.image (z 0 : FloerTime) := by
            intro z hz
            have ht := (htube (z + !₂[0, -L]) (by simp [← sub_eq_add_neg]; exact le_of_lt hz)).2.1
            have h0 : (z + !₂[0, -L]) 0 = z 0 := by simp
            have h1 : (z + !₂[0, -L]) 1 + L = z 1 := by simp
            rwa [h0, h1] at ht
          have hin_from : ∀ z ∈ U, d.glued.stage.map.outward true (z + !₂[0, -L]) ∈ A.image (z 0 : FloerTime) := by
            intro z hz
            have ht := (htube (z + !₂[0, -L]) (by simp [← sub_eq_add_neg]; exact le_of_lt hz)).2.2
            have h0 : (z + !₂[0, -L]) 0 = z 0 := by simp
            change d.glued.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) ∈ A.image (z 0 : FloerTime)
            rw [h0]
            rwa [h0] at ht
          have ha : ContDiff ℝ ∞ (fun z : PlaneCoord => 1 - floerStep (z 1 - L)) :=
            contDiff_const.sub (contDiff_floerStep.comp
              ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))
          obtain ⟨V, hV_open, hzV, hV_sob⟩ :=
            transport_local_sobolev d.glued m₂ A (four_le_pred_order m₂.stage.includeData.1)
              (Nat.sub_le _ _) !₂[0, -L] (by simp) hU hin_to hin_from ha (hη.2.2 1).1 P hz₀ hz_mid
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) z₀ ⟨hzV, hz_mid⟩
          refine ⟨ball z₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball z₀ ρ ⊆ V := fun z hz => (hball hz).1
          have heq : (fun z => P.expr (fun z' =>
              (1 - floerStep (z' 1 - L)) • tubeTransport A (z' 0 : FloerTime)
                (d.glued.stage.map.outward true (z' + !₂[0, -L]))
                (m₂.stage.map.outward true z')
                (η (z' + !₂[0, -L]) (planeDir 1))) z i) =ᵐ[volume.restrict (ball z₀ ρ)]
              (fun z => P.expr (split₂Dir1 d A L η) z i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
            have hzU : z ∈ U := (hball hz).2
            have hy1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
            have hval : (1 - floerStep (z 1 - L)) • tubeTransport A (z 0 : FloerTime)
                (d.glued.stage.map.outward true (z + !₂[0, -L]))
                (m₂.stage.map.outward true z)
                (η (z + !₂[0, -L]) (planeDir 1)) = split₂Dir1 d A L η z := by
              unfold split₂Dir1
              dsimp only
              rw [hy1]
              split_ifs with h1
              · have hmap : d.glued.stage.map.outward true (z + !₂[0, -L]) = m₂.stage.map.outward true z := by
                  change d.glued.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) =
                    m₂.stage.map.u ((z 0 : FloerTime), z 1)
                  have h0 : (z + !₂[0, -L]) 0 = z 0 := by simp
                  rw [h0, hy1, hd.2.2.2.2.2.2.1 _ _ h1]
                  congr 2; ring
                rw [hmap, tubeTransport_self A (z 0 : FloerTime) (hin_to z hzU)]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · -- 3. `IsFloerTail (k - 1)`
      intro b
      cases b with
      | true =>
        refine isFloerTail_zero_on_strip fun z hz => ?_
        have hpos : 1 ≤ (z + !₂[0, -L]) 1 := by
          have h1' : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
          have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
          linarith [h1', hcut₂, show c₂.cut < z 1 from hz, le_abs_self L, neg_le_abs L]
        have hval : split₂Dir1 d A L η z = 0 := by
          dsimp only [split₂Dir1]
          rw [floerStep_one_of_one_le hpos, sub_self, zero_smul]
        change mfderiv _ _ ((c₂.tube true).log (z 0 : FloerTime))
            (m₂.stage.map.outward true z) (split₂Dir1 d A L η z) = 0
        rw [hval, map_zero]
      | false =>
        rw [show c₂.tube false = d.glued.tgt.choice.tube false from congrFun htube₂ false]
        have htail_g := (hη.2.2 1).2 false
        have hNM : d.glued.tgt.choice.cut ≤ c₂.cut + L := by
          have : d.glued.tgt.choice.cut + |L| + 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
          linarith [hcut₂, le_abs_self L, neg_le_abs L]
        have hsh := isFloerTail_shift_any (c := L) hNM htail_g
        obtain ⟨G, hG, hlt⟩ := hsh
        refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
        refine (chartWeakDerivWord_congr (endStrip c₂.cut) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with z hz
        have h1 : -(z 1) - L ≤ -1 := by
          have : |L| + 2 ≤ M := (le_max_right (2 : ℝ) _).trans (le_max_left _ _)
          linarith [hcut₂, show c₂.cut < z 1 from hz, le_abs_self L, neg_le_abs L]
        have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
        have href : reflectAt false z + !₂[0, -L] = reflectAt false (z + !₂[0, L]) := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have href1 : (reflectAt false z + !₂[0, -L]) 1 = -(z 1) - L := by
          simp [reflectAt, planeDir]; ring
        have hmap : m₂.stage.map.outward false z = d.glued.stage.map.outward false (z + !₂[0, L]) := by
          change m₂.stage.map.u ((z 0 : FloerTime), -(z 1)) =
            d.glued.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), -((z + !₂[0, L]) 1))
          have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
          rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ (by linarith)]
          congr 2; ring
        have hpt : m₂.stage.includeData.1.raw.tubeExpr false (d.glued.tgt.choice.tube false) (split₂Dir1 d A L η) z =
            d.glued.stage.includeData.1.raw.tubeExpr false (d.glued.tgt.choice.tube false)
              (fun y => η y (planeDir 1)) (z + !₂[0, L]) :=
          mfderiv_log_congr (d.glued.tgt.choice.tube false) (by rw [h0]) hmap (by
            dsimp only [split₂Dir1]
            rw [href1, if_pos h1, floerStep_zero_of_le_neg_one h1, sub_zero, one_smul, href])
        exact congrFun hpt i
  exact alongSet_change c₂ m₂.tgt.choice (k - 1) (four_le_pred_order m₂.stage.includeData.1)
    (Nat.sub_le _ _) hmem_c₂

/-- `recombineRep d A L η₁ η₂` lies in `d.glued.tgt.choice.targetCarrier`. -/
theorem recombineRep_mem (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime))
    {η₁ : FloerForms m₁.stage.includeData.1.raw} {η₂ : FloerForms m₂.stage.includeData.1.raw}
    (hη₁ : η₁ ∈ m₁.tgt.choice.targetCarrier) (hη₂ : η₂ ∈ m₂.tgt.choice.targetCarrier) :
    recombineRep d A L η₁ η₂ ∈ d.glued.tgt.choice.targetCarrier := by
  refine mkAntiLinear_mem_targetCarrier d.glued.tgt.choice ?_
  let M : ℝ := max (max 3 (|L| + 3)) (max (m₁.tgt.choice.cut + |L| + 3) (m₂.tgt.choice.cut + |L| + 3))
  have hM0 : 0 ≤ M := le_trans (by norm_num) ((le_max_left 3 _).trans (le_max_left _ _))
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt p r b) := fun b =>
    match b with
    | true => m₁.tgt.choice.tube true
    | false => m₂.tgt.choice.tube false
  have hin : ∀ b : Bool, d.glued.stage.map.inTube b (tubes b) M := by
    intro b y hy
    cases b with
    | true =>
      have h1 : 1 ≤ y 1 := by
        have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
        linarith
      have hcut : m₁.tgt.choice.cut ≤ y 1 - L := by
        have : m₁.tgt.choice.cut + |L| + 3 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hpt : d.glued.stage.map.outward true y = m₁.stage.map.outward true (y + !₂[0, -L]) := by
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
      change d.glued.stage.map.outward true y ∈ (m₁.tgt.choice.tube true).image (y 0 : FloerTime)
      rw [hpt]
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      rw [← h0]
      exact m₁.tgt.choice.inTube true (y + !₂[0, -L]) (by simp; linarith)
    | false =>
      have h1 : -(y 1) ≤ -1 := by
        have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
        linarith
      have hcut : m₂.tgt.choice.cut ≤ y 1 - L := by
        have : m₂.tgt.choice.cut + |L| + 3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith [le_abs_self L, neg_le_abs L]
      have hpt : d.glued.stage.map.outward false y = m₂.stage.map.outward false (y + !₂[0, -L]) := by
        change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
          m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ h1]
        congr 2; ring
      change d.glued.stage.map.outward false y ∈ (m₂.tgt.choice.tube false).image (y 0 : FloerTime)
      rw [hpt]
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      rw [← h0]
      exact m₂.tgt.choice.inTube false (y + !₂[0, -L]) (by simp; linarith)
  obtain ⟨cg, hcutg, htubeg⟩ := mkAdaptedNormChoice d.glued.stage.includeData.1 M hM0 tubes hin
  -- Prove membership separately for `recombineDir1Left` and `recombineDir1Right` in `(componentSpace cg).sub`
  have hleft : recombineDir1Left d A L η₁ ∈ (componentSpace cg).sub := by
    refine ⟨?_, ?_, ?_⟩
    · have hsh : ∀ᵐ y : PlaneCoord, η₁ (y + !₂[0, -L] + planeDir 0) = η₁ (y + !₂[0, -L]) :=
        (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hη₁.1
      filter_upwards [hsh] with y hy
      have hc : y + planeDir 0 + !₂[0, -L] = y + !₂[0, -L] + planeDir 0 := by abel
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hp1 : m₁.stage.map.outward true (y + planeDir 0 + !₂[0, -L]) =
          m₁.stage.map.outward true (y + !₂[0, -L]) := by rw [hc, outward_true_periodic]
      have hp2 : d.glued.stage.map.outward true (y + planeDir 0) = d.glued.stage.map.outward true y :=
        outward_true_periodic _ _
      simp only [recombineDir1Left, hc, hy1, hy, planeDir0_time]
      congr 1; split_ifs
      · rfl
      · exact tubeTransport_congr A _ hp1 hp2 _
    · intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hneg : y₀ 1 < -2
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const) y₀ hneg
        refine ⟨ball y₀ r₀, isOpen_ball, mem_ball_self hr₀, isChartSobolev_zero_on ?_⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hle : y 1 + 3 ≤ 1 := by linarith [show y 1 < -2 from hball hy]
        simp [FloerPatch.expr, recombineDir1Left, floerCut_zero_of_le_one hle]
      · by_cases hpos : 1 < y₀ 1
        · let U : Set PlaneCoord := {y : PlaneCoord | 1 < y 1}
          have hU : IsOpen U :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
          have hmap : ∀ y ∈ U,
              m₁.stage.map.outward true (y + !₂[0, -L]) = d.glued.stage.map.outward true y := by
            intro y hy
            change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
            rw [h0, h1, hd.2.2.2.2.2.1 _ _ (le_of_lt hy)]
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            shift_local_sobolev m₁ d.glued !₂[0, -L] hU hmap (hη₁.2.2 1).1 P hy₀ hpos
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hpos⟩
          refine ⟨ball y₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' => η₁ (y' + !₂[0, -L]) (planeDir 1)) y i) =ᵐ[volume.restrict (ball y₀ ρ)]
              (fun y => P.expr (recombineDir1Left d A L η₁) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have h1 : 1 ≤ y 1 := le_of_lt (hball hy).2
            dsimp only [FloerPatch.expr, recombineDir1Left]
            rw [if_pos h1, floerCut_one_of_two_le (by linarith : 2 ≤ y 1 + 3), one_smul]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
        · have hy_mid : |y₀ 1| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
          let U : Set PlaneCoord := {y : PlaneCoord | |y 1| < 3}
          have hU : IsOpen U :=
            isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
          have hin_to : ∀ y ∈ U, d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) :=
            fun y hy => (htube y (le_of_lt hy)).2.2
          have hin_from : ∀ y ∈ U, m₁.stage.map.outward true (y + !₂[0, -L]) ∈ A.image (y 0 : FloerTime) := by
            intro y hy
            have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
            change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
            rw [h0, h1]
            exact (htube y (le_of_lt hy)).1
          have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (y 1 + 3)) :=
            contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.add contDiff_const)
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            transport_local_sobolev m₁ d.glued A (four_le_pred_order d.glued.stage.includeData.1)
              (Nat.sub_le _ _) !₂[0, -L] (by simp) hU hin_to hin_from ha (hη₁.2.2 1).1 P hy₀ hy_mid
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hy_mid⟩
          refine ⟨ball y₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' =>
              floerCut (y' 1 + 3) • tubeTransport A (y' 0 : FloerTime)
                (m₁.stage.map.outward true (y' + !₂[0, -L]))
                (d.glued.stage.map.outward true y')
                (η₁ (y' + !₂[0, -L]) (planeDir 1))) y i) =ᵐ[volume.restrict (ball y₀ ρ)]
              (fun y => P.expr (recombineDir1Left d A L η₁) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hyU : y ∈ U := (hball hy).2
            have hval : floerCut (y 1 + 3) • tubeTransport A (y 0 : FloerTime)
                (m₁.stage.map.outward true (y + !₂[0, -L]))
                (d.glued.stage.map.outward true y)
                (η₁ (y + !₂[0, -L]) (planeDir 1)) = recombineDir1Left d A L η₁ y := by
              unfold recombineDir1Left
              split_ifs with h1
              · have hmap : m₁.stage.map.outward true (y + !₂[0, -L]) = d.glued.stage.map.outward true y := by
                  change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) =
                    d.glued.stage.map.u ((y 0 : FloerTime), y 1)
                  have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
                  have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
                  rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
                rw [hmap, tubeTransport_self A (y 0 : FloerTime) (hin_to y hyU)]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · intro b
      cases b with
      | true =>
        rw [show cg.tube true = m₁.tgt.choice.tube true from congrFun htubeg true]
        have hNM : m₁.tgt.choice.cut ≤ cg.cut + (-L) := by
          have : m₁.tgt.choice.cut + |L| + 3 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
          linarith [hcutg, le_abs_self L, neg_le_abs L]
        obtain ⟨G, hG, hlt⟩ := isFloerTail_shift_any (c := -L) hNM ((hη₁.2.2 1).2 true)
        refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
        refine (chartWeakDerivWord_congr (endStrip cg.cut) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
        have h1 : 1 ≤ y 1 := by
          have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
          linarith [hcutg, show cg.cut < y 1 from hy]
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        have hmap : d.glued.stage.map.outward true y = m₁.stage.map.outward true (y + !₂[0, -L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
          rw [h0, h1', hd.2.2.2.2.2.1 _ _ h1]
        have hpt : d.glued.stage.includeData.1.raw.tubeExpr true (m₁.tgt.choice.tube true) (recombineDir1Left d A L η₁) y =
            m₁.stage.includeData.1.raw.tubeExpr true (m₁.tgt.choice.tube true)
              (fun z => η₁ z (planeDir 1)) (y + !₂[0, -L]) :=
          mfderiv_log_congr (m₁.tgt.choice.tube true) (by rw [h0]) hmap (by
            dsimp only [recombineDir1Left, reflectAt]
            simp only [↓reduceIte]
            rw [if_pos h1, floerCut_one_of_two_le (by linarith : 2 ≤ y 1 + 3), one_smul])
        exact congrFun hpt i
      | false =>
        refine isFloerTail_zero_on_strip fun y hy => ?_
        have hle : (reflectAt false y) 1 + 3 ≤ 1 := by
          have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
          linarith [hcutg, show cg.cut < y 1 from hy, h1]
        change mfderiv _ _ ((cg.tube false).log (y 0 : FloerTime))
            (d.glued.stage.map.outward false y) (recombineDir1Left d A L η₁ (reflectAt false y)) = 0
        simp [recombineDir1Left, floerCut_zero_of_le_one hle]
  have hright : recombineDir1Right d A L η₂ ∈ (componentSpace cg).sub := by
    refine ⟨?_, ?_, ?_⟩
    · have hsh : ∀ᵐ y : PlaneCoord, η₂ (y + !₂[0, L] + planeDir 0) = η₂ (y + !₂[0, L]) :=
        (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη₂.1
      filter_upwards [hsh] with y hy
      have hc : y + planeDir 0 + !₂[0, L] = y + !₂[0, L] + planeDir 0 := by abel
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hp1 : m₂.stage.map.outward true (y + planeDir 0 + !₂[0, L]) =
          m₂.stage.map.outward true (y + !₂[0, L]) := by rw [hc, outward_true_periodic]
      have hp2 : d.glued.stage.map.outward true (y + planeDir 0) = d.glued.stage.map.outward true y :=
        outward_true_periodic _ _
      simp only [recombineDir1Right, hc, hy1, hy, planeDir0_time]
      congr 1; split_ifs
      · rfl
      · exact tubeTransport_congr A _ hp1 hp2 _
    · intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hpos : 2 < y₀ 1
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous) y₀ hpos
        refine ⟨ball y₀ r₀, isOpen_ball, mem_ball_self hr₀, isChartSobolev_zero_on ?_⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hle : -(y 1) + 3 ≤ 1 := by linarith [show 2 < y 1 from hball hy]
        simp [FloerPatch.expr, recombineDir1Right, floerCut_zero_of_le_one hle]
      · by_cases hneg : y₀ 1 < -1
        · let U : Set PlaneCoord := {y : PlaneCoord | y 1 < -1}
          have hU : IsOpen U :=
            isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
          have hmap : ∀ y ∈ U,
              m₂.stage.map.outward true (y + !₂[0, L]) = d.glued.stage.map.outward true y := by
            intro y hy
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
              d.glued.stage.map.u ((y 0 : FloerTime), y 1)
            have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
            rw [h0, h1, hd.2.2.2.2.2.2.1 _ _ (le_of_lt hy)]
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            shift_local_sobolev m₂ d.glued !₂[0, L] hU hmap (hη₂.2.2 1).1 P hy₀ hneg
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hneg⟩
          refine ⟨ball y₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' => η₂ (y' + !₂[0, L]) (planeDir 1)) y i) =ᵐ[volume.restrict (ball y₀ ρ)]
              (fun y => P.expr (recombineDir1Right d A L η₂) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have h1 : y 1 ≤ -1 := le_of_lt (hball hy).2
            dsimp only [FloerPatch.expr, recombineDir1Right]
            rw [if_pos h1, floerCut_one_of_two_le (by linarith : 2 ≤ -(y 1) + 3), one_smul]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
        · have hy_mid : |y₀ 1| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
          let U : Set PlaneCoord := {y : PlaneCoord | |y 1| < 3}
          have hU : IsOpen U :=
            isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
          have hin_to : ∀ y ∈ U, d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) :=
            fun y hy => (htube y (le_of_lt hy)).2.2
          have hin_from : ∀ y ∈ U, m₂.stage.map.outward true (y + !₂[0, L]) ∈ A.image (y 0 : FloerTime) := by
            intro y hy
            have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
            rw [h0, h1]
            exact (htube y (le_of_lt hy)).2.1
          have ha : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (-(y 1) + 3)) :=
            contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg.add contDiff_const)
          obtain ⟨V, hV_open, hyV, hV_sob⟩ :=
            transport_local_sobolev m₂ d.glued A (four_le_pred_order d.glued.stage.includeData.1)
              (Nat.sub_le _ _) !₂[0, L] (by simp) hU hin_to hin_from ha (hη₂.2.2 1).1 P hy₀ hy_mid
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hV_open.inter hU) y₀ ⟨hyV, hy_mid⟩
          refine ⟨ball y₀ ρ, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hV_sob i
          have hsubV : ball y₀ ρ ⊆ V := fun y hy => (hball hy).1
          have heq : (fun y => P.expr (fun y' =>
              floerCut (-(y' 1) + 3) • tubeTransport A (y' 0 : FloerTime)
                (m₂.stage.map.outward true (y' + !₂[0, L]))
                (d.glued.stage.map.outward true y')
                (η₂ (y' + !₂[0, L]) (planeDir 1))) y i) =ᵐ[volume.restrict (ball y₀ ρ)]
              (fun y => P.expr (recombineDir1Right d A L η₂) y i) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hyU : y ∈ U := (hball hy).2
            have hval : floerCut (-(y 1) + 3) • tubeTransport A (y 0 : FloerTime)
                (m₂.stage.map.outward true (y + !₂[0, L]))
                (d.glued.stage.map.outward true y)
                (η₂ (y + !₂[0, L]) (planeDir 1)) = recombineDir1Right d A L η₂ y := by
              unfold recombineDir1Right
              split_ifs with h1
              · have hmap : m₂.stage.map.outward true (y + !₂[0, L]) = d.glued.stage.map.outward true y := by
                  change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
                    d.glued.stage.map.u ((y 0 : FloerTime), y 1)
                  have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
                  have h1' : (y + !₂[0, L]) 1 = y 1 + L := by simp
                  rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ h1]
                rw [hmap, tubeTransport_self A (y 0 : FloerTime) (hin_to y hyU)]
                rfl
              · rfl
            dsimp only [FloerPatch.expr]
            rw [hval]
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ heq.symm _).2 (word_restrict isOpen_ball hV_open hsubV _ _ _ (hG ab hab).1),
             (hG ab hab).2.mono_measure (Measure.restrict_mono hsubV le_rfl)⟩⟩
    · intro b
      cases b with
      | true =>
        refine isFloerTail_zero_on_strip fun y hy => ?_
        have hle : -(y 1) + 3 ≤ 1 := by
          have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
          linarith [hcutg, show cg.cut < y 1 from hy]
        change mfderiv _ _ ((cg.tube true).log (y 0 : FloerTime))
            (d.glued.stage.map.outward true y) (recombineDir1Right d A L η₂ y) = 0
        simp [recombineDir1Right, floerCut_zero_of_le_one hle]
      | false =>
        rw [show cg.tube false = m₂.tgt.choice.tube false from congrFun htubeg false]
        have hNM : m₂.tgt.choice.cut ≤ cg.cut + (-L) := by
          have : m₂.tgt.choice.cut + |L| + 3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
          linarith [hcutg, le_abs_self L, neg_le_abs L]
        obtain ⟨G, hG, hlt⟩ := isFloerTail_shift_any (c := -L) hNM ((hη₂.2.2 1).2 false)
        refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
        refine (chartWeakDerivWord_congr (endStrip cg.cut) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
        have h1 : -(y 1) ≤ -1 := by
          have : (3 : ℝ) ≤ M := (le_max_left (3 : ℝ) _).trans (le_max_left _ _)
          linarith [hcutg, show cg.cut < y 1 from hy]
        have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
        have href : reflectAt false y + !₂[0, L] = reflectAt false (y + !₂[0, -L]) := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have href1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hmap : d.glued.stage.map.outward false y = m₂.stage.map.outward false (y + !₂[0, -L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), -((y + !₂[0, -L]) 1))
          have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
          rw [h0, h1', hd.2.2.2.2.2.2.1 _ _ h1]
          congr 2; ring
        have hpt : d.glued.stage.includeData.1.raw.tubeExpr false (m₂.tgt.choice.tube false) (recombineDir1Right d A L η₂) y =
            m₂.stage.includeData.1.raw.tubeExpr false (m₂.tgt.choice.tube false)
              (fun z => η₂ z (planeDir 1)) (y + !₂[0, -L]) :=
          mfderiv_log_congr (m₂.tgt.choice.tube false) (by rw [h0]) hmap (by
            dsimp only [recombineDir1Right]
            rw [href1, if_pos h1, floerCut_one_of_two_le (by linarith : 2 ≤ -(-(y 1)) + 3), one_smul, href])
        exact congrFun hpt i
  have hsum : recombineDir1 d A L η₁ η₂ ∈ (componentSpace cg).sub :=
    (componentSpace cg).sub.add_mem hleft hright
  exact alongSet_change cg d.glued.tgt.choice (k - 1) (four_le_pred_order d.glued.stage.includeData.1)
    (Nat.sub_le _ _) hsum

/-- Pointwise identity: `recombineDir1 (split₁Rep η) (split₂Rep η) y = η y (planeDir 1)`. -/
theorem recombineDir1_split (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime))
    (η : FloerForms d.glued.stage.includeData.1.raw) (y : PlaneCoord) :
    recombineDir1 d A L (split₁Rep d A L η) (split₂Rep d A L η) y = η y (planeDir 1) := by
  have hs1 : ∀ z, split₁Rep d A L η z (planeDir 1) = split₁Dir1 d A L η z :=
    fun z => mkAntiLinear_dir1 _ _ _
  have hs2 : ∀ z, split₂Rep d A L η z (planeDir 1) = split₂Dir1 d A L η z :=
    fun z => mkAntiLinear_dir1 _ _ _
  have hL_cancel : y + !₂[0, -L] + !₂[0, L] = y := by ext j; fin_cases j <;> simp
  have hR_cancel : y + !₂[0, L] + !₂[0, -L] = y := by ext j; fin_cases j <;> simp
  have h0L : (y + !₂[0, -L]) 0 = y 0 := by simp
  have h0R : (y + !₂[0, L]) 0 = y 0 := by simp
  unfold recombineDir1 recombineDir1Left recombineDir1Right
  rw [hs1, hs2]
  by_cases hge1 : 1 ≤ y 1
  · have hcut1 : floerCut (y 1 + 3) = 1 := floerCut_one_of_two_le (by linarith)
    have hstep1 : floerStep (y 1) = 1 := floerStep_one_of_one_le hge1
    have hleft : floerCut (y 1 + 3) • (if 1 ≤ y 1 then split₁Dir1 d A L η (y + !₂[0, -L]) else
        tubeTransport A (y 0 : FloerTime) (m₁.stage.map.outward true (y + !₂[0, -L]))
          (d.glued.stage.map.outward true y) (split₁Dir1 d A L η (y + !₂[0, -L]))) =
        η y (planeDir 1) := by
      simp [hcut1, if_pos hge1, split₁Dir1, hL_cancel, hstep1]
    have hright : floerCut (-(y 1) + 3) • (if y 1 ≤ -1 then split₂Dir1 d A L η (y + !₂[0, L]) else
        tubeTransport A (y 0 : FloerTime) (m₂.stage.map.outward true (y + !₂[0, L]))
          (d.glued.stage.map.outward true y) (split₂Dir1 d A L η (y + !₂[0, L]))) = 0 := by
      have h0 : split₂Dir1 d A L η (y + !₂[0, L]) = 0 := by
        simp [split₂Dir1, hR_cancel, hstep1]
      simp [h0]
    rw [hleft, hright, add_zero]
  · by_cases hle1 : y 1 ≤ -1
    · have hcut2 : floerCut (-(y 1) + 3) = 1 := floerCut_one_of_two_le (by linarith)
      have hstep0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one hle1
      have hleft : floerCut (y 1 + 3) • (if 1 ≤ y 1 then split₁Dir1 d A L η (y + !₂[0, -L]) else
          tubeTransport A (y 0 : FloerTime) (m₁.stage.map.outward true (y + !₂[0, -L]))
            (d.glued.stage.map.outward true y) (split₁Dir1 d A L η (y + !₂[0, -L]))) = 0 := by
        have h0 : split₁Dir1 d A L η (y + !₂[0, -L]) = 0 := by
          simp [split₁Dir1, hL_cancel, hstep0]
        simp [h0]
      have hright : floerCut (-(y 1) + 3) • (if y 1 ≤ -1 then split₂Dir1 d A L η (y + !₂[0, L]) else
          tubeTransport A (y 0 : FloerTime) (m₂.stage.map.outward true (y + !₂[0, L]))
            (d.glued.stage.map.outward true y) (split₂Dir1 d A L η (y + !₂[0, L]))) =
          η y (planeDir 1) := by
        simp [hcut2, if_pos hle1, split₂Dir1, hR_cancel, hstep0]
      rw [hleft, hright, zero_add]
    · have habs : |y 1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
      have ht := htube y habs
      have h1_in : m₁.stage.map.outward true (y + !₂[0, -L]) ∈ A.image (y 0 : FloerTime) := by
        change m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1) ∈ A.image (y 0 : FloerTime)
        have h1' : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        rw [h0L, h1']; exact ht.1
      have h2_in : m₂.stage.map.outward true (y + !₂[0, L]) ∈ A.image (y 0 : FloerTime) := by
        change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈ A.image (y 0 : FloerTime)
        have h1' : (y + !₂[0, L]) 1 = y 1 + L := by simp
        rw [h0R, h1']; exact ht.2.1
      have hg_in : d.glued.stage.map.outward true y ∈ A.image (y 0 : FloerTime) := ht.2.2
      have hcut1 : floerCut (y 1 + 3) = 1 := floerCut_one_of_two_le (by linarith)
      have hcut2 : floerCut (-(y 1) + 3) = 1 := floerCut_one_of_two_le (by linarith)
      rw [hcut1, hcut2, one_smul, one_smul, if_neg hge1, if_neg hle1]
      simp only [split₁Dir1, split₂Dir1, hL_cancel, hR_cancel, h0L, h0R, if_neg hge1, if_neg hle1,
        _root_.map_smul]
      have hc1 : tubeTransport A (y 0 : FloerTime) (m₁.stage.map.outward true (y + !₂[0, -L]))
          (d.glued.stage.map.outward true y)
          (tubeTransport A (y 0 : FloerTime) (d.glued.stage.map.outward true y)
            (m₁.stage.map.outward true (y + !₂[0, -L])) (η y (planeDir 1))) = η y (planeDir 1) := by
        have hcomp := tubeTransport_comp A (y 0 : FloerTime) (d.glued.stage.map.outward true y) h1_in
          (d.glued.stage.map.outward true y)
        have hself := tubeTransport_self A (y 0 : FloerTime) hg_in
        have := ContinuousLinearMap.ext_iff.mp (hcomp.trans hself) (η y (planeDir 1))
        simpa using this
      have hc2 : tubeTransport A (y 0 : FloerTime) (m₂.stage.map.outward true (y + !₂[0, L]))
          (d.glued.stage.map.outward true y)
          (tubeTransport A (y 0 : FloerTime) (d.glued.stage.map.outward true y)
            (m₂.stage.map.outward true (y + !₂[0, L])) (η y (planeDir 1))) = η y (planeDir 1) := by
        have hcomp := tubeTransport_comp A (y 0 : FloerTime) (d.glued.stage.map.outward true y) h2_in
          (d.glued.stage.map.outward true y)
        have hself := tubeTransport_self A (y 0 : FloerTime) hg_in
        have := ContinuousLinearMap.ext_iff.mp (hcomp.trans hself) (η y (planeDir 1))
        simpa using this
      rw [hL_cancel, hR_cancel, hc1, hc2, ← add_smul]
      simp

/-- Continuous linear map `split₁ : d.glued.Y →L[ℝ] m₁.Y` with representative `split₁Rep`. -/
theorem exists_split₁ (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)) :
    ∃ S₁ : d.glued.Y →L[ℝ] m₁.Y,
      ∀ (y : d.glued.Y) (η : FloerForms d.glued.stage.includeData.1.raw),
        d.glued.tgt.rel y η → m₁.tgt.rel (S₁ y) (split₁Rep d A L η) := by
  have hex : ∀ y : d.glued.Y, ∃ w : m₁.Y, ∀ η, d.glued.tgt.rel y η →
      m₁.tgt.rel w (split₁Rep d A L η) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := d.glued.tgt.isRealization.exists_rep y
    have hm₀ := split₁Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η₀ hη₀)
    obtain ⟨w, hw⟩ := m₁.tgt.isRealization.surj _ hm₀
    refine ⟨w, fun η hη => ?_⟩
    have hae := FloerOperatorBound.target_rep_ae d.glued.tgt hη hη₀
    have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae
    have hm := split₁Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η hη)
    refine m₁.tgt.ae_rep w _ _ hw ?_ hm
    filter_upwards [hsh] with z hz
    simp only [split₁Rep, split₁Dir1, hz]
  choose S₁fun hS₁fun using hex
  let S₁Lin : d.glued.Y →ₗ[ℝ] m₁.Y :=
    { toFun := S₁fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨η₁, hη₁⟩ := d.glued.tgt.isRealization.exists_rep y₁
        obtain ⟨η₂, hη₂⟩ := d.glued.tgt.isRealization.exists_rep y₂
        have h1 := hS₁fun y₁ η₁ hη₁
        have h2 := hS₁fun y₂ η₂ hη₂
        have h12 := hS₁fun (y₁ + y₂) (η₁ + η₂) (d.glued.tgt.isRealization.rel_add _ _ _ _ hη₁ hη₂)
        have hadd := m₁.tgt.isRealization.rel_add _ _ _ _ h1 h2
        have heq : split₁Rep d A L (η₁ + η₂) = split₁Rep d A L η₁ + split₁Rep d A L η₂ := by
          funext z
          simp only [split₁Rep, split₁Dir1, Pi.add_apply, ContinuousLinearMap.add_apply]
          split_ifs
          · rw [smul_add, mkAntiLinear_add]
          · rw [_root_.map_add, smul_add, mkAntiLinear_add]
        rw [heq] at h12
        exact m₁.tgt.isRealization.unique _ _ _ h12 hadd
      map_smul' := fun r y => by
        obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
        have h1 := hS₁fun y η hη
        have hr := hS₁fun (r • y) (r • η) (d.glued.tgt.isRealization.rel_smul r _ _ hη)
        have hsm := m₁.tgt.isRealization.rel_smul r _ _ h1
        have heq : split₁Rep d A L (r • η) = r • split₁Rep d A L η := by
          funext z
          simp only [split₁Rep, split₁Dir1, Pi.smul_apply, ContinuousLinearMap.smul_apply]
          split_ifs
          · rw [smul_comm, mkAntiLinear_smul]
          · rw [_root_.map_smul, smul_comm, mkAntiLinear_smul]
        rw [heq] at hr
        exact m₁.tgt.isRealization.unique _ _ _ hr hsm }
  have hcont : Continuous S₁Lin := S₁Lin.continuous_of_seq_closed_graph fun u y w hu hw => by
    haveI : T2Space T.E := t2OfNormed T.E
    haveI : T2Space (PlaneCoord →L[ℝ] T.E) := t2OfNormed _
    have hηs : ∀ n, ∃ η, d.glued.tgt.rel (u n) η := fun n => d.glued.tgt.isRealization.exists_rep (u n)
    choose ηs hηs using hηs
    obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
    obtain ⟨ηw, hηw⟩ := m₁.tgt.isRealization.exists_rep w
    obtain ⟨φ₁, hφ₁, hae₁⟩ := target_subseq_ae_tendsto d.glued.tgt hu hηs hη
    have hhw₁ : Tendsto (fun n => S₁Lin (u (φ₁ n))) atTop (𝓝 w) := hw.comp hφ₁.tendsto_atTop
    obtain ⟨φ₂, _, hae₂⟩ := target_subseq_ae_tendsto m₁.tgt hhw₁
      (fun n => hS₁fun (u (φ₁ n)) (ηs (φ₁ n)) (hηs (φ₁ n))) hηw
    have hsh₁ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae₁
    have hae_eq : ∀ᵐ z : PlaneCoord, split₁Rep d A L η z = ηw z := by
      filter_upwards [hsh₁, hae₂] with z hz1 hz2
      have hz1' := hz1.comp (StrictMono.tendsto_atTop ‹StrictMono φ₂›)
      -- Pointwise continuity of `η_val ↦ split₁Rep` at `z`
      have hdir : Tendsto (fun n => split₁Dir1 d A L (ηs (φ₁ (φ₂ n))) z) atTop
          (𝓝 (split₁Dir1 d A L η z)) := by
        have heval : Tendsto (fun n => ηs (φ₁ (φ₂ n)) (z + !₂[0, L]) (planeDir 1)) atTop
            (𝓝 (η (z + !₂[0, L]) (planeDir 1))) :=
          ((ContinuousLinearMap.apply ℝ T.E (planeDir 1)).continuous.tendsto _).comp hz1'
        unfold split₁Dir1
        dsimp only
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp heval
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (z 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp heval
      have hmk : Continuous (fun v : T.E =>
          mkAntiLinear (m₁.stage.path.J (z 1)) (m₁.stage.includeData.1.raw.liftMap z) v) := by
        let Lz : T.E →ₗ[ℝ] (PlaneCoord →L[ℝ] T.E) :=
          { toFun := fun v => mkAntiLinear (m₁.stage.path.J (z 1)) (m₁.stage.includeData.1.raw.liftMap z) v
            map_add' := fun a b => mkAntiLinear_add _ _ a b
            map_smul' := fun c a => mkAntiLinear_smul _ _ c a }
        haveI := T.σ.finite
        exact Lz.continuous_of_finiteDimensional
      have hrep := (hmk.tendsto _).comp hdir
      haveI : T2Space (PlaneCoord →L[ℝ] m₁.stage.includeData.1.raw.target.E) := t2OfNormed _
      exact tendsto_nhds_unique hrep hz2
    have hrel_w : m₁.tgt.rel w (split₁Rep d A L η) :=
      m₁.tgt.ae_rep w ηw (split₁Rep d A L η) hηw
        (by filter_upwards [hae_eq] with z hz; exact hz.symm)
        (split₁Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η hη))
    exact m₁.tgt.isRealization.unique w (S₁fun y) (split₁Rep d A L η) hrel_w (hS₁fun y η hη)
  exact ⟨⟨S₁Lin, hcont⟩, hS₁fun⟩

/-- Continuous linear map `split₂ : d.glued.Y →L[ℝ] m₂.Y` with representative `split₂Rep`. -/
theorem exists_split₂ (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)) :
    ∃ S₂ : d.glued.Y →L[ℝ] m₂.Y,
      ∀ (y : d.glued.Y) (η : FloerForms d.glued.stage.includeData.1.raw),
        d.glued.tgt.rel y η → m₂.tgt.rel (S₂ y) (split₂Rep d A L η) := by
  have hex : ∀ y : d.glued.Y, ∃ w : m₂.Y, ∀ η, d.glued.tgt.rel y η →
      m₂.tgt.rel w (split₂Rep d A L η) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := d.glued.tgt.isRealization.exists_rep y
    have hm₀ := split₂Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η₀ hη₀)
    obtain ⟨w, hw⟩ := m₂.tgt.isRealization.surj _ hm₀
    refine ⟨w, fun η hη => ?_⟩
    have hae := FloerOperatorBound.target_rep_ae d.glued.tgt hη hη₀
    have hsh := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hae
    have hm := split₂Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η hη)
    refine m₂.tgt.ae_rep w _ _ hw ?_ hm
    filter_upwards [hsh] with z hz
    simp only [split₂Rep, split₂Dir1, hz]
  choose S₂fun hS₂fun using hex
  let S₂Lin : d.glued.Y →ₗ[ℝ] m₂.Y :=
    { toFun := S₂fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨η₁, hη₁⟩ := d.glued.tgt.isRealization.exists_rep y₁
        obtain ⟨η₂, hη₂⟩ := d.glued.tgt.isRealization.exists_rep y₂
        have h1 := hS₂fun y₁ η₁ hη₁
        have h2 := hS₂fun y₂ η₂ hη₂
        have h12 := hS₂fun (y₁ + y₂) (η₁ + η₂) (d.glued.tgt.isRealization.rel_add _ _ _ _ hη₁ hη₂)
        have hadd := m₂.tgt.isRealization.rel_add _ _ _ _ h1 h2
        have heq : split₂Rep d A L (η₁ + η₂) = split₂Rep d A L η₁ + split₂Rep d A L η₂ := by
          funext z
          simp only [split₂Rep, split₂Dir1, Pi.add_apply, ContinuousLinearMap.add_apply]
          split_ifs
          · rw [smul_add, mkAntiLinear_add]
          · rw [_root_.map_add, smul_add, mkAntiLinear_add]
        rw [heq] at h12
        exact m₂.tgt.isRealization.unique _ _ _ h12 hadd
      map_smul' := fun r y => by
        obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
        have h1 := hS₂fun y η hη
        have hr := hS₂fun (r • y) (r • η) (d.glued.tgt.isRealization.rel_smul r _ _ hη)
        have hsm := m₂.tgt.isRealization.rel_smul r _ _ h1
        have heq : split₂Rep d A L (r • η) = r • split₂Rep d A L η := by
          funext z
          simp only [split₂Rep, split₂Dir1, Pi.smul_apply, ContinuousLinearMap.smul_apply]
          split_ifs
          · rw [smul_comm, mkAntiLinear_smul]
          · rw [_root_.map_smul, smul_comm, mkAntiLinear_smul]
        rw [heq] at hr
        exact m₂.tgt.isRealization.unique _ _ _ hr hsm }
  have hcont : Continuous S₂Lin := S₂Lin.continuous_of_seq_closed_graph fun u y w hu hw => by
    haveI : T2Space T.E := t2OfNormed T.E
    haveI : T2Space (PlaneCoord →L[ℝ] T.E) := t2OfNormed _
    have hηs : ∀ n, ∃ η, d.glued.tgt.rel (u n) η := fun n => d.glued.tgt.isRealization.exists_rep (u n)
    choose ηs hηs using hηs
    obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
    obtain ⟨ηw, hηw⟩ := m₂.tgt.isRealization.exists_rep w
    obtain ⟨φ₁, hφ₁, hae₁⟩ := target_subseq_ae_tendsto d.glued.tgt hu hηs hη
    have hhw₁ : Tendsto (fun n => S₂Lin (u (φ₁ n))) atTop (𝓝 w) := hw.comp hφ₁.tendsto_atTop
    obtain ⟨φ₂, hφ₂, hae₂⟩ := target_subseq_ae_tendsto m₂.tgt hhw₁
      (fun n => hS₂fun (u (φ₁ n)) (ηs (φ₁ n)) (hηs (φ₁ n))) hηw
    have hsh₁ := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hae₁
    have hae_eq : ∀ᵐ z : PlaneCoord, split₂Rep d A L η z = ηw z := by
      filter_upwards [hsh₁, hae₂] with z hz1 hz2
      have hz1' := hz1.comp hφ₂.tendsto_atTop
      have hdir : Tendsto (fun n => split₂Dir1 d A L (ηs (φ₁ (φ₂ n))) z) atTop
          (𝓝 (split₂Dir1 d A L η z)) := by
        have heval : Tendsto (fun n => ηs (φ₁ (φ₂ n)) (z + !₂[0, -L]) (planeDir 1)) atTop
            (𝓝 (η (z + !₂[0, -L]) (planeDir 1))) :=
          ((ContinuousLinearMap.apply ℝ T.E (planeDir 1)).continuous.tendsto _).comp hz1'
        unfold split₂Dir1
        dsimp only
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp heval
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (z 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp heval
      have hmk : Continuous (fun v : T.E =>
          mkAntiLinear (m₂.stage.path.J (z 1)) (m₂.stage.includeData.1.raw.liftMap z) v) := by
        let Lz : T.E →ₗ[ℝ] (PlaneCoord →L[ℝ] T.E) :=
          { toFun := fun v => mkAntiLinear (m₂.stage.path.J (z 1)) (m₂.stage.includeData.1.raw.liftMap z) v
            map_add' := fun a b => mkAntiLinear_add _ _ a b
            map_smul' := fun c a => mkAntiLinear_smul _ _ c a }
        haveI := T.σ.finite
        exact Lz.continuous_of_finiteDimensional
      haveI : T2Space (PlaneCoord →L[ℝ] m₂.stage.includeData.1.raw.target.E) := t2OfNormed _
      exact tendsto_nhds_unique ((hmk.tendsto _).comp hdir) hz2
    have hrel_w : m₂.tgt.rel w (split₂Rep d A L η) :=
      m₂.tgt.ae_rep w ηw (split₂Rep d A L η) hηw
        (by filter_upwards [hae_eq] with z hz; exact hz.symm)
        (split₂Rep_mem d A L hd htube (d.glued.tgt.isRealization.rep_mem y η hη))
    exact m₂.tgt.isRealization.unique w (S₂fun y) (split₂Rep d A L η) hrel_w (hS₂fun y η hη)
  exact ⟨⟨S₂Lin, hcont⟩, hS₂fun⟩

/-- Continuous linear map `recombine : m₁.Y × m₂.Y →L[ℝ] d.glued.Y` with representative
`recombineRep`, inverting `(split₁, split₂)`. -/
theorem exists_recombine (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)) :
    ∃ R : m₁.Y × m₂.Y →L[ℝ] d.glued.Y,
      ∀ (y₁ : m₁.Y) (y₂ : m₂.Y) (η₁ : FloerForms m₁.stage.includeData.1.raw)
        (η₂ : FloerForms m₂.stage.includeData.1.raw),
        m₁.tgt.rel y₁ η₁ → m₂.tgt.rel y₂ η₂ →
        d.glued.tgt.rel (R (y₁, y₂)) (recombineRep d A L η₁ η₂) := by
  have hex : ∀ p' : m₁.Y × m₂.Y, ∃ w : d.glued.Y, ∀ η₁ η₂,
      m₁.tgt.rel p'.1 η₁ → m₂.tgt.rel p'.2 η₂ →
      d.glued.tgt.rel w (recombineRep d A L η₁ η₂) := by
    intro ⟨y₁, y₂⟩
    obtain ⟨η₁₀, hη₁₀⟩ := m₁.tgt.isRealization.exists_rep y₁
    obtain ⟨η₂₀, hη₂₀⟩ := m₂.tgt.isRealization.exists_rep y₂
    have hm₀ := recombineRep_mem d A L hd htube
      (m₁.tgt.isRealization.rep_mem y₁ η₁₀ hη₁₀) (m₂.tgt.isRealization.rep_mem y₂ η₂₀ hη₂₀)
    obtain ⟨w, hw⟩ := d.glued.tgt.isRealization.surj _ hm₀
    refine ⟨w, fun η₁ η₂ hη₁ hη₂ => ?_⟩
    have hae₁ := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae
      (FloerOperatorBound.target_rep_ae m₁.tgt hη₁ hη₁₀)
    have hae₂ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae
      (FloerOperatorBound.target_rep_ae m₂.tgt hη₂ hη₂₀)
    have hm := recombineRep_mem d A L hd htube
      (m₁.tgt.isRealization.rep_mem y₁ η₁ hη₁) (m₂.tgt.isRealization.rep_mem y₂ η₂ hη₂)
    refine d.glued.tgt.ae_rep w _ _ hw ?_ hm
    filter_upwards [hae₁, hae₂] with y hy1 hy2
    simp only [recombineRep, recombineDir1, recombineDir1Left, recombineDir1Right, hy1, hy2]
  choose Rfun hRfun using hex
  let RLin : m₁.Y × m₂.Y →ₗ[ℝ] d.glued.Y :=
    { toFun := Rfun
      map_add' := fun a b => by
        obtain ⟨η₁a, h₁a⟩ := m₁.tgt.isRealization.exists_rep a.1
        obtain ⟨η₂a, h₂a⟩ := m₂.tgt.isRealization.exists_rep a.2
        obtain ⟨η₁b, h₁b⟩ := m₁.tgt.isRealization.exists_rep b.1
        obtain ⟨η₂b, h₂b⟩ := m₂.tgt.isRealization.exists_rep b.2
        have ha := hRfun a η₁a η₂a h₁a h₂a
        have hb := hRfun b η₁b η₂b h₁b h₂b
        have hab := hRfun (a + b) (η₁a + η₁b) (η₂a + η₂b)
          (m₁.tgt.isRealization.rel_add _ _ _ _ h₁a h₁b)
          (m₂.tgt.isRealization.rel_add _ _ _ _ h₂a h₂b)
        have hadd := d.glued.tgt.isRealization.rel_add _ _ _ _ ha hb
        have heq : recombineRep d A L (η₁a + η₁b) (η₂a + η₂b) =
            recombineRep d A L η₁a η₂a + recombineRep d A L η₁b η₂b := by
          funext y
          have hL : recombineDir1Left d A L (η₁a + η₁b) y =
              recombineDir1Left d A L η₁a y + recombineDir1Left d A L η₁b y := by
            simp only [recombineDir1Left, Pi.add_apply, ContinuousLinearMap.add_apply]
            split_ifs
            · rw [smul_add]
            · rw [_root_.map_add, smul_add]
          have hR : recombineDir1Right d A L (η₂a + η₂b) y =
              recombineDir1Right d A L η₂a y + recombineDir1Right d A L η₂b y := by
            simp only [recombineDir1Right, Pi.add_apply, ContinuousLinearMap.add_apply]
            split_ifs
            · rw [smul_add]
            · rw [_root_.map_add, smul_add]
          have hdir : recombineDir1 d A L (η₁a + η₁b) (η₂a + η₂b) y =
              recombineDir1 d A L η₁a η₂a y + recombineDir1 d A L η₁b η₂b y := by
            simp only [recombineDir1, hL, hR]
            abel
          simp only [recombineRep, Pi.add_apply]
          rw [hdir, mkAntiLinear_add]
        rw [heq] at hab
        exact d.glued.tgt.isRealization.unique _ _ _ hab hadd
      map_smul' := fun r a => by
        obtain ⟨η₁, h₁⟩ := m₁.tgt.isRealization.exists_rep a.1
        obtain ⟨η₂, h₂⟩ := m₂.tgt.isRealization.exists_rep a.2
        have ha := hRfun a η₁ η₂ h₁ h₂
        have hr := hRfun (r • a) (r • η₁) (r • η₂)
          (m₁.tgt.isRealization.rel_smul r _ _ h₁) (m₂.tgt.isRealization.rel_smul r _ _ h₂)
        have hsm := d.glued.tgt.isRealization.rel_smul r _ _ ha
        have heq : recombineRep d A L (r • η₁) (r • η₂) = r • recombineRep d A L η₁ η₂ := by
          funext y
          have hL : recombineDir1Left d A L (r • η₁) y = r • recombineDir1Left d A L η₁ y := by
            simp only [recombineDir1Left, Pi.smul_apply, ContinuousLinearMap.smul_apply]
            split_ifs
            · rw [smul_comm]
            · rw [_root_.map_smul, smul_comm]
          have hR : recombineDir1Right d A L (r • η₂) y = r • recombineDir1Right d A L η₂ y := by
            simp only [recombineDir1Right, Pi.smul_apply, ContinuousLinearMap.smul_apply]
            split_ifs
            · rw [smul_comm]
            · rw [_root_.map_smul, smul_comm]
          have hdir : recombineDir1 d A L (r • η₁) (r • η₂) y = r • recombineDir1 d A L η₁ η₂ y := by
            simp only [recombineDir1, hL, hR, smul_add]
          simp only [recombineRep, Pi.smul_apply]
          rw [hdir, mkAntiLinear_smul]
        rw [heq] at hr
        exact d.glued.tgt.isRealization.unique _ _ _ hr hsm }
  have hcont : Continuous RLin := RLin.continuous_of_seq_closed_graph fun u a w hu hw => by
    haveI : T2Space T.E := t2OfNormed T.E
    haveI : T2Space (PlaneCoord →L[ℝ] T.E) := t2OfNormed _
    have h1s : ∀ n, ∃ η₁, m₁.tgt.rel (u n).1 η₁ := fun n => m₁.tgt.isRealization.exists_rep (u n).1
    have h2s : ∀ n, ∃ η₂, m₂.tgt.rel (u n).2 η₂ := fun n => m₂.tgt.isRealization.exists_rep (u n).2
    choose η₁s hη₁s using h1s
    choose η₂s hη₂s using h2s
    obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep a.1
    obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep a.2
    obtain ⟨ηw, hηw⟩ := d.glued.tgt.isRealization.exists_rep w
    obtain ⟨φ₁, hφ₁, hae₁⟩ := target_subseq_ae_tendsto m₁.tgt ((continuous_fst.tendsto _).comp hu) hη₁s hη₁
    obtain ⟨φ₂, hφ₂, hae₂⟩ := target_subseq_ae_tendsto m₂.tgt
      (((continuous_snd.tendsto _).comp hu).comp hφ₁.tendsto_atTop)
      (fun n => hη₂s (φ₁ n)) hη₂
    have hhw₁₂ : Tendsto (fun n => RLin (u (φ₁ (φ₂ n)))) atTop (𝓝 w) :=
      hw.comp (hφ₁.comp hφ₂).tendsto_atTop
    obtain ⟨φ₃, hφ₃, hae₃⟩ := target_subseq_ae_tendsto d.glued.tgt hhw₁₂
      (fun n => hRfun (u (φ₁ (φ₂ n))) (η₁s (φ₁ (φ₂ n))) (η₂s (φ₁ (φ₂ n)))
        (hη₁s (φ₁ (φ₂ n))) (hη₂s (φ₁ (φ₂ n)))) hηw
    have hsh₁ := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hae₁
    have hsh₂ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae₂
    have hae_eq : ∀ᵐ y : PlaneCoord, recombineRep d A L η₁ η₂ y = ηw y := by
      filter_upwards [hsh₁, hsh₂, hae₃] with y hy1 hy2 hy3
      have hy1' := hy1.comp (hφ₂.comp hφ₃).tendsto_atTop
      have hy2' := hy2.comp hφ₃.tendsto_atTop
      have hev1 : Tendsto (fun n => η₁s (φ₁ (φ₂ (φ₃ n))) (y + !₂[0, -L]) (planeDir 1)) atTop
          (𝓝 (η₁ (y + !₂[0, -L]) (planeDir 1))) :=
        ((ContinuousLinearMap.apply ℝ T.E (planeDir 1)).continuous.tendsto _).comp hy1'
      have hev2 : Tendsto (fun n => η₂s (φ₁ (φ₂ (φ₃ n))) (y + !₂[0, L]) (planeDir 1)) atTop
          (𝓝 (η₂ (y + !₂[0, L]) (planeDir 1))) :=
        ((ContinuousLinearMap.apply ℝ T.E (planeDir 1)).continuous.tendsto _).comp hy2'
      have hdirL : Tendsto (fun n => recombineDir1Left d A L (η₁s (φ₁ (φ₂ (φ₃ n)))) y) atTop
          (𝓝 (recombineDir1Left d A L η₁ y)) := by
        unfold recombineDir1Left
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp hev1
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (y 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp hev1
      have hdirR : Tendsto (fun n => recombineDir1Right d A L (η₂s (φ₁ (φ₂ (φ₃ n)))) y) atTop
          (𝓝 (recombineDir1Right d A L η₂ y)) := by
        unfold recombineDir1Right
        split_ifs
        · exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp hev2
        · exact ((continuous_const.smul continuous_id).comp
            (tubeTransport A (y 0 : FloerTime) _ _).continuous).continuousAt.tendsto.comp hev2
      have hmk : Continuous (fun v : T.E =>
          mkAntiLinear (d.glued.stage.path.J (y 1)) (d.glued.stage.includeData.1.raw.liftMap y) v) := by
        let Ly : T.E →ₗ[ℝ] (PlaneCoord →L[ℝ] T.E) :=
          { toFun := fun v => mkAntiLinear (d.glued.stage.path.J (y 1)) (d.glued.stage.includeData.1.raw.liftMap y) v
            map_add' := fun a b => mkAntiLinear_add _ _ a b
            map_smul' := fun c a => mkAntiLinear_smul _ _ c a }
        haveI := T.σ.finite
        exact Ly.continuous_of_finiteDimensional
      haveI : T2Space (PlaneCoord →L[ℝ] d.glued.stage.includeData.1.raw.target.E) := t2OfNormed _
      exact tendsto_nhds_unique ((hmk.tendsto _).comp (hdirL.add hdirR)) hy3
    have hrel_w : d.glued.tgt.rel w (recombineRep d A L η₁ η₂) :=
      d.glued.tgt.ae_rep w ηw (recombineRep d A L η₁ η₂) hηw
        (by filter_upwards [hae_eq] with y hy; exact hy.symm)
        (recombineRep_mem d A L hd htube
          (m₁.tgt.isRealization.rep_mem a.1 η₁ hη₁) (m₂.tgt.isRealization.rep_mem a.2 η₂ hη₂))
    exact d.glued.tgt.isRealization.unique w (Rfun a) (recombineRep d A L η₁ η₂)
      hrel_w (hRfun a η₁ η₂ hη₁ hη₂)
  exact ⟨⟨RLin, hcont⟩, fun y₁ y₂ η₁ η₂ h₁ h₂ => hRfun (y₁, y₂) η₁ η₂ h₁ h₂⟩

/-- Packaged target splitting operators `(S₁, S₂, R)` with `R (S₁ y, S₂ y) = y` and
norm equivalence for `y ↦ ‖S₁ y‖ + ‖S₂ y‖`. -/
structure TargetSplitData (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) where
  S₁ : d.glued.Y →L[ℝ] m₁.Y
  S₂ : d.glued.Y →L[ℝ] m₂.Y
  R : m₁.Y × m₂.Y →L[ℝ] d.glued.Y
  S₁_rel : ∀ (y : d.glued.Y) (η : FloerForms d.glued.stage.includeData.1.raw),
    d.glued.tgt.rel y η → m₁.tgt.rel (S₁ y) (split₁Rep d A L η)
  S₂_rel : ∀ (y : d.glued.Y) (η : FloerForms d.glued.stage.includeData.1.raw),
    d.glued.tgt.rel y η → m₂.tgt.rel (S₂ y) (split₂Rep d A L η)
  R_rel : ∀ (y₁ : m₁.Y) (y₂ : m₂.Y) (η₁ : FloerForms m₁.stage.includeData.1.raw)
    (η₂ : FloerForms m₂.stage.includeData.1.raw),
    m₁.tgt.rel y₁ η₁ → m₂.tgt.rel y₂ η₂ →
    d.glued.tgt.rel (R (y₁, y₂)) (recombineRep d A L η₁ η₂)
  recombine_split : ∀ y : d.glued.Y, R (S₁ y, S₂ y) = y

theorem exists_targetSplitData (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L)
    (htube : ∀ y : PlaneCoord, |y 1| ≤ 3 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)) :
    Nonempty (TargetSplitData d A L) := by
  obtain ⟨S₁, hS₁⟩ := exists_split₁ d A L hd htube
  obtain ⟨S₂, hS₂⟩ := exists_split₂ d A L hd htube
  obtain ⟨R, hR⟩ := exists_recombine d A L hd htube
  refine ⟨⟨S₁, S₂, R, hS₁, hS₂, hR, fun y => ?_⟩⟩
  obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
  have h1 := hS₁ y η hη
  have h2 := hS₂ y η hη
  have hrec := hR (S₁ y) (S₂ y) _ _ h1 h2
  have hanti : AntiLinearForm d.glued.stage.includeData.1.raw η :=
    (d.glued.tgt.isRealization.rep_mem y η hη).2.1
  have hae : ∀ᵐ z : PlaneCoord, recombineRep d A L (split₁Rep d A L η) (split₂Rep d A L η) z = η z := by
    filter_upwards [hanti] with z hz
    unfold recombineRep
    rw [recombineDir1_split d A L htube η z]
    exact mkAntiLinear_eq_of_antiLinear _ _ (η z) hz
  have hrel_y : d.glued.tgt.rel (R (S₁ y, S₂ y)) η :=
    d.glued.tgt.ae_rep _ _ η hrec hae (d.glued.tgt.isRealization.rep_mem y η hη)
  exact d.glued.tgt.isRealization.unique _ _ η hrel_y hη

/-- Equivalent split norm `N y := ‖S₁ y‖ + ‖S₂ y‖` on `d.glued.Y`. -/
theorem targetSplit_norm_equiv {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ}
    (ts : TargetSplitData d A L) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ y : d.glued.Y, ‖y‖ ≤ C₁ * (‖ts.S₁ y‖ + ‖ts.S₂ y‖)) ∧
      (∀ y : d.glued.Y, ‖ts.S₁ y‖ + ‖ts.S₂ y‖ ≤ C₂ * ‖y‖) := by
  refine ⟨‖ts.R‖ + 1, ‖ts.S₁‖ + ‖ts.S₂‖ + 1,
    by linarith [norm_nonneg ts.R], by linarith [norm_nonneg ts.S₁, norm_nonneg ts.S₂],
    fun y => ?_, fun y => ?_⟩
  · have h1 : ‖y‖ = ‖ts.R (ts.S₁ y, ts.S₂ y)‖ := by rw [ts.recombine_split]
    have h2 : ‖ts.R (ts.S₁ y, ts.S₂ y)‖ ≤ ‖ts.R‖ * ‖(ts.S₁ y, ts.S₂ y)‖ := ts.R.le_opNorm _
    have h3 : ‖(ts.S₁ y, ts.S₂ y)‖ ≤ ‖ts.S₁ y‖ + ‖ts.S₂ y‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    calc
      ‖y‖ ≤ ‖ts.R‖ * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) :=
            h1.trans_le (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
      _ ≤ (‖ts.R‖ + 1) * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · calc
      ‖ts.S₁ y‖ + ‖ts.S₂ y‖ ≤ ‖ts.S₁‖ * ‖y‖ + ‖ts.S₂‖ * ‖y‖ :=
            add_le_add (ts.S₁.le_opNorm y) (ts.S₂.le_opNorm y)
      _ = (‖ts.S₁‖ + ‖ts.S₂‖) * ‖y‖ := by ring
      _ ≤ (‖ts.S₁‖ + ‖ts.S₂‖ + 1) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end TargetOps

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps

end
