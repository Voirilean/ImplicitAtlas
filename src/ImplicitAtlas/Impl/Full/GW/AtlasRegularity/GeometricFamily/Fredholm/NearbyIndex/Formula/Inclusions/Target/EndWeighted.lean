import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.LocalExpr
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.EndDisc

/-!
# Weighted End Energy and `g.TargetSq` for `formOfRep B H`

Assembles `neck_cylSq_zero` and `exists_targetSq : ∃ r, g.TargetSq p (formOfRep B H) r`
from `LocalExpr`, `EndChainRule`, and `EndDisc`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 1200000

variable {I : Context}

private lemma restrictWeakDeriv {U V : Set PlaneCoord} (hU : IsOpen U)
    (hVU : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  obtain ⟨hf, hg, hid⟩ := hd
  refine ⟨hf.mono_set hVU, hg.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← e1, ← e2]
  exact hid φ hφU

private lemma restrictWeakDerivWord {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U) :
    ∀ (u : List PlaneCoord) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord U u f g → chartWeakDerivWord V u f g
  | [], _, _, hw => ae_restrict_of_ae_restrict_of_subset hVU hw
  | _ :: u, f, _, ⟨c, hc, hd⟩ =>
    ⟨c, restrictWeakDerivWord hU hVU u f c hc, restrictWeakDeriv hU hVU hd⟩

/-- Purely analytic weighted tail integrability on `P_tail = reg.period ∩ {y | R₀ + 1 < y 1}`
for a cylindrical one-form expressed as the pullback of a local `W^{k,2}` disc form `F`. -/
private lemma end_tail_integrable {α : Type} [Fintype α] {k : ℕ} {δ r₀ : ℝ}
    (hδ1 : δ < 1) (hr₀ : 0 < r₀)
    {F : PlaneCoord → (Fin 2 × α) → ℝ}
    (hF_cont : ContinuousOn F (Metric.ball (0 : PlaneCoord) r₀))
    (hF_sob : IsChartSobolevVec (Metric.ball (0 : PlaneCoord) (r₀ / 2)) k 2 F)
    {f : PlaneCoord → (Fin 2 × α) → ℝ}
    (hf_cont : ContinuousOn f (CylinderRegion.positive 0).strip)
    {J : List (Fin 2) → PlaneCoord → (Fin 2 × α) → ℝ}
    (hJ_strip : HasCovJet (CylinderRegion.positive 0).strip 0 k f J)
    {R₀ : ℝ} (hR₀_def : R₀ = max 0 (-Real.log (r₀ / 4)))
    (hneck_eq : ∀ y : PlaneCoord, R₀ < y 1 → ∀ l : Fin 2 × α,
      f y l =
        if l.1 = 0 then (2 * Real.pi * phiDisc y 1) * F (phiDisc y) (0, l.2) +
          (-(2 * Real.pi * phiDisc y 0)) * F (phiDisc y) (1, l.2)
        else (-(phiDisc y 0)) * F (phiDisc y) (0, l.2) +
          (-(phiDisc y 1)) * F (phiDisc y) (1, l.2)) :
    let reg := CylinderRegion.positive 0
    IntegrableOn (fun y =>
      (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J y m) ^ 2) *
        Real.exp (2 * δ * reg.distance y))
      (reg.period ∩ {y : PlaneCoord | R₀ + 1 < y 1}) volume := by
  intro reg
  have hcl4_sub : Metric.closedBall (0 : PlaneCoord) (r₀ / 4) ⊆ Metric.ball (0 : PlaneCoord) r₀ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall (0 : PlaneCoord) (r₀ / 4)).exists_bound_of_continuousOn
    (hF_cont.mono hcl4_sub)
  have hR₀_nn : 0 ≤ R₀ := by rw [hR₀_def]; exact le_max_left _ _
  have hR₀_log : -Real.log (r₀ / 4) ≤ R₀ := by rw [hR₀_def]; exact le_max_right _ _
  set R₁ : ℝ := R₀ + 1 with hR₁_def
  let P_tail : Set PlaneCoord := reg.period ∩ {y : PlaneCoord | R₁ < y 1}
  have hdist : ∀ y : PlaneCoord, reg.distance y = y 1 := fun y => by simp [reg, CylinderRegion.distance]
  have hGF_ex : ∀ l : Fin 2 × α,
      ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
        HasChartWeakJet (Metric.ball (0 : PlaneCoord) (r₀ / 2)) k 2 (fun x => F x l) G :=
    fun l => hF_sob l
  choose GF hGF using hGF_ex
  let T_open : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ R₁ < y 1}
  have hT_open : IsOpen T_open :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hT_sub_R₀ : T_open ⊆ {y : PlaneCoord | R₀ < y 1} := fun y hy => by
    show R₀ < y 1; have := hy.2.2; linarith [hR₁_def]
  have hT_sub_per : T_open ⊆ reg.period := fun y hy =>
    ⟨le_of_lt hy.1, hy.2.1, by have := hy.2.2; linarith [hR₁_def, hR₀_nn]⟩
  have hT_sub_strip : T_open ⊆ reg.strip := fun y hy => by
    show (0 : ℝ) < y 1; have := hy.2.2; linarith [hR₁_def, hR₀_nn]
  have hR₁_log : -Real.log (r₀ / 2) ≤ R₁ := by
    have hlog : Real.log (r₀ / 4) ≤ Real.log (r₀ / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith [hR₁_def, hR₀_log]
  have hT_sub_b : phiDisc '' T_open ⊆ Metric.ball (0 : PlaneCoord) (r₀ / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_phiDisc]
    have hy1 : R₁ < y 1 := hy.2.2
    calc Real.exp (-y 1) < Real.exp (Real.log (r₀ / 4)) :=
          Real.exp_lt_exp.mpr (by linarith [hR₁_def, hR₀_log])
      _ = r₀ / 4 := Real.exp_log (by linarith)
      _ < r₀ / 2 := by linarith
  have hqmp : Measure.QuasiMeasurePreserving phiDisc (volume.restrict T_open)
      (volume.restrict (Metric.ball (0 : PlaneCoord) (r₀ / 2))) := by
    refine ⟨contDiff_phiDisc.continuous.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply contDiff_phiDisc.continuous.measurable hs]
    have hder : ∀ y ∈ T_open, HasFDerivWithinAt phiDisc (fderiv ℝ phiDisc y) T_open y :=
      fun y _ => (contDiff_phiDisc.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
    have h0s : s.indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (phiDisc '' T_open)] 0 := by
      have hzero : volume.restrict (phiDisc '' T_open) s = 0 := by
        rw [Measure.restrict_apply hs]
        rw [Measure.restrict_apply hs] at h0
        exact measure_mono_null (Set.inter_subset_inter_right s hT_sub_b) h0
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hzero
      by_contra hxns
      exact hx (by simp [Set.indicator_of_not_mem hxns])
    have hind_int : IntegrableOn (s.indicator (fun _ => (1 : ℝ))) (phiDisc '' T_open) volume :=
      (integrable_zero _ _ _).congr h0s.symm
    have hcov := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hT_open.measurableSet hder (injOn_phiDisc_tail R₁)
      (g := s.indicator (fun _ => (1 : ℝ)))).mp hind_int
    have hzero_int : ∫ y in T_open, |(fderiv ℝ phiDisc y).det| •
        s.indicator (fun _ => (1 : ℝ)) (phiDisc y) = 0 := by
      rw [← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
        volume hT_open.measurableSet hder (injOn_phiDisc_tail R₁)]
      rw [MeasureTheory.integral_congr_ae h0s]
      simp
    have hnonneg : 0 ≤ᵐ[volume.restrict T_open] fun y =>
        |(fderiv ℝ phiDisc y).det| • s.indicator (fun _ => (1 : ℝ)) (phiDisc y) :=
      ae_of_all _ fun y => by
        show (0 : ℝ) ≤ |(fderiv ℝ phiDisc y).det| * s.indicator (fun _ => (1 : ℝ)) (phiDisc y)
        exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hcov).mp hzero_int
    rw [Filter.EventuallyEq, ae_iff] at hae0
    refine measure_mono_null (fun y hy => ?_) hae0
    intro hzero_y
    simp only [Pi.zero_apply, smul_eq_mul, abs_det_fderiv_phiDisc] at hzero_y
    have hpos : (0 : ℝ) < 2 * Real.pi * Real.exp (-2 * y 1) := by positivity
    have hind0 : s.indicator (fun _ => (1 : ℝ)) (phiDisc y) = 0 :=
      (mul_eq_zero.mp hzero_y).resolve_left hpos.ne'
    rw [Set.indicator_of_mem (show phiDisc y ∈ s from hy)] at hind0
    exact one_ne_zero hind0
  have hint_term : ∀ (a_c : PlaneCoord → ℝ), ExpDecay 1 a_c →
      ∀ (w : List (Fin 2)), w.length ≤ k →
      ∀ (l' : Fin 2 × α),
      IntegrableOn (fun y => (eEval (eTerms a_c w) (GF l') y) ^ 2 * Real.exp (2 * δ * y 1))
        T_open volume := by
    intro a_c ha_c w hw l'
    have hlist_int : ∀ t ∈ eTerms a_c w,
        ContDiff ℝ ∞ t.1 ∧ t.2 ∈ chartMultiIndices k ∧
        IntegrableOn (fun y => (t.1 y * GF l' t.2 (phiDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
          T_open volume := by
      rintro ⟨tc, tα⟩ ht
      have hdec := eTerms_decay ha_c w (tc, tα) ht
      obtain ⟨C_t, hC_t0, hC_t⟩ := hdec.2 []
      have hα_le : tα.1 + tα.2 ≤ k := (eTerms_order a_c w (tc, tα) ht).trans hw
      have hα_mem : tα ∈ chartMultiIndices k := by simp [chartMultiIndices]; omega
      refine ⟨hdec.1, hα_mem, ?_⟩
      by_cases h0 : tα = (0, 0)
      · subst h0
        have h0_ae : (fun x => F x l') =ᵐ[volume.restrict (Metric.ball 0 (r₀ / 2))] GF l' (0, 0) :=
          (hGF l' (0, 0) hα_mem).1
        have hF_ae_T : (fun y => GF l' (0, 0) (phiDisc y)) =ᵐ[volume.restrict T_open]
            fun y => F (phiDisc y) l' :=
          hqmp.ae h0_ae.symm
        have hdom : IntegrableOn (fun y => (C_t * max M_F 0) ^ 2 * Real.exp (-2 * (1 - δ) * y 1))
            T_open volume :=
          ((integrableOn_exp_period hδ1).mono_set hT_sub_per).const_mul _
        have hcont_F : ContinuousOn (fun y => (tc y * F (phiDisc y) l') ^ 2 * Real.exp (2 * δ * y 1))
            T_open := by
          have hF_c : ContinuousOn (fun y => F (phiDisc y) l') T_open :=
            ((continuous_apply l').comp_continuousOn hF_cont).comp contDiff_phiDisc.continuous.continuousOn
              (fun y hy => by
                have hy1 : R₁ < y 1 := hy.2.2
                rw [Metric.mem_ball, dist_zero_right, norm_phiDisc]
                calc Real.exp (-y 1) < Real.exp (Real.log (r₀ / 4)) :=
                      Real.exp_lt_exp.mpr (by linarith [hR₁_def, hR₀_log])
                  _ = r₀ / 4 := Real.exp_log (by linarith)
                  _ < r₀ := by linarith)
          exact (((hdec.1.continuous.continuousOn.mul hF_c).pow 2).mul
            (Real.continuous_exp.comp (continuous_const.mul
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).continuousOn)
        have hint_F : IntegrableOn (fun y => (tc y * F (phiDisc y) l') ^ 2 * Real.exp (2 * δ * y 1))
            T_open volume := by
          refine Integrable.mono' hdom (hcont_F.aestronglyMeasurable hT_open.measurableSet) ?_
          refine (ae_restrict_iff' hT_open.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
          have hy1 : R₁ < y 1 := hy.2.2
          have hmem4 : phiDisc y ∈ Metric.closedBall (0 : PlaneCoord) (r₀ / 4) := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_phiDisc]
            calc Real.exp (-y 1) ≤ Real.exp (Real.log (r₀ / 4)) :=
                  Real.exp_le_exp.mpr (by linarith [hR₁_def, hR₀_log])
              _ = r₀ / 4 := Real.exp_log (by linarith)
          have hFb : |F (phiDisc y) l'| ≤ max M_F 0 := by
            calc |F (phiDisc y) l'| = ‖F (phiDisc y) l'‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖F (phiDisc y)‖ := norm_le_pi_norm (F (phiDisc y)) l'
              _ ≤ M_F := hM_F _ hmem4
              _ ≤ max M_F 0 := le_max_left _ _
          have htb : |tc y| ≤ C_t * Real.exp (-y 1) := by
            simpa [pWord] using hC_t y
          have hprod : |tc y * F (phiDisc y) l'| ≤ (C_t * max M_F 0) * Real.exp (-y 1) := by
            rw [abs_mul]
            calc |tc y| * |F (phiDisc y) l'|
                ≤ (C_t * Real.exp (-y 1)) * max M_F 0 :=
                  mul_le_mul htb hFb (abs_nonneg _) (mul_nonneg hC_t0 (Real.exp_pos _).le)
              _ = (C_t * max M_F 0) * Real.exp (-y 1) := by ring
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          have hsq : (tc y * F (phiDisc y) l') ^ 2 ≤ ((C_t * max M_F 0) * Real.exp (-y 1)) ^ 2 := by
            rw [← sq_abs (tc y * F (phiDisc y) l')]
            exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
          calc (tc y * F (phiDisc y) l') ^ 2 * Real.exp (2 * δ * y 1)
              ≤ ((C_t * max M_F 0) * Real.exp (-y 1)) ^ 2 * Real.exp (2 * δ * y 1) :=
                mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
            _ = (C_t * max M_F 0) ^ 2 * Real.exp (-2 * (1 - δ) * y 1) := by
                rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
                congr 2; push_cast; ring
        exact hint_F.congr (hF_ae_T.symm.mono fun y hy => by simp [hy])
      · have hord1 : 1 ≤ tα.1 + tα.2 := by
          by_contra hlt
          push_neg at hlt
          have h1 : tα.1 = 0 := by omega
          have h2 : tα.2 = 0 := by omega
          exact h0 (Prod.ext h1 h2)
        have hcov := integrableOn_comp_phiDisc_sq (r := r₀ / 2) (R := R₁) (by linarith) hR₁_log
          (hGF l' tα hα_mem).2
        have hdom := hcov.const_mul (C_t ^ 2)
        have haesm : AEStronglyMeasurable
            (fun y => (tc y * GF l' tα (phiDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
            (volume.restrict T_open) := by
          have hG_m : AEStronglyMeasurable (fun y => (GF l' tα (phiDisc y)) ^ 2)
              (volume.restrict T_open) := by
            have h1 := hcov.aestronglyMeasurable
            have h2 : AEStronglyMeasurable (fun y : PlaneCoord => Real.exp (2 * y 1))
                (volume.restrict T_open) :=
              (Real.continuous_exp.comp (continuous_const.mul
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aestronglyMeasurable
            refine (h2.mul h1).congr (ae_of_all _ fun y => ?_)
            simp only [Pi.mul_apply]
            rw [← mul_assoc, ← Real.exp_add, show 2 * y 1 + -2 * y 1 = 0 by ring,
              Real.exp_zero, one_mul]
          have hcoeff_m : AEStronglyMeasurable (fun y => (tc y) ^ 2 * Real.exp (2 * δ * y 1))
              (volume.restrict T_open) :=
            ((hdec.1.continuous.pow 2).mul (Real.continuous_exp.comp
              (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).aestronglyMeasurable
          refine (hcoeff_m.mul hG_m).congr (ae_of_all _ fun y => ?_)
          simp only [Pi.mul_apply]
          ring
        refine Integrable.mono' hdom haesm ?_
        refine (ae_restrict_iff' hT_open.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
        have hy1 : R₁ < y 1 := hy.2.2
        have hy1_nn : 0 ≤ y 1 := by linarith [hR₁_def, hR₀_nn]
        have htb : |tc y| ≤ C_t * Real.exp (-((1 + tα.1 + tα.2 : ℕ) : ℝ) * y 1) := by
          simpa [pWord] using hC_t y
        have htb2 : |tc y| ≤ C_t * Real.exp (-2 * y 1) := by
          refine htb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_t0)
          have h2le : (2 : ℝ) ≤ ((1 + tα.1 + tα.2 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ 1 + tα.1 + tα.2 by omega)
          nlinarith
        have hsq : (tc y) ^ 2 ≤ C_t ^ 2 * Real.exp (-4 * y 1) := by
          have h1 : (tc y) ^ 2 ≤ (C_t * Real.exp (-2 * y 1)) ^ 2 := by
            rw [← sq_abs (tc y)]
            exact pow_le_pow_left₀ (abs_nonneg _) htb2 2
          calc (tc y) ^ 2 ≤ (C_t * Real.exp (-2 * y 1)) ^ 2 := h1
            _ = C_t ^ 2 * Real.exp (-4 * y 1) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        calc (tc y * GF l' tα (phiDisc y)) ^ 2 * Real.exp (2 * δ * y 1)
            = (tc y) ^ 2 * Real.exp (2 * δ * y 1) * (GF l' tα (phiDisc y)) ^ 2 := by ring
          _ ≤ (C_t ^ 2 * Real.exp (-4 * y 1)) * Real.exp (2 * δ * y 1) *
              (GF l' tα (phiDisc y)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) (sq_nonneg _)
          _ = C_t ^ 2 * Real.exp (-4 * y 1 + 2 * δ * y 1) * (GF l' tα (phiDisc y)) ^ 2 := by
              rw [show C_t ^ 2 * Real.exp (-4 * y 1) * Real.exp (2 * δ * y 1) =
                C_t ^ 2 * (Real.exp (-4 * y 1) * Real.exp (2 * δ * y 1)) by ring, ← Real.exp_add]
          _ ≤ C_t ^ 2 * Real.exp (-2 * y 1) * (GF l' tα (phiDisc y)) ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _))
                (sq_nonneg _)
          _ = C_t ^ 2 * (Real.exp (-2 * y 1) * (GF l' tα (phiDisc y)) ^ 2) := by ring
    have hsum_sq : ∀ (L : List ETerm),
        (∀ t ∈ L, ContDiff ℝ ∞ t.1 ∧ t.2 ∈ chartMultiIndices k ∧
          IntegrableOn (fun y => (t.1 y * GF l' t.2 (phiDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
            T_open volume) →
        IntegrableOn (fun y => (eEval L (GF l') y) ^ 2 * Real.exp (2 * δ * y 1)) T_open volume ∧
        AEStronglyMeasurable (eEval L (GF l')) (volume.restrict T_open) := by
      intro L
      induction L with
      | nil =>
        intro _; exact ⟨by simp [eEval], aestronglyMeasurable_const⟩
      | cons t L ih =>
        intro hL
        obtain ⟨ht_cd, ht_mem, ht_i⟩ := hL t (List.mem_cons_self _ _)
        obtain ⟨hL_i, hL_m⟩ := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
        have ht_m : AEStronglyMeasurable (fun y => t.1 y * GF l' t.2 (phiDisc y))
            (volume.restrict T_open) :=
          ht_cd.continuous.aestronglyMeasurable.mul
            ((hGF l' t.2 ht_mem).2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
        have heval_m : AEStronglyMeasurable (eEval (t :: L) (GF l')) (volume.restrict T_open) := by
          have heq : eEval (t :: L) (GF l') =
              fun y => t.1 y * GF l' t.2 (phiDisc y) + eEval L (GF l') y := by
            funext y; simp [eEval]
          rw [heq]
          exact ht_m.add hL_m
        have hdom := (ht_i.add hL_i).const_mul (2 : ℝ)
        have haesm : AEStronglyMeasurable
            (fun y => (eEval (t :: L) (GF l') y) ^ 2 * Real.exp (2 * δ * y 1))
            (volume.restrict T_open) :=
          (heval_m.pow 2).mul (Real.continuous_exp.comp
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aestronglyMeasurable
        refine ⟨Integrable.mono' hdom haesm (Eventually.of_forall fun y => ?_), heval_m⟩
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        simp only [eEval, List.map_cons, List.sum_cons]
        have h2 : (t.1 y * GF l' t.2 (phiDisc y) + eEval L (GF l') y) ^ 2 ≤
            2 * ((t.1 y * GF l' t.2 (phiDisc y)) ^ 2 + (eEval L (GF l') y) ^ 2) := by
          nlinarith [sq_nonneg (t.1 y * GF l' t.2 (phiDisc y) - eEval L (GF l') y)]
        calc (t.1 y * GF l' t.2 (phiDisc y) + eEval L (GF l') y) ^ 2 * Real.exp (2 * δ * y 1)
            ≤ 2 * ((t.1 y * GF l' t.2 (phiDisc y)) ^ 2 + (eEval L (GF l') y) ^ 2) *
              Real.exp (2 * δ * y 1) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = 2 * ((t.1 y * GF l' t.2 (phiDisc y)) ^ 2 * Real.exp (2 * δ * y 1) +
              (eEval L (GF l') y) ^ 2 * Real.exp (2 * δ * y 1)) := by ring
    exact (hsum_sq (eTerms a_c w) hlist_int).1
  have hJ_ae_tail : ∀ (w : List (Fin 2)), w.length ≤ k →
      ∀ l : Fin 2 × α,
      IntegrableOn (fun y => (J w y l) ^ 2 * Real.exp (2 * δ * y 1)) T_open volume := by
    intro w hw l
    let a₀ : PlaneCoord → ℝ := if l.1 = 0 then fun y => 2 * Real.pi * phiDisc y 1 else fun y => -(phiDisc y 0)
    let a₁ : PlaneCoord → ℝ := if l.1 = 0 then fun y => -(2 * Real.pi * phiDisc y 0) else fun y => -(phiDisc y 1)
    have ha₀ : ExpDecay 1 a₀ := by
      dsimp only [a₀]; split_ifs
      · exact expDecay_const_mul (2 * Real.pi) (expDecay_phiDisc 1)
      · simpa using expDecay_const_mul (-1) (expDecay_phiDisc 0)
    have ha₁ : ExpDecay 1 a₁ := by
      dsimp only [a₁]; split_ifs
      · simpa [neg_mul] using expDecay_const_mul (-(2 * Real.pi)) (expDecay_phiDisc 0)
      · simpa using expDecay_const_mul (-1) (expDecay_phiDisc 1)
    have h0_int := hint_term a₀ ha₀ w hw (0, l.2)
    have h1_int := hint_term a₁ ha₁ w hw (1, l.2)
    have hloc_ae : ∀ y₀ ∈ T_open, ∃ U_loc : Set PlaneCoord, IsOpen U_loc ∧ y₀ ∈ U_loc ∧ U_loc ⊆ T_open ∧
        (fun y => J w y l) =ᵐ[volume.restrict U_loc]
          fun y => eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y := by
      intro y₀ hy₀
      have hy₀_log : -Real.log (r₀ / 2 / 2) < y₀ 1 := by
        have hy₀1 : R₁ < y₀ 1 := hy₀.2.2
        have : r₀ / 2 / 2 = r₀ / 4 := by ring
        rw [this]; linarith [hR₁_def, hR₀_log]
      obtain ⟨B₀, hB₀_o, hy₀B₀, hB₀⟩ := eTerms_weak_ball (r := r₀ / 2) (by linarith)
        (hGF (0, l.2)) ha₀ hy₀_log
      obtain ⟨B₁, hB₁_o, hy₀B₁, hB₁⟩ := eTerms_weak_ball (r := r₀ / 2) (by linarith)
        (hGF (1, l.2)) ha₁ hy₀_log
      let U_loc := (B₀ ∩ B₁) ∩ T_open
      have hU_o : IsOpen U_loc := (hB₀_o.inter hB₁_o).inter hT_open
      have hy₀U : y₀ ∈ U_loc := ⟨⟨hy₀B₀, hy₀B₁⟩, hy₀⟩
      have hU_sub : U_loc ⊆ T_open := inter_subset_right
      have hU_strip : U_loc ⊆ reg.strip := hU_sub.trans hT_sub_strip
      have hJ_U : chartWeakDerivWord U_loc (w.map planeDir)
          (fun y => f y l) (fun y => J w y l) :=
        component (restrictWord (CylinderRegion.isOpen_strip reg) hU_o hU_strip (hJ_strip w hw)) l
      have h0_U : chartWeakDerivWord U_loc (w.map planeDir)
          (fun y => a₀ y * F (phiDisc y) (0, l.2)) (eEval (eTerms a₀ w) (GF (0, l.2))) :=
        restrictWeakDerivWord hB₀_o (inter_subset_left.trans inter_subset_left) _ _ _ (hB₀ w hw)
      have h1_U : chartWeakDerivWord U_loc (w.map planeDir)
          (fun y => a₁ y * F (phiDisc y) (1, l.2)) (eEval (eTerms a₁ w) (GF (1, l.2))) :=
        restrictWeakDerivWord hB₁_o (inter_subset_left.trans inter_subset_right) _ _ _ (hB₁ w hw)
      have hadd_word : ∀ (u : List PlaneCoord) (f₁ f₂ g₁ g₂ : PlaneCoord → ℝ),
          chartWeakDerivWord U_loc u f₁ g₁ → chartWeakDerivWord U_loc u f₂ g₂ →
          chartWeakDerivWord U_loc u (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
        intro u
        induction u with
        | nil =>
          intro f₁ f₂ g₁ g₂ h1 h2
          exact h1.add h2
        | cons v u ihu =>
          intro f₁ f₂ g₁ g₂ ⟨c₁, hc₁, hd₁⟩ ⟨c₂, hc₂, hd₂⟩
          exact ⟨fun y => c₁ y + c₂ y, ihu f₁ f₂ c₁ c₂ hc₁ hc₂, pbAdd_loc hU_o hd₁ hd₂⟩
      have hsum_U := hadd_word (w.map planeDir) _ _ _ _ h0_U h1_U
      have hf_eq_U : (fun y => f y l) =ᵐ[volume.restrict U_loc]
          fun y => a₀ y * F (phiDisc y) (0, l.2) + a₁ y * F (phiDisc y) (1, l.2) := by
        refine (ae_restrict_iff' hU_o.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
        have h := hneck_eq y (hT_sub_R₀ (hU_sub hy)) l
        dsimp only [a₀, a₁]
        split_ifs at h ⊢ <;> exact h
      exact ⟨U_loc, hU_o, hy₀U, hU_sub, weakWordUnique_ae U_loc hU_o (w.map planeDir) _ _ _ _ hf_eq_U hJ_U hsum_U⟩
    choose B_of hB_o hB_mem hB_sub hB_ae using hloc_ae
    have hcov : T_open = ⋃ x : T_open, B_of x.1 x.2 :=
      Subset.antisymm (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hB_mem y hy⟩)
        (iUnion_subset fun x => hB_sub x.1 x.2)
    obtain ⟨s_cnt, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : T_open => B_of x.1 x.2) (fun x => hB_o x.1 x.2)
    have hae_T : (fun y => J w y l) =ᵐ[volume.restrict T_open]
        fun y => eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y := by
      change ∀ᵐ y ∂volume.restrict T_open,
        J w y l = eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y
      rw [hcov, ← hs_cov, ae_restrict_iff' (isOpen_biUnion fun (x : T_open) _ => hB_o x.1 x.2).measurableSet]
      have hall_s : ∀ x ∈ s_cnt, ∀ᵐ y ∂volume, y ∈ B_of x.1 x.2 →
          J w y l = eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y := by
        intro x _
        exact (ae_restrict_iff' (hB_o x.1 x.2).measurableSet).mp (hB_ae x.1 x.2)
      filter_upwards [(ae_ball_iff hs_cnt).mpr hall_s] with y hy hyU
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.mp hyU
      exact hy x hx hyB
    have hdom := (h0_int.add h1_int).const_mul (2 : ℝ)
    have hJ_aesm : AEStronglyMeasurable (fun y => (J w y l) ^ 2 * Real.exp (2 * δ * y 1))
        (volume.restrict T_open) := by
      have h1 : AEStronglyMeasurable (fun y => J w y l) (volume.restrict T_open) := by
        cases w with
        | nil =>
          have h0 : (fun y => f y l) =ᵐ[volume.restrict T_open] fun y => J [] y l :=
            ae_restrict_of_ae_restrict_of_subset hT_sub_strip
              (component (hJ_strip [] (Nat.zero_le _)) l)
          exact (((continuous_apply l).comp_continuousOn
            (hf_cont.mono hT_sub_strip)).aestronglyMeasurable hT_open.measurableSet).congr h0
        | cons d u =>
          obtain ⟨_, _, hd⟩ := component (hJ_strip (d :: u) hw) l
          exact (hd.2.1.mono_set hT_sub_strip).aestronglyMeasurable
      exact (h1.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).aestronglyMeasurable
    refine Integrable.mono' hdom hJ_aesm ?_
    filter_upwards [hae_T] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), hy]
    have h2 : (eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y) ^ 2 ≤
        2 * ((eEval (eTerms a₀ w) (GF (0, l.2)) y) ^ 2 + (eEval (eTerms a₁ w) (GF (1, l.2)) y) ^ 2) := by
      nlinarith [sq_nonneg (eEval (eTerms a₀ w) (GF (0, l.2)) y - eEval (eTerms a₁ w) (GF (1, l.2)) y)]
    calc (eEval (eTerms a₀ w) (GF (0, l.2)) y + eEval (eTerms a₁ w) (GF (1, l.2)) y) ^ 2 *
          Real.exp (2 * δ * y 1)
        ≤ 2 * ((eEval (eTerms a₀ w) (GF (0, l.2)) y) ^ 2 +
          (eEval (eTerms a₁ w) (GF (1, l.2)) y) ^ 2) * Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 2 * ((eEval (eTerms a₀ w) (GF (0, l.2)) y) ^ 2 * Real.exp (2 * δ * y 1) +
          (eEval (eTerms a₁ w) (GF (1, l.2)) y) ^ 2 * Real.exp (2 * δ * y 1)) := by ring
  have hint_tail_T : IntegrableOn (fun y =>
      (∑ m ∈ Finset.range (k + 1), (pieceJets 0 f J y m) ^ 2) *
        Real.exp (2 * δ * reg.distance y)) T_open volume := by
    simp_rw [Finset.sum_mul, hdist]
    refine integrable_finset_sum _ fun m hm => ?_
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    cases m with
    | zero =>
      have hsq : ∀ y, (pieceJets 0 f J y 0) ^ 2 * Real.exp (2 * δ * y 1) =
          ∑ l, (f y l) ^ 2 * Real.exp (2 * δ * y 1) := fun y => by
        simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      simp_rw [hsq]
      refine integrable_finset_sum _ fun l _ => ?_
      have h0_ae : (fun y => f y l) =ᵐ[volume.restrict T_open] fun y => J [] y l :=
        ae_restrict_of_ae_restrict_of_subset hT_sub_strip (component (hJ_strip [] (Nat.zero_le _)) l)
      exact (hJ_ae_tail [] (Nat.zero_le _) l).congr (h0_ae.symm.mono fun y hy => by simp [hy])
    | succ m' =>
      have hsq : ∀ y, (pieceJets 0 f J y (m' + 1)) ^ 2 * Real.exp (2 * δ * y 1) =
          ∑ w : Fin (m' + 1) → Fin 2, ∑ l,
            (J (List.ofFn w) y l) ^ 2 * Real.exp (2 * δ * y 1) := fun y => by
        simp only [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_mul]
      simp_rw [hsq]
      exact integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun l _ =>
        hJ_ae_tail (List.ofFn w) (by rw [List.length_ofFn]; exact hmle) l
  have hmeas_eq : volume.restrict P_tail = volume.restrict T_open := by
    refine Measure.restrict_congr_set ?_
    have hsub : T_open ⊆ P_tail := fun y hy => ⟨hT_sub_per hy, hy.2.2⟩
    rw [ae_eq_set]
    refine ⟨?_, by rw [Set.diff_eq_empty.mpr hsub]; exact measure_empty⟩
    have hzero : volume ({y : PlaneCoord | y 0 = 0} : Set PlaneCoord) = 0 := by
      have hpre : ({y : PlaneCoord | y 0 = 0} : Set PlaneCoord) =
          planeProdEquiv ⁻¹' (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
        ext y; simp [planeProdEquiv_apply, eq_comm]
      rw [hpre, planeProdEquiv_mp.measure_preimage_emb planeProdEquiv.measurableEmbedding,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp
    refine measure_mono_null (fun y hy => ?_) hzero
    simp only [mem_diff, P_tail, T_open, mem_inter_iff, mem_setOf_eq, not_and] at hy
    exact le_antisymm (not_lt.mp fun hpos => hy.2 hpos hy.1.1.2.1 hy.1.2) hy.1.1.1
  rwa [IntegrableOn, hmeas_eq]

/-- Pullback identity from the local disc coordinates `(ψ_disc, κ, F)` to the cylindrical end
`g.neckForm p (formOfRep B H) j b` on `{y | max 0 (-Real.log (r₀ / 4)) < y 1}`. -/
private lemma neck_zero_branch_pullback {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (j : Fin g.D.N) (b : Bool)
    (ψ_disc : PlaneCoord → g.D.Riem p) (κ : ℂ → g.D.Riem p) (r₀ : ℝ)
    (F : PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ)
    (hκ_def : ∀ z, κ z = ψ_disc (cToP z))
    (hκr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (Metric.ball 0 r₀))
    (hF_eq_reg : ∀ x ∈ Metric.ball (0 : PlaneCoord) r₀,
      ((g.D.norm p).ν (ψ_disc x)).val ∈ g.D.reg →
      ∀ l : Fin 2 × G.UnitFrame (I := I),
        g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (ψ_disc x))) (g.node j)
          (formOfRep B H (ψ_disc x) (g.deriv p ψ_disc x (planeDir l.1)))) l.2 = F x l)
    (hrep : ∀ y : PlaneCoord, max 0 (-Real.log (r₀ / 4)) < y 1 →
      disc y ∈ Metric.ball (0 : ℂ) r₀ ∧ y ∈ wide (p.1 j) ∧
      g.c.endPt p j b y = (g.D.norm p).ν (κ (disc y)) ∧ g.c.cyl p j b y = κ (disc y)) :
    ∀ y : PlaneCoord, max 0 (-Real.log (r₀ / 4)) < y 1 → ∀ l : Fin 2 × G.UnitFrame (I := I),
      g.neckForm p (formOfRep B H) j b y l =
        (if l.1 = 0 then (2 * Real.pi * phiDisc y 1) * F (phiDisc y) (0, l.2) +
          (-(2 * Real.pi * phiDisc y 0)) * F (phiDisc y) (1, l.2)
        else (-(phiDisc y 0)) * F (phiDisc y) (0, l.2) +
          (-(phiDisc y 1)) * F (phiDisc y) (1, l.2)) := by
  letI := I.J.ac.manifold
  have hcyl := ((hg.2.2.1.2 p hp).2.2 j).2.2.2
  set R₀ : ℝ := max 0 (-Real.log (r₀ / 4))
  intro y hy l
  obtain ⟨hdr, hyw, hep, hck⟩ := hrep y hy
  have hopen : IsOpen {z : PlaneCoord | R₀ < z 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have heqc : g.c.cyl p j b =ᶠ[𝓝 y] κ ∘ disc :=
    eventually_of_mem (hopen.mem_nhds hy) fun z hz => (hrep z hz).2.2.2
  have hκd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y) :=
    (hκr.contMDiffAt (Metric.isOpen_ball.mem_nhds hdr)).mdifferentiableAt (by exact_mod_cast le_top)
  have hdd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y :=
    (contDiff_disc_inf.differentiable (by simp) y).mdifferentiableAt
  have hderiv : g.deriv p (g.c.cyl p j b) y (planeDir l.1) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y) (fderiv ℝ disc y (planeDir l.1)) := by
    have e1 := DFunLike.congr_fun (heqc.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))) (planeDir l.1)
    have e2 := DFunLike.congr_fun (mfderiv_comp y hκd hdd) (planeDir l.1)
    refine e1.trans (e2.trans ?_)
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y (planeDir l.1)) = _
    rw [mfderiv_eq_fderiv]; rfl
  have hψ_deriv : ∀ d' : Fin 2, g.deriv p ψ_disc (phiDisc y) (planeDir d') =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y) (pToC (planeDir d')) := by
    intro d'
    have hp_d : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) pToC (phiDisc y) :=
      pToC.contDiff.contMDiff.mdifferentiableAt (by exact_mod_cast le_top)
    have hκd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (pToC (phiDisc y)) := by
      rwa [phiDisc, pToC_cToP]
    have hψ_eq_κp : ψ_disc = κ ∘ pToC := funext fun x => by simp [hκ_def, cToP_pToC]
    have e := DFunLike.congr_fun (mfderiv_comp (phiDisc y) hκd' hp_d) (planeDir d')
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ_disc (phiDisc y) (planeDir d') = _
    rw [hψ_eq_κp, e]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (pToC (phiDisc y))
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) pToC (phiDisc y) (planeDir d')) = _
    rw [mfderiv_eq_fderiv, pToC.hasFDerivAt.fderiv, phiDisc, pToC_cToP]; rfl
  have hphi_r₀ : phiDisc y ∈ Metric.ball (0 : PlaneCoord) r₀ := by
    rw [mem_ball_zero_iff, ← norm_pToC, phiDisc, pToC_cToP]
    exact mem_ball_zero_iff.mp hdr
  have hψκ : ψ_disc (phiDisc y) = κ (disc y) := (hκ_def (disc y)).symm
  have hreg_phi : ((g.D.norm p).ν (ψ_disc (phiDisc y))).val ∈ g.D.reg := by
    rw [hψκ, ← hep]
    exact ((hcyl b).2 y hyw).2.1
  have hlin : ∀ (c₀ c₁ : ℝ),
      g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (κ (disc y)))) (g.node j)
        (formOfRep B H (κ (disc y))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y) (c₀ • (1 : ℂ) + c₁ • Complex.I)))) l.2 =
      c₀ * F (phiDisc y) (0, l.2) + c₁ * F (phiDisc y) (1, l.2) := by
    intro c₀ c₁
    obtain ⟨lf, hlf⟩ := (formOfRep_zeroOne B H (κ (disc y))).1
    have hbasis : ∀ d' : Fin 2,
        g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (κ (disc y)))) (g.node j)
          (lf (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (disc y) (pToC (planeDir d'))))) l.2 =
        F (phiDisc y) (d', l.2) := by
      intro d'
      have h := hF_eq_reg (phiDisc y) hphi_r₀ hreg_phi (d', l.2)
      dsimp only at h
      rw [hψ_deriv d', hψκ, hlf] at h
      exact h
    rw [hlf, map_add, _root_.map_smul, _root_.map_smul, map_add, _root_.map_smul, _root_.map_smul,
      map_add, _root_.map_smul, _root_.map_smul, map_add, _root_.map_smul, _root_.map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← pToC_planeDir_0, ← pToC_planeDir_1, hbasis 0, hbasis 1]
  change g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
    (formOfRep B H (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l.1)))) l.2 = _
  rw [hep, hck, hderiv]
  rcases l with ⟨d, i⟩
  dsimp only
  fin_cases d
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [fderiv_disc_0]
    exact hlin (2 * Real.pi * phiDisc y 1) (-(2 * Real.pi * phiDisc y 0))
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [fderiv_disc_1]
    exact hlin (-(phiDisc y 0)) (-(phiDisc y 1))

/-- Local disc representation on one branch `b` of an unsmoothed node `p.1 j = 0`. -/
private lemma neck_zero_branch_disc {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) :
    ∃ (r₀ : ℝ) (F : PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ),
      0 < r₀ ∧ ContinuousOn F (Metric.ball (0 : PlaneCoord) r₀) ∧
      IsChartSobolevVec (Metric.ball (0 : PlaneCoord) (r₀ / 2)) (g.D.k - 1) 2 F ∧
      ∀ y : PlaneCoord, max 0 (-Real.log (r₀ / 4)) < y 1 →
        ∀ l : Fin 2 × G.UnitFrame (I := I),
          g.neckForm p (formOfRep B H) j b y l =
            (if l.1 = 0 then (2 * Real.pi * phiDisc y 1) * F (phiDisc y) (0, l.2) +
              (-(2 * Real.pi * phiDisc y 0)) * F (phiDisc y) (1, l.2)
            else (-(phiDisc y 0)) * F (phiDisc y) (0, l.2) +
              (-(phiDisc y 1)) * F (phiDisc y) (1, l.2)) := by
  letI := I.J.ac.manifold
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  have hn := hg.2.2.1
  have hN := (hn.2 p hp).2.2 j
  have hQ : IsOpen (g.c.pair p j '' ann 0 2) := by
    have := hN.2.1
    change IsOpen (g.c.pair p j '' ann (p.1 j) 2) at this
    rwa [ha] at this
  have hgP : ∀ w ∈ ann 0 2, g.c.xy j (g.c.pair p j w).val = w := fun w hw =>
    hN.2.2.1 w (by rw [ha]; exact hw)
  have hgc : ContinuousOn (fun q : g.D.C p => g.c.xy j q.val) (g.c.pair p j '' ann 0 2) :=
    (hn.1 j).1.continuousOn.comp continuous_subtype_val.continuousOn
      (by rintro q ⟨w, hw, rfl⟩; exact ⟨p, hp, w, by rw [ha]; exact hw, rfl⟩)
  have hPc : ContinuousOn (fun w => g.c.pair p j w) (ann 0 2) := by
    have h2 : ContinuousOn (fun w => (g.c.pair p j w).val) (ann 0 2) :=
      (hn.1 j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun w hw => ⟨hp, show w ∈ ann (p.1 j) 2 by rw [ha]; exact hw⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
  have hfin : ((g.D.norm p).ν ⁻¹' {g.c.pair p j 0}).Finite := by
    have hns : (g.c.pair p j 0).val ∉ g.D.reg :=
      ((hn.2 p hp).1 (g.c.pair p j 0)).2 ⟨j, ha, rfl⟩
    obtain ⟨z1, z2, -, hz12⟩ := (g.D.norm p).two_lifts _ hns
    exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).1 hq)
  have h20 : ‖(0 : ℂ)‖ < 2 := by simp
  obtain ⟨ζ, hζ, haxis⟩ := one_axis (g.D.norm p).ν (g.D.norm p).continuous
    (g.D.norm p).onto (fun w => g.c.pair p j w) (fun q => g.c.xy j q.val) hQ hgc hgP hPc
    hfin b 0 h20
  set O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p j '' ann 0 2) with hOdef
  have hO : IsOpen O := hQ.preimage (g.D.norm p).continuous
  have hm : inc b 0 ∈ ann 0 2 := inc_mem h20
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun z => g.c.xy j ((g.D.norm p).ν z).val) O :=
    (hn.1 j).1.comp (g.D.norm p).smooth.contMDiffOn (by
      rintro z ⟨w, hw, e⟩
      exact ⟨p, hp, w, by rw [ha]; exact hw, congrArg Subtype.val e⟩)
  set f : g.D.Riem p → ℂ := fun z => cmp b (g.c.xy j ((g.D.norm p).ν z).val) with hfdef
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O :=
    (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = 0 := by
    change cmp b (g.c.xy j ((g.D.norm p).ν ζ).val) = 0
    rw [hζ, hgP _ hm, cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun s => (g.c.pair p j (inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × (ℂ × ℂ)) ∞
        (fun s : ℂ => (p, inc b s)) := (contDiff_const.prod (contDiff_inc b)).contMDiff
    exact (hn.1 j).2.comp h1.contMDiffOn (fun s hs => ⟨hp,
      show inc b s ∈ ann (p.1 j) 2 by rw [ha]; exact inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => ((g.D.norm p).ν z).val) =ᶠ[𝓝 ζ]
      (fun s => (g.c.pair p j (inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw, e⟩ := hzO
    have hgw : g.c.xy j ((g.D.norm p).ν z).val = w := by rw [← e]; exact hgP w hw
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    change ((g.D.norm p).ν z).val =
      (g.c.pair p j (inc b (cmp b (g.c.xy j ((g.D.norm p).ν z).val)))).val
    rw [hgw, inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      (fun s => (g.c.pair p j (inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0 : ℂ) 2 := by rw [hfζ]; simp
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    intro v w e
    apply (g.D.norm p).immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ))
      (I' := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    exact (DFunLike.congr_fun e1 v).trans ((congrArg _ e).trans (DFunLike.congr_fun e1 w).symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    let L : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ).toLinearMap
    exact ⟨hinj, LinearMap.surjective_of_injective (f := L) hinj⟩
  obtain ⟨ψ_disc, κ, r₀, F, hr₀, hκ_def, hκr, hall, hF_cont, hF_sob, hF_eq_reg⟩ :=
    neck_zero_local_disc hg hp B H hHcd hHsob hcompat j ha b hζ haxis hO hζO hfs hfζ hbij
  have hcyl := hN.2.2.2
  have hrep : ∀ y : PlaneCoord, max 0 (-Real.log (r₀ / 4)) < y 1 →
      disc y ∈ Metric.ball (0 : ℂ) r₀ ∧ y ∈ wide (p.1 j) ∧
      g.c.endPt p j b y = (g.D.norm p).ν (κ (disc y)) ∧ g.c.cyl p j b y = κ (disc y) := by
    intro y hy
    have hy0 : 0 < y 1 := lt_of_le_of_lt (le_max_left _ _) hy
    have hdr4 : ‖disc y‖ < r₀ / 4 := by
      rw [disc_norm]
      calc Real.exp (-y 1) < Real.exp (Real.log (r₀ / 4)) :=
            Real.exp_lt_exp.mpr (by linarith [le_max_right 0 (-Real.log (r₀ / 4))])
        _ = r₀ / 4 := Real.exp_log (by linarith)
    have hdr : disc y ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff]; linarith
    have hyw : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
    obtain ⟨hO', hax, hfκ', -⟩ := hall _ hdr
    obtain ⟨w, hw, e⟩ := hO'
    have hgw : g.c.xy j ((g.D.norm p).ν (κ (disc y))).val = w := by rw [← e]; exact hgP w hw
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hax
    have hcw : cmp b w = disc y := by rw [← hgw]; exact hfκ'
    have hinc : inc b (disc y) = w := by rw [← hcw]; exact inc_cmp hzero
    have hνκ : (g.D.norm p).ν (κ (disc y)) = g.c.pair p j (inc b (disc y)) := by
      rw [hinc]; exact e.symm
    have hep : g.c.endPt p j b y = (g.D.norm p).ν (κ (disc y)) := by
      rw [((hcyl b).2 y hyw).1, hνκ, ha, box_zero]
    exact ⟨hdr, hyw, hep, (g.D.norm p).unique_lift _ _ ((hcyl b).2 y hyw).2.1 hep⟩
  exact ⟨r₀, F, hr₀, hF_cont, hF_sob,
    neck_zero_branch_pullback hg hp B H j b ψ_disc κ r₀ F hκ_def hκr hF_eq_reg hrep⟩

/-- For an unsmoothed node `p.1 j = 0`, `formOfRep B H` has finite weighted end energy on both
branches `b : Bool`. -/
theorem neck_cylSq_zero {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (j : Fin g.D.N) (ha : p.1 j = 0) :
    ∃ r, CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (formOfRep B H) j) 0 r := by
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  have hend : ∀ b : Bool,
      ∃ s, HasPieceNormSq (CylinderRegion.positive 0) 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (formOfRep B H) j b) s := by
    intro b
    obtain ⟨r₀, F, hr₀, hF_cont, hF_sob, hneck_eq⟩ :=
      neck_zero_branch_disc hg hp B H hHcd hHsob hcompat j ha b
    set R₀ : ℝ := max 0 (-Real.log (r₀ / 4)) with hR₀_def
    obtain ⟨hWO, hvalidW, hcontW, hlocW, hfper⟩ :=
      neck_local_data hg hp B H hHcd hHsob hcompat j b
    let reg := CylinderRegion.positive 0
    have hstrip_W : reg.strip ⊆
        wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j b y), g.node j)) ⁻¹' g.tube.target :=
      fun y hy => hvalidW ⟨le_of_lt hy, Or.inl ha⟩
    obtain ⟨J, hJ_W⟩ := glueOrdered hWO hlocW
    have hJ_strip : HasCovJet reg.strip 0 (g.D.k - 1) (g.neckForm p (formOfRep B H) j b) J :=
      fun w hw => restrictWord hWO (CylinderRegion.isOpen_strip reg) hstrip_W (hJ_W w hw)
    let R₁ : ℝ := R₀ + 1
    let P_fin : Set PlaneCoord := reg.period ∩ {y : PlaneCoord | y 1 ≤ R₁}
    let P_tail : Set PlaneCoord := reg.period ∩ {y : PlaneCoord | R₁ < y 1}
    have hper_eq : reg.period = P_fin ∪ P_tail := by
      ext y; simp only [P_fin, P_tail, mem_union, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro hy; by_cases h : y 1 ≤ R₁
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, lt_of_not_ge h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hbox_W : box2Local 0 R₁ ⊆
        wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j b y), g.node j)) ⁻¹' g.tube.target := by
      rintro x ⟨q, ⟨-, hq⟩, rfl⟩
      exact hvalidW ⟨hq.1, Or.inl ha⟩
    obtain ⟨V₀, hV₀_open, hbox_V₀, hV₀_cl, hV₀_comp⟩ :=
      exists_open_between_and_isCompact_closure (isCompact_box2Local 0 R₁) hWO hbox_W
    have hsob_V₀ : IsChartSobolevVec V₀ (g.D.k - 1) 2 (g.neckForm p (formOfRep B H) j b) :=
      fun l => hlocW l V₀ hV₀_open ⟨hV₀_comp, hV₀_cl⟩
    have hJ_V₀ : HasCovJet V₀ 0 (g.D.k - 1) (g.neckForm p (formOfRep B H) j b) J :=
      fun w hw => restrictWord hWO hV₀_open (subset_closure.trans hV₀_cl) (hJ_W w hw)
    have hint_V₀ := integrableOn_jetSum_of_sobolev hV₀_open hsob_V₀ hJ_V₀
    have hPfin_box : P_fin ⊆ box2Local 0 R₁ := fun y hy =>
      mem_box2Local ⟨hy.1.1, le_of_lt hy.1.2.1⟩ ⟨hy.1.2.2, hy.2⟩
    have hw_cont : Continuous (fun y : PlaneCoord => Real.exp (2 * g.D.δ * reg.distance y)) :=
      Real.continuous_exp.comp (continuous_const.mul (CylinderRegion.continuous_distance reg))
    obtain ⟨M_w, hM_w⟩ := (isCompact_box2Local 0 R₁).exists_bound_of_continuousOn hw_cont.continuousOn
    have hPfin_meas : MeasurableSet P_fin :=
      (measurableSet_period_pos 0).inter
        (measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable measurable_const)
    have hint_fin : IntegrableOn (fun y =>
        (∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (formOfRep B H) j b) J y m) ^ 2) *
          Real.exp (2 * g.D.δ * reg.distance y)) P_fin volume := by
      have hint_base := hint_V₀.mono_set (hPfin_box.trans hbox_V₀)
      refine Integrable.mono' (hint_base.const_mul (max M_w 0))
        (hint_base.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hPfin_meas).mpr (Eventually.of_forall fun y hy => ?_)
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (formOfRep B H) j b) J y m) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_nn : 0 ≤ Real.exp (2 * g.D.δ * reg.distance y) := (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hsum_nn hexp_nn), mul_comm (max M_w 0)]
      refine mul_le_mul_of_nonneg_left ?_ hsum_nn
      have hb := hM_w y (hPfin_box hy)
      rw [Real.norm_of_nonneg hexp_nn] at hb
      exact hb.trans (le_max_left M_w 0)
    have hint_tail : IntegrableOn (fun y =>
        (∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (formOfRep B H) j b) J y m) ^ 2) *
          Real.exp (2 * g.D.δ * reg.distance y)) P_tail volume :=
      end_tail_integrable hδ1 hr₀ hF_cont hF_sob (hcontW.mono hstrip_W) hJ_strip hR₀_def hneck_eq
    have hint_tot : IntegrableOn (fun y =>
        (∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (formOfRep B H) j b) J y m) ^ 2) *
          Real.exp (2 * g.D.δ * reg.distance y)) reg.period volume := by
      rw [hper_eq]
      exact hint_fin.union hint_tail
    exact ⟨frameNormSq (0 : (Fin 2 × G.UnitFrame (I := I)) → ℝ) +
      ∫ y in reg.period, (∑ m ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (g.neckForm p (formOfRep B H) j b) J y m) ^ 2) *
        Real.exp (2 * g.D.δ * reg.distance y),
      J, hJ_strip, hint_tot, rfl⟩
  obtain ⟨sT, hsT⟩ := hend true
  obtain ⟨sF, hsF⟩ := hend false
  have hstrip : (CylinderRegion.positive 0).strip ⊆ wide (p.1 j) := fun z (hz : (0 : ℝ) < z 1) =>
    ⟨by linarith, Or.inl ha⟩
  obtain ⟨-, hvalidT, hcontT, -, hperT⟩ := neck_local_data hg hp B H hHcd hHsob hcompat j true
  obtain ⟨-, hvalidF, hcontF, -, hperF⟩ := neck_local_data hg hp B H hHcd hHsob hcompat j false
  refine ⟨sT + sF, ?_⟩
  unfold CylSq
  dsimp only
  rw [if_pos ha]
  refine ⟨sT, sF, ?_, ?_, rfl⟩
  · exact ⟨hcontT.mono hvalidT,
      (ae_restrict_iff' (CylinderRegion.isOpen_strip _).measurableSet).mpr
        (ae_of_all _ fun y hy => hperT y (hstrip hy)),
      rfl, hsT⟩
  · exact ⟨hcontF.mono hvalidF,
      (ae_restrict_iff' (CylinderRegion.isOpen_strip _).measurableSet).mpr
        (ae_of_all _ fun y hy => hperF y (hstrip hy)),
      rfl, hsF⟩

/-- `formOfRep B H` has finite weighted target energy `g.TargetSq p (formOfRep B H) r`. -/
theorem exists_targetSq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) :
    ∃ r, g.TargetSq p (formOfRep B H) r := by
  have hcore : ∀ i : Fin g.c.m, ∃ r, CompactSq (g.D.k - 1) (g.coreForm p (formOfRep B H) i) r :=
    fun i => core_compactSq hg hp B H hHcd hHsob hcompat i
  have hneck : ∀ j : Fin g.D.N,
      ∃ r, CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (formOfRep B H) j) 0 r := by
    intro j
    by_cases ha : p.1 j = 0
    · exact neck_cylSq_zero hg hp B H hHcd hHsob hcompat j ha
    · exact neck_cylSq_nonzero hg hp B H hHcd hHsob hcompat j ha
  choose rc hrc using hcore
  choose rn hrn using hneck
  exact ⟨(∑ i, rc i) + (∑ j, rn j), formOfRep_zeroOne B H, rc, rn, hrc, hrn, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
