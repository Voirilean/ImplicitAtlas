import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetUnique

/-!
# Classical Smoothness to Weak Jets and Neck Exponential Integrals

Provides:
1. `partialWord` and `hasCovJet_of_contDiffOn`: any `ContDiffOn ℝ ∞` function on an open
   set `U` has `HasCovJet U 0 k` witnessed by its classical iterated directional derivatives.
2. `neck_exp_integral_le`: uniform integral bound `≤ 1 / (1 - δ)` for
   `e^{-2(1-δ) dist(y)}` on `(CylinderRegion.finite 0 (6*S)).period`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Classical iterated directional derivative along a word of coordinate directions. -/
def partialWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Fin 2) → (PlaneCoord → E) → (PlaneCoord → E)
  | [], f => f
  | d :: w, f => fun x => fderiv ℝ (partialWord w f) x (planeDir d)

lemma partialWord_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (partialWord w f) U
  | [] => hf
  | d :: w =>
    ((partialWord_contDiffOn hU hf w).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Measure-preserving equivalence `PlaneCoord ≃ᵐ ℝ × ℝ` sending `y ↦ (y 0, y 1)`. -/
def planeCoordMeasurableEquiv : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow)

lemma volume_preserving_planeCoordMeasurableEquiv :
    MeasurePreserving planeCoordMeasurableEquiv volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

/-- 1D FTC helper: if `g` has continuous derivative `dg` and both vanish outside `[-M, M]`,
then `∫ t, dg t = 0`. -/
private lemma integral_eq_zero_of_hasDerivAt_compact {g dg : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t, HasDerivAt g (dg t) t) (hcont : Continuous dg)
    (hg_zero : g M = 0 ∧ g (-M) = 0)
    (hdg_zero : ∀ t, t ∉ Icc (-M) M → dg t = 0) : ∫ t : ℝ, dg t = 0 := by
  have heq : (∫ t : ℝ, dg t) = ∫ t in (-M)..M, dg t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -M := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    by_cases hmem : t ∈ Ioc (-M) M
    · simp [hmem]
    · have hnot : t ∉ Icc (-M) M := fun ⟨h1, h2⟩ =>
        hmem ⟨lt_of_le_of_ne h1 (Ne.symm ht), h2⟩
      simp [hmem, hdg_zero t hnot]
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _), hg_zero.1, hg_zero.2, sub_self]

/-- Integration by parts in direction `planeDir d` for a `C¹` function on an open set `U`. -/
lemma chartWeakDeriv_of_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ 1 f U) (d : Fin 2) :
    chartWeakDeriv U (planeDir d) f (fun x => fderiv ℝ f x (planeDir d)) := by
  have hfc : ContinuousOn f U := hf.continuousOn
  have hdfc : ContinuousOn (fun x => fderiv ℝ f x (planeDir d)) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ⟨hfc.locallyIntegrableOn hU.measurableSet, hdfc.locallyIntegrableOn hU.measurableSet,
    fun φ hφ => ?_⟩
  rcases hφ with ⟨hφ_smooth, hφ_cpt, hφ_sub⟩
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth 1
  have hφ_zero_off : ∀ x ∉ tsupport φ, φ x = 0 ∧ fderiv ℝ φ x = 0 := by
    intro x hx
    refine ⟨image_eq_zero_of_nmem_tsupport hx, ?_⟩
    have hφ0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with z hz
      exact image_eq_zero_of_nmem_tsupport hz
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hφ0, fderiv_const]; rfl
  let g : PlaneCoord → ℝ := fun x => if x ∈ U then f x * φ x else 0
  let dg : PlaneCoord → ℝ := fun x =>
    if x ∈ U then fderiv ℝ f x (planeDir d) * φ x + f x * fderiv ℝ φ x (planeDir d) else 0
  have hg_hasDeriv : ∀ x : PlaneCoord,
      HasDerivAt (fun t : ℝ => g (x + t • planeDir d)) (dg x) 0 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ U := hφ_sub hx
      have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hxU
      have hline : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • planeDir d ∈ U :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using hU_nhds)
      have heq : (fun t : ℝ => g (x + t • planeDir d)) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => f (x + t • planeDir d) * φ (x + t • planeDir d)) := by
        filter_upwards [hline] with t ht; simp [g, ht]
      have hlin : HasDerivAt (fun t : ℝ => x + t • planeDir d) (planeDir d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir d)).const_add x
      have h1 : HasDerivAt (fun t : ℝ => f (x + t • planeDir d)) (fderiv ℝ f x (planeDir d)) 0 := by
        have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • planeDir d) := by
          simpa using ((hf.differentiableOn le_rfl).differentiableAt hU_nhds).hasFDerivAt
        exact hf_at.comp_hasDerivAt 0 hlin
      have h2 : HasDerivAt (fun t : ℝ => φ (x + t • planeDir d)) (fderiv ℝ φ x (planeDir d)) 0 := by
        have hφ_at : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • planeDir d) := by
          simpa using (hφ_c1.differentiable le_rfl x).hasFDerivAt
        exact hφ_at.comp_hasDerivAt 0 hlin
      have hprod := h1.mul h2
      simp only [zero_smul, add_zero] at hprod
      rw [show dg x = fderiv ℝ f x (planeDir d) * φ x + f x * fderiv ℝ φ x (planeDir d) by simp [dg, hxU]]
      exact hprod.congr_of_eventuallyEq heq
    · have hnot : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
      have hline : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • planeDir d ∈ (tsupport φ)ᶜ :=
        (show Continuous (fun t : ℝ => x + t • planeDir d) from
          continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hnot)
      have heq : (fun t : ℝ => g (x + t • planeDir d)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hline] with t ht; simp [g, (hφ_zero_off _ ht).1]
      rw [show dg x = 0 by simp [dg, (hφ_zero_off x hx).1, (hφ_zero_off x hx).2]]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq
  have hdg_cont : Continuous dg := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds (hφ_sub hx)
      have heq : dg =ᶠ[𝓝 x] fun y => fderiv ℝ f y (planeDir d) * φ y +
          f y * fderiv ℝ φ y (planeDir d) := by
        filter_upwards [hU_nhds] with y hy; simp [dg, hy]
      exact (((hdfc.continuousAt hU_nhds).mul hφ_c1.continuous.continuousAt).add
        ((hfc.continuousAt hU_nhds).mul
          (((hφ_c1.continuous_fderiv le_rfl).clm_apply continuous_const).continuousAt))).congr heq.symm
    · have heq : dg =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [dg, (hφ_zero_off y hy).1, (hφ_zero_off y hy).2]
      exact continuousAt_const.congr heq.symm
  have hdg_cpt : HasCompactSupport dg := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cpt fun x hx => ?_
    by_contra hnot
    exact hx (by simp [dg, (hφ_zero_off x hnot).1, (hφ_zero_off x hnot).2])
  have hdg_int : Integrable dg volume := hdg_cont.integrable_of_hasCompactSupport hdg_cpt
  have hint_zero : ∫ x : PlaneCoord, dg x = 0 := by
    obtain ⟨R, hR⟩ := hφ_cpt.isBounded.subset_ball (0 : PlaneCoord)
    let M : ℝ := max R 1
    have hM0 : 0 ≤ M := by positivity
    have hlarge : ∀ x : PlaneCoord, M ≤ ‖x‖ → g x = 0 ∧ dg x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport φ := fun h => by
        have := hR h; simp only [Metric.mem_ball, dist_zero_right] at this
        linarith [le_max_left R 1]
      exact ⟨by simp [g, (hφ_zero_off x hnot).1],
        by simp [dg, (hφ_zero_off x hnot).1, (hφ_zero_off x hnot).2]⟩
    have hsymm_mp : MeasurePreserving planeCoordMeasurableEquiv.symm volume volume :=
      MeasurePreserving.symm planeCoordMeasurableEquiv volume_preserving_planeCoordMeasurableEquiv
    have hpull := hsymm_mp.integral_comp' (g := dg)
    rw [← hpull]
    have hint_prod : Integrable (fun p : ℝ × ℝ => dg (planeCoordMeasurableEquiv.symm p)) volume :=
      (hsymm_mp.integrable_comp_emb planeCoordMeasurableEquiv.symm.measurableEmbedding).mpr hdg_int
    have hsymm_eq : ∀ a b : ℝ, planeCoordMeasurableEquiv.symm (a, b) = !₂[a, b] := by
      intro a b; ext i; fin_cases i <;> rfl
    have hcoord : ∀ (y : PlaneCoord) (i : Fin 2), |y i| ≤ ‖y‖ := fun y i => by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun j : Fin 2 => ‖y j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    fin_cases d
    · rw [MeasureTheory.integral_prod_symm _ hint_prod]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
      simp_rw [hsymm_eq]
      refine integral_eq_zero_of_hasDerivAt_compact (g := fun u => g !₂[u, s]) hM0 (fun t => ?_) ?_ ⟨?_, ?_⟩ (fun t ht => ?_)
      · have hcomp : (fun u : ℝ => g !₂[u, s]) = fun u : ℝ => g (!₂[t, s] + (u - t) • planeDir 0) := by
          funext u; congr 1; ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
        let f1 : ℝ → ℝ := fun u => u - t
        have h0 : HasDerivAt (fun u : ℝ => g (!₂[t, s] + u • planeDir 0)) (dg !₂[t, s]) (f1 t) := by
          simpa [f1] using hg_hasDeriv !₂[t, s]
        rw [hcomp]; simpa [f1] using h0.comp t ((hasDerivAt_id' t).sub_const t)
      · have hlin_eq : (fun u : ℝ => (!₂[u, s] : PlaneCoord)) = fun u => !₂[0, s] + u • planeDir 0 := by
          funext u; ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
        exact hdg_cont.comp (hlin_eq ▸ (continuous_const.add (continuous_id.smul continuous_const)))
      · exact (hlarge !₂[M, s] (by simpa [abs_of_nonneg hM0] using hcoord !₂[M, s] 0)).1
      · exact (hlarge !₂[-M, s] (by simpa [abs_of_nonneg hM0] using hcoord !₂[-M, s] 0)).1
      · refine (hlarge !₂[t, s] ?_).2
        have hlt : M < |t| := by
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
          · rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
        exact hlt.le.trans (by simpa using hcoord !₂[t, s] 0)
    · rw [MeasureTheory.integral_prod _ hint_prod]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp_rw [hsymm_eq]
      refine integral_eq_zero_of_hasDerivAt_compact (g := fun u => g !₂[t, u]) hM0 (fun s => ?_) ?_ ⟨?_, ?_⟩ (fun s hs => ?_)
      · have hcomp : (fun u : ℝ => g !₂[t, u]) = fun u : ℝ => g (!₂[t, s] + (u - s) • planeDir 1) := by
          funext u; congr 1; ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
        let f1 : ℝ → ℝ := fun u => u - s
        have h0 : HasDerivAt (fun u : ℝ => g (!₂[t, s] + u • planeDir 1)) (dg !₂[t, s]) (f1 s) := by
          simpa [f1] using hg_hasDeriv !₂[t, s]
        rw [hcomp]; simpa [f1] using h0.comp s ((hasDerivAt_id' s).sub_const s)
      · have hlin_eq : (fun u : ℝ => (!₂[t, u] : PlaneCoord)) = fun u => !₂[t, 0] + u • planeDir 1 := by
          funext u; ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
        exact hdg_cont.comp (hlin_eq ▸ (continuous_const.add (continuous_id.smul continuous_const)))
      · exact (hlarge !₂[t, M] (by simpa [abs_of_nonneg hM0] using hcoord !₂[t, M] 1)).1
      · exact (hlarge !₂[t, -M] (by simpa [abs_of_nonneg hM0] using hcoord !₂[t, -M] 1)).1
      · refine (hlarge !₂[t, s] ?_).2
        have hlt : M < |s| := by
          simp only [mem_Icc, not_and_or, not_le] at hs
          rcases hs with h | h
          · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
          · rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
        exact hlt.le.trans (by simpa using hcoord !₂[t, s] 1)
  have hint_U : ∫ x in U, (fderiv ℝ f x (planeDir d) * φ x + f x * fderiv ℝ φ x (planeDir d)) = 0 := by
    rw [← hint_zero, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [dg, hx]
  have hint_of_supp : ∀ h : PlaneCoord → ℝ, ContinuousOn h (tsupport φ) →
      (∀ x ∉ tsupport φ, h x = 0) → IntegrableOn h U volume := by
    intro h hc hz
    have ht : IntegrableOn h (tsupport φ) volume := hc.integrableOn_compact hφ_cpt
    rw [← integrable_indicator_iff hU.measurableSet]
    rw [← integrable_indicator_iff (isClosed_tsupport φ).measurableSet] at ht
    refine ht.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp [hx, hφ_sub hx]
    · by_cases hxu : x ∈ U <;> simp [hx, hxu, hz x hx]
  have hint1 := hint_of_supp (fun x => fderiv ℝ f x (planeDir d) * φ x)
    ((hdfc.mono hφ_sub).mul hφ_c1.continuous.continuousOn)
    (fun x hx => by simp [(hφ_zero_off x hx).1])
  have hint2 := hint_of_supp (fun x => f x * fderiv ℝ φ x (planeDir d))
    ((hfc.mono hφ_sub).mul ((hφ_c1.continuous_fderiv le_rfl).continuousOn.clm_apply continuousOn_const))
    (fun x hx => by simp [(hφ_zero_off x hx).2])
  rw [integral_add hint1 hint2] at hint_U
  linarith

/-- A `ContDiffOn ℝ ∞` function on an open set `U` has `HasCovJet U 0 k` given by `partialWord`. -/
lemma hasCovJet_of_contDiffOn {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    HasCovJet U 0 k f (fun w => partialWord w f) := by
  intro w hw
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons d w ih =>
    refine ⟨partialWord w f, ih (Nat.le_of_succ_le hw), partialWord (d :: w) f, ?_, by simp⟩
    intro i
    have hw_sm : ContDiffOn ℝ ∞ (partialWord w f) U := partialWord_contDiffOn hU hf w
    have hcomp : ContDiffOn ℝ 1 (fun x => partialWord w f x i) U :=
      ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn hw_sm).of_le (by simp)
    have hwd := chartWeakDeriv_of_contDiffOn hU hcomp d
    have hderiv_eq : EqOn (fun x => fderiv ℝ (fun y => partialWord w f y i) x (planeDir d))
        (fun x => partialWord (d :: w) f x i) U := by
      intro x hx
      have hdiff : DifferentiableAt ℝ (partialWord w f) x :=
        (hw_sm.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
      have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt
      change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) i) ∘ partialWord w f) x (planeDir d) = _
      rw [hproj.fderiv]; rfl
    exact chartWeakDeriv_congr_right
      ((ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall hderiv_eq)) hwd

/-- Uniform integral bound on a bubble neck `[0, 6*S] × [0, 1)` for `e^{-2(1-δ) min(s, 6S-s)}`. -/
lemma neck_exp_integral_le {δ S : ℝ} (hδ1 : δ < 1) (hS : 0 < S) :
    ∫ y in (CylinderRegion.finite 0 (6 * S)).period,
      Real.exp (-2 * (1 - δ) * (CylinderRegion.finite 0 (6 * S)).distance y) ≤ 1 / (1 - δ) := by
  have hα : 0 < 2 * (1 - δ) := by linarith
  let α : ℝ := 2 * (1 - δ)
  have hset : (CylinderRegion.finite 0 (6 * S)).period =
      planeCoordMeasurableEquiv ⁻¹' (Ico 0 1 ×ˢ Icc 0 (6 * S)) := by
    ext y
    simp only [CylinderRegion.period, mem_setOf_eq, mem_preimage, mem_prod, mem_Ico, mem_Icc,
      planeCoordMeasurableEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
    change (0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S) ↔ ((0 ≤ y 0 ∧ y 0 < 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 6 * S))
    tauto
  rw [hset]
  have hpre : ∫ y in planeCoordMeasurableEquiv ⁻¹' (Ico 0 1 ×ˢ Icc 0 (6 * S)),
      Real.exp (-α * min (y 1 - 0) (6 * S - y 1)) =
      ∫ p in Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (6 * S),
        Real.exp (-α * min p.2 (6 * S - p.2)) := by
    rw [← volume_preserving_planeCoordMeasurableEquiv.setIntegral_preimage_emb
      planeCoordMeasurableEquiv.measurableEmbedding]
    refine setIntegral_congr_fun ((measurableSet_Ico.prod measurableSet_Icc).preimage
      planeCoordMeasurableEquiv.measurable) fun y _ => ?_
    simp only [planeCoordMeasurableEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, sub_zero]
    rfl
  have hrew : (∫ y in planeCoordMeasurableEquiv ⁻¹' (Ico 0 1 ×ˢ Icc 0 (6 * S)),
      Real.exp (-2 * (1 - δ) * (CylinderRegion.finite 0 (6 * S)).distance y)) =
      ∫ y in planeCoordMeasurableEquiv ⁻¹' (Ico 0 1 ×ˢ Icc 0 (6 * S)),
        Real.exp (-α * min (y 1 - 0) (6 * S - y 1)) := by
    refine setIntegral_congr_fun ((measurableSet_Ico.prod measurableSet_Icc).preimage
      planeCoordMeasurableEquiv.measurable) fun y _ => ?_
    dsimp only [CylinderRegion.distance, α]
    congr 1; ring
  have hprod_mul : (∫ p : ℝ × ℝ, Real.exp (-α * min p.2 (6 * S - p.2))
      ∂(volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) (6 * S)))) =
      (∫ _ in Ico (0 : ℝ) 1, (1 : ℝ)) *
      (∫ s in Icc (0 : ℝ) (6 * S), Real.exp (-α * min s (6 * S - s))) := by
    simpa only [one_mul] using MeasureTheory.integral_prod_mul
      (μ := volume.restrict (Ico (0 : ℝ) 1)) (ν := volume.restrict (Icc (0 : ℝ) (6 * S)))
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => Real.exp (-α * min s (6 * S - s)))
  rw [hrew, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, hprod_mul]
  simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 6 * S)]
  have hcont : Continuous (fun s : ℝ => Real.exp (-α * min s (6 * S - s))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (3 * S)) (hcont.intervalIntegrable (3 * S) (6 * S))]
  have hleft : (∫ s in (0 : ℝ)..(3 * S), Real.exp (-α * min s (6 * S - s))) =
      ∫ s in (0 : ℝ)..(3 * S), Real.exp (-α * s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs; rw [min_eq_left (by linarith [hs.1, hs.2])]
  have hright : (∫ s in (3 * S)..(6 * S), Real.exp (-α * min s (6 * S - s))) =
      ∫ s in (3 * S)..(6 * S), Real.exp (-α * (6 * S - s)) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs; rw [min_eq_right (by linarith [hs.1, hs.2])]
  have hleft_val : (∫ s in (0 : ℝ)..(3 * S), Real.exp (-α * s)) ≤ 1 / α := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (3 * S),
        HasDerivAt (fun x => -(1 / α) * Real.exp (-α * x)) (Real.exp (-α * s)) s := fun s _ => by
      have hd := ((hasDerivAt_id s).const_mul (-α)).exp.const_mul (-(1 / α))
      convert hd using 1; field_simp [hα.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x => Real.exp (-α * x)).intervalIntegrable _ _)]
    have hexp_pos : 0 ≤ Real.exp (-α * (3 * S)) := (Real.exp_pos _).le
    have hdiv_pos : 0 ≤ 1 / α := by positivity
    simp only [mul_zero, Real.exp_zero, mul_one]
    nlinarith
  have hright_val : (∫ s in (3 * S)..(6 * S), Real.exp (-α * (6 * S - s))) ≤ 1 / α := by
    have hderiv : ∀ s ∈ uIcc (3 * S) (6 * S),
        HasDerivAt (fun x => (1 / α) * Real.exp (-α * (6 * S - x))) (Real.exp (-α * (6 * S - s))) s :=
      fun s _ => by
        have hd := (((hasDerivAt_const s (6 * S)).sub (hasDerivAt_id s)).const_mul (-α)).exp.const_mul (1 / α)
        convert hd using 1; field_simp [hα.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x => Real.exp (-α * (6 * S - x))).intervalIntegrable _ _)]
    have hexp_pos : 0 ≤ Real.exp (-α * (6 * S - 3 * S)) := (Real.exp_pos _).le
    have hdiv_pos : 0 ≤ 1 / α := by positivity
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    nlinarith
  rw [hleft, hright]
  have hsum : 1 / α + 1 / α = 1 / (1 - δ) := by
    dsimp only [α]; field_simp [hα.ne', (show 1 - δ ≠ 0 by linarith)]; ring
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
