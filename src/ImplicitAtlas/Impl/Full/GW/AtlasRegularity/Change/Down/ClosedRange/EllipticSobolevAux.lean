import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticInterior
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
Coordinate identification `planeToProd : PlaneCoord ≃L[ℝ] ℝ × ℝ` and `L^p` convergence helpers
for lifting the interior elliptic estimate from smooth functions to weak `W^{1,p}` functions.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

/-- Continuous linear equivalence between `EL.PlaneCoord` and `ℝ × ℝ`. -/
def planeToProd : PlaneCoord ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toLinearEquiv := LinearEquiv.finTwoArrow ℝ ℝ
      continuous_toFun := (continuous_apply 0).prod_mk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd] }

lemma planeToProd_apply (x : PlaneCoord) : planeToProd x = (x 0, x 1) := rfl

lemma planeToProd_symm_apply (q : ℝ × ℝ) (i : Fin 2) :
    planeToProd.symm q i = ![q.1, q.2] i := rfl

lemma volume_preserving_planeToProd :
    MeasurePreserving planeToProd (volume : Measure PlaneCoord) (volume : Measure (ℝ × ℝ)) := by
  have h1 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

lemma volume_preserving_planeToProd_symm :
    MeasurePreserving planeToProd.symm (volume : Measure (ℝ × ℝ)) (volume : Measure PlaneCoord) := by
  have h1 := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
  have h2 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  exact h1.comp h2

lemma d1R_comp_planeToProd_symm {d : ℕ} {f : PlaneCoord → Fin d → ℝ} (hf : ContDiff ℝ 5 f)
    (x : PlaneCoord) (j : Fin d) :
    d1R (fun q => f (planeToProd.symm q)) (planeToProd x) j =
      fderiv ℝ (fun y => f y j) x (planeDir 0) := by
  let a : ℝ := x 0
  let b : ℝ := x 1
  have hfj : ContDiff ℝ 5 (fun y => f y j) := (contDiff_apply ℝ ℝ j).comp hf
  have hlin : HasDerivAt (fun s : ℝ => planeToProd.symm (s, b)) (planeDir 0) a := by
    have h1 : HasDerivAt (fun s : ℝ => (s, b)) (1, (0 : ℝ)) a :=
      (hasDerivAt_id a).prod (hasDerivAt_const a b)
    have h2 : HasDerivAt (fun s : ℝ => planeToProd.symm (s, b)) (planeToProd.symm (1, 0)) a := by
      simpa [Function.comp_def] using (planeToProd.symm.hasFDerivAt (x := (a, b))).comp_hasDerivAt a h1
    convert h2 using 1
    ext i; fin_cases i <;> simp [planeDir, planeToProd_symm_apply, EuclideanSpace.single_apply]
  have hx : planeToProd.symm (a, b) = x := by
    change planeToProd.symm (planeToProd x) = x; exact planeToProd.symm_apply_apply x
  have hfd : HasFDerivAt (fun y => f y j)
      (fderiv ℝ (fun y => f y j) (planeToProd.symm (a, b))) (planeToProd.symm (a, b)) := by
    rw [hx]; exact (hfj.differentiable (by norm_num) x).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt a hlin
  rw [hx] at hcomp; exact hcomp.deriv

lemma d2R_comp_planeToProd_symm {d : ℕ} {f : PlaneCoord → Fin d → ℝ} (hf : ContDiff ℝ 5 f)
    (x : PlaneCoord) (j : Fin d) :
    d2R (fun q => f (planeToProd.symm q)) (planeToProd x) j =
      fderiv ℝ (fun y => f y j) x (planeDir 1) := by
  let a : ℝ := x 0
  let b : ℝ := x 1
  have hfj : ContDiff ℝ 5 (fun y => f y j) := (contDiff_apply ℝ ℝ j).comp hf
  have hlin : HasDerivAt (fun t : ℝ => planeToProd.symm (a, t)) (planeDir 1) b := by
    have h1 : HasDerivAt (fun t : ℝ => (a, t)) ((0 : ℝ), 1) b :=
      (hasDerivAt_const b a).prod (hasDerivAt_id b)
    have h2 : HasDerivAt (fun t : ℝ => planeToProd.symm (a, t)) (planeToProd.symm (0, 1)) b := by
      simpa [Function.comp_def] using (planeToProd.symm.hasFDerivAt (x := (a, b))).comp_hasDerivAt b h1
    convert h2 using 1
    ext i; fin_cases i <;> simp [planeDir, planeToProd_symm_apply, EuclideanSpace.single_apply]
  have hx : planeToProd.symm (a, b) = x := by
    change planeToProd.symm (planeToProd x) = x; exact planeToProd.symm_apply_apply x
  have hfd : HasFDerivAt (fun y => f y j)
      (fderiv ℝ (fun y => f y j) (planeToProd.symm (a, b))) (planeToProd.symm (a, b)) := by
    rw [hx]; exact (hfj.differentiable (by norm_num) x).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt b hlin
  rw [hx] at hcomp; exact hcomp.deriv

/-- `((eLpNorm g (ofReal p) μ).toReal) ^ p = ∫ x, |g x| ^ p ∂μ` for `Memℒp g (ofReal p) μ`. -/
lemma eLpNorm_toReal_rpow_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp1 : 1 < p) {g : α → ℝ} (hg : Memℒp g (ENNReal.ofReal p) μ) :
    ((eLpNorm g (ENNReal.ofReal p) μ).toReal) ^ p = ∫ x, |g x| ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm hp_ne0 hp_top, htoReal, ENNReal.toReal_rpow,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hnn : ∀ x, ENNReal.ofReal (|g x| ^ p) = (‖g x‖ₑ : ℝ≥0∞) ^ p := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hint : Integrable (fun x => |g x| ^ p) μ := hg.integrable_norm_rpow hp_ne0 hp_top |>.congr
    (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, htoReal])
  rw [lintegral_congr fun x => (hnn x).symm]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg _) _)
    hint.aestronglyMeasurable).symm

/-- Convergence in `L^p(W)` implies convergence of `∫_W |f_ε|^p` to `∫_W |g|^p`. -/
lemma tendsto_setIntegral_rpow_of_tendsto_eLpNorm {p : ℝ} (hp1 : 1 < p)
    {W : Set PlaneCoord} {f : ℝ → PlaneCoord → ℝ} {g : PlaneCoord → ℝ}
    (hg : Memℒp g (ENNReal.ofReal p) (volume.restrict W))
    (hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Memℒp (f ε) (ENNReal.ofReal p) (volume.restrict W))
    (htend : Tendsto (fun ε => eLpNorm (fun x => f ε x - g x) (ENNReal.ofReal p) (volume.restrict W))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => ∫ x in W, |f ε x| ^ p) (𝓝[>] 0) (𝓝 (∫ x in W, |g x| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hnorm_tend : Tendsto (fun ε => (eLpNorm (f ε) (ENNReal.ofReal p) (volume.restrict W)).toReal)
      (𝓝[>] 0) (𝓝 (eLpNorm g (ENNReal.ofReal p) (volume.restrict W)).toReal) := by
    have hdiff0 : Tendsto (fun ε => (eLpNorm (fun x => f ε x - g x) (ENNReal.ofReal p) (volume.restrict W)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞).toReal = 0 := rfl
      rw [← h0]; exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
    rw [Metric.tendsto_nhds] at hdiff0 ⊢
    intro δ hδ
    filter_upwards [hdiff0 δ hδ, hf] with ε hε hfε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hε
    rw [Real.dist_eq]
    have h1 : eLpNorm (f ε) (ENNReal.ofReal p) (volume.restrict W) ≤
        eLpNorm (fun x => f ε x - g x) (ENNReal.ofReal p) (volume.restrict W) +
        eLpNorm g (ENNReal.ofReal p) (volume.restrict W) := by
      have heq : f ε = (fun x => f ε x - g x) + g := by funext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (hfε.1.sub hg.1) hg.1 hp_ge1
    have h2 : eLpNorm g (ENNReal.ofReal p) (volume.restrict W) ≤
        eLpNorm (fun x => f ε x - g x) (ENNReal.ofReal p) (volume.restrict W) +
        eLpNorm (f ε) (ENNReal.ofReal p) (volume.restrict W) := by
      have heq : g = (fun x => -(f ε x - g x)) + f ε := by funext x; simp
      conv_lhs => rw [heq]
      simpa only [eLpNorm_neg] using eLpNorm_add_le (hfε.1.sub hg.1).neg hfε.1 hp_ge1
    have hfd_fin : eLpNorm (fun x => f ε x - g x) (ENNReal.ofReal p) (volume.restrict W) ≠ ∞ :=
      (hfε.sub hg).2.ne
    have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfd_fin, hg.2.ne⟩) h1
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfd_fin, hfε.2.ne⟩) h2
    rw [ENNReal.toReal_add hfd_fin hg.2.ne] at h1r
    rw [ENNReal.toReal_add hfd_fin hfε.2.ne] at h2r
    rw [abs_lt]; constructor <;> linarith
  have hrpow_tend : Tendsto (fun ε => ((eLpNorm (f ε) (ENNReal.ofReal p) (volume.restrict W)).toReal) ^ p)
      (𝓝[>] 0) (𝓝 (((eLpNorm g (ENNReal.ofReal p) (volume.restrict W)).toReal) ^ p)) :=
    (continuous_id.rpow_const (fun _ => Or.inr hp0.le)).continuousAt.tendsto.comp hnorm_tend
  rw [eLpNorm_toReal_rpow_eq_integral hp1 hg] at hrpow_tend
  refine hrpow_tend.congr' ?_
  filter_upwards [hf] with ε hfε
  exact eLpNorm_toReal_rpow_eq_integral hp1 hfε

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
