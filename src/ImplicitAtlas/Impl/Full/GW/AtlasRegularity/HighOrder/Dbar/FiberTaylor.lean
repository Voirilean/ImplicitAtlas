import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem.Basic

noncomputable section

open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

/-! ### Restriction helpers and finite-regularity fiberwise Taylor expansion -/

section FiberTaylor

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem (sum_single)

theorem exists_intermediate_relCompact {U V : Set PlaneCoord} (hU : IsOpen U)
    (hVU : IsChartRelCompact V U) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ IsChartRelCompact V W ∧ IsChartRelCompact W U := by
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  refine ⟨thickening (δ / 2) (closure V), isOpen_thickening,
    ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩, ?_⟩
  have hWcl : closure (thickening (δ / 2) (closure V)) ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  exact ⟨(hVU.1.cthickening).of_isClosed_subset isClosed_closure hWcl,
    hWcl.trans ((cthickening_mono (half_le_self hδ.le) _).trans hsub)⟩

theorem isChartSobolev_restrict {U W : Set PlaneCoord} (hU : IsOpen U) (hWU : W ⊆ U)
    {j : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U j p f) :
    IsChartSobolev W j p f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, jet_restrict hU hWU hG⟩

theorem chartSobolevNorm_restrict_le {U W : Set PlaneCoord} (hU : IsOpen U) (hWU : W ⊆ U)
    {j : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U j p f) :
    chartSobolevNorm W j p f ≤ chartSobolevNorm U j p f := by
  have hpow : chartSobolevNormPow W j p f ≤ chartSobolevNormPow U j p f := by
    refine le_iInf₂ fun G hG => (iInf₂_le G (jet_restrict hU hWU hG)).trans ?_
    refine Finset.sum_le_sum fun ab _ => ?_
    exact lintegral_mono' (Measure.restrict_mono hWU le_rfl) le_rfl
  have hne : chartSobolevNormPow U j p f ≠ ⊤ := by
    obtain ⟨G, hG⟩ := hf
    refine ne_top_of_le_ne_top ?_ (iInf₂_le G hG)
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    exact (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top
      (zero_lt_one.trans hp.1).ne' hp.2.ne).1 (hG ab hab).2.2
  unfold chartSobolevNorm chartSobolevENorm
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hne)
    (ENNReal.rpow_le_rpow hpow (by positivity))

set_option synthInstance.maxHeartbeats 400000 in
theorem contDiff_weighted_finite (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : E → F), ContDiff ℝ n G → HasCompactSupport G →
      ∀ w : ℝ → ℝ, Continuous w →
      ContDiff ℝ n (fun z : E × E => ∫ t in (0 : ℝ)..1, w t • G (z.1 + t • z.2)) := by
  have hcont : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : E → F), Continuous G → ∀ w : ℝ → ℝ, Continuous w →
      Continuous (fun z : E × E => ∫ t in (0 : ℝ)..1, w t • G (z.1 + t • z.2)) := by
    intro E _ _ F _ _ _ G hG w hw
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 : Continuous (fun q : (E × E) × ℝ => q.1.1 + q.2 • q.1.2) :=
      (continuous_fst.comp continuous_fst).add
        (continuous_snd.smul (continuous_snd.comp continuous_fst))
    exact (hw.comp continuous_snd).smul (hG.comp h1)
  induction n with
  | zero =>
    intro E _ _ _ F _ _ _ G hG _ w hw
    rw [Nat.cast_zero, contDiff_zero]
    exact hcont F G hG.continuous w hw
  | succ n ih =>
    intro E _ _ _ F _ _ _ G hG hGc w hw
    have hD : ContDiff ℝ n (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast le_rfl)
    have hDc : HasCompactSupport (fderiv ℝ G) := hGc.fderiv ℝ
    obtain ⟨M, hM⟩ := hDc.exists_bound_of_continuous hD.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set L : ℝ → (E × E) →L[ℝ] E := fun t =>
      ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E with hLdef
    have hLcont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hLnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖L t‖ ≤ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at ht
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖t • ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_smul_le t _).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_one₀ ht.2 (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
      have h1 := ContinuousLinearMap.norm_fst_le ℝ E E
      linarith
    have hint : ∀ z : E × E, Continuous (fun t : ℝ => z.1 + t • z.2) := fun z =>
      continuous_const.add (continuous_id.smul continuous_const)
    have hF' : ∀ z : E × E, Continuous
        (fun t : ℝ => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t)) := fun z =>
      hw.smul ((hD.continuous.comp (hint z)).clm_comp hLcont)
    have hfd : ∀ z₀ : E × E, HasFDerivAt
        (fun z : E × E => ∫ t in (0 : ℝ)..1, w t • G (z.1 + t • z.2))
        (∫ t in (0 : ℝ)..1, w t • (fderiv ℝ G (z₀.1 + t • z₀.2)).comp (L t)) z₀ := by
      intro z₀
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun (z : E × E) (t : ℝ) => w t • G (z.1 + t • z.2))
        (F' := fun (z : E × E) (t : ℝ) => w t • (fderiv ℝ G (z.1 + t • z.2)).comp (L t))
        (bound := fun t => |w t| * (M * 2)) (ε := 1) one_pos
      · exact Eventually.of_forall fun z =>
          (hw.smul (hG.continuous.comp (hint z))).aestronglyMeasurable
      · exact (hw.smul (hG.continuous.comp (hint z₀))).intervalIntegrable _ _
      · exact (hF' z₀).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht z _ => ?_
        refine (ContinuousLinearMap.opNorm_smul_le (w t) _).trans ?_
        rw [Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _) (hLnorm t ht) (norm_nonneg _) hM0)
      · exact (hw.abs.mul continuous_const).intervalIntegrable _ _
      · refine Eventually.of_forall fun t _ z _ => ?_
        have hA : HasFDerivAt (fun z : E × E => z.1 + t • z.2) (L t) z :=
          (hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul t)
        have hGdiff : Differentiable ℝ G := hG.differentiable (by simp)
        exact ((hGdiff _).hasFDerivAt.comp z hA).const_smul (w t)
    have hfderiv : fderiv ℝ (fun z : E × E => ∫ t in (0 : ℝ)..1, w t • G (z.1 + t • z.2)) =
        fun z =>
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.fst ℝ E E)
              (∫ t in (0 : ℝ)..1, w t • fderiv ℝ G (z.1 + t • z.2)) +
          (ContinuousLinearMap.compL ℝ (E × E) E F).flip (ContinuousLinearMap.snd ℝ E E)
              (∫ t in (0 : ℝ)..1, (t * w t) • fderiv ℝ G (z.1 + t • z.2)) := by
      funext z
      rw [(hfd z).fderiv]
      have i1 : IntervalIntegrable (fun t => w t • fderiv ℝ G (z.1 + t • z.2)) volume 0 1 :=
        (hw.smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => (t * w t) • fderiv ℝ G (z.1 + t • z.2))
          volume 0 1 :=
        ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))).intervalIntegrable _ _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ i1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ i2,
        ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_apply, hLdef, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', map_add]
        rw [smul_add, ContinuousLinearMap.map_smul, smul_smul, mul_comm (w t) t]
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).continuous.comp
          (hw.smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
      · exact ((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).continuous.comp
          ((continuous_id.mul hw).smul (hD.continuous.comp (hint z))) |>.intervalIntegrable _ _
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hfd z).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    rw [hfderiv]
    exact ((((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.fst ℝ E E)).contDiff.of_le (mod_cast le_top)).comp
          (ih (E →L[ℝ] F) _ hD hDc w hw)).add
      ((((ContinuousLinearMap.compL ℝ (E × E) E F).flip
          (ContinuousLinearMap.snd ℝ E E)).contDiff.of_le (mod_cast le_top)).comp
        (ih (E →L[ℝ] F) _ hD hDc (fun t => t * w t) (continuous_id.mul hw)))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def D1Fiber (Φ : PlaneCoord × (κ → ℝ) → ℝ) (c : κ) (q : PlaneCoord × (κ → ℝ)) : ℝ :=
  fderiv ℝ Φ q (0, Pi.single c 1)

def D2Fiber (Φ : PlaneCoord × (κ → ℝ) → ℝ) (c₁ c₂ : κ) (q : PlaneCoord × (κ → ℝ)) : ℝ :=
  fderiv ℝ (fderiv ℝ Φ) q (0, Pi.single c₁ 1) (0, Pi.single c₂ 1)

def remFiber (Φ : PlaneCoord × (κ → ℝ) → ℝ) (c₁ c₂ : κ)
    (q : PlaneCoord × ((κ ⊕ κ) → ℝ)) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) • D2Fiber Φ c₁ c₂ (q.1, (q.2 ∘ Sum.inl) + s • (q.2 ∘ Sum.inr))

theorem contDiffOn_D1Fiber_finite {Ω : Set (PlaneCoord × (κ → ℝ))} (hΩ : IsOpen Ω)
    {N : ℕ} {Φ : PlaneCoord × (κ → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ((N + 1 : ℕ) : ℕ∞) Φ Ω) (c : κ) :
    ContDiffOn ℝ N (D1Fiber Φ c) Ω := by
  have h1 : ContDiffOn ℝ N (fderivWithin ℝ Φ Ω) Ω :=
    hΦ.fderivWithin hΩ.uniqueDiffOn (by exact_mod_cast le_rfl)
  have h2 : ContDiffOn ℝ N (fun q => fderivWithin ℝ Φ Ω q (0, Pi.single c 1)) Ω :=
    h1.clm_apply contDiffOn_const
  refine h2.congr fun q hq => ?_
  simp only [D1Fiber, fderivWithin_of_isOpen hΩ hq]

theorem contDiff_remFiber_finite {N : ℕ} {Φ : PlaneCoord × (κ → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) Φ) (hc : HasCompactSupport Φ) (c₁ c₂ : κ) :
    ContDiff ℝ N (remFiber Φ c₁ c₂) := by
  have h1 : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) (fderiv ℝ Φ) :=
    hΦ.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ContDiff ℝ N (fderiv ℝ (fderiv ℝ Φ)) :=
    h1.fderiv_right (by exact_mod_cast le_rfl)
  have hD : ContDiff ℝ N (D2Fiber Φ c₁ c₂) :=
    (h2.clm_apply contDiff_const).clm_apply contDiff_const
  have hDc : HasCompactSupport (D2Fiber Φ c₁ c₂) :=
    ((hc.fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : (PlaneCoord × (κ → ℝ)) →L[ℝ] (PlaneCoord × (κ → ℝ)) →L[ℝ] ℝ =>
        L (0, Pi.single c₁ 1) (0, Pi.single c₂ 1))
      (by simp)
  have hW : ContDiff ℝ N (fun q : (PlaneCoord × (κ → ℝ)) × (PlaneCoord × (κ → ℝ)) =>
      ∫ s in (0 : ℝ)..1, (1 - s) • D2Fiber Φ c₁ c₂ (q.1 + s • q.2)) :=
    contDiff_weighted_finite N ℝ (D2Fiber Φ c₁ c₂) hD hDc (fun s => 1 - s)
      (continuous_const.sub continuous_id)
  let emb : (PlaneCoord × ((κ ⊕ κ) → ℝ)) →L[ℝ]
      (PlaneCoord × (κ → ℝ)) × (PlaneCoord × (κ → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => ((q.1, q.2 ∘ Sum.inl), (0, q.2 ∘ Sum.inr))
        map_add' := fun _ _ => by ext <;> simp [Function.comp_def]
        map_smul' := fun c q => by ext <;> simp [Function.comp_def] }
  have heq : remFiber Φ c₁ c₂ = (fun q : (PlaneCoord × (κ → ℝ)) × (PlaneCoord × (κ → ℝ)) =>
      ∫ s in (0 : ℝ)..1, (1 - s) • D2Fiber Φ c₁ c₂ (q.1 + s • q.2)) ∘ emb := by
    funext q
    simp only [remFiber, Function.comp_apply, emb, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  rw [heq]
  exact hW.comp (emb.contDiff.of_le (mod_cast le_top))

theorem taylor_fiber_finite {Φ : PlaneCoord × (κ → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (y : PlaneCoord) (z v : κ → ℝ) :
    Φ (y, z + v) - Φ (y, z) - ∑ c, D1Fiber Φ c (y, z) * v c =
      ∑ c₁, ∑ c₂, v c₁ * v c₂ * remFiber Φ c₁ c₂ (y, Sum.elim z v) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ Φ)) := h1.fderiv_right (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((y, z + s • v) : PlaneCoord × (κ → ℝ)))
      ((0 : PlaneCoord), v) s := fun s => by
    have h := (hasDerivAt_const s y).prod (((hasDerivAt_id s).smul_const v).const_add z)
    rwa [one_smul] at h
  have hg : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Φ (y, z + s • v) + (1 - s) * fderiv ℝ Φ (y, z + s • v) (0, v))
      ((1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v)) s := by
    intro s
    have ha : HasDerivAt (fun s : ℝ => Φ (y, z + s • v))
        (fderiv ℝ Φ (y, z + s • v) (0, v)) s :=
      (hΦ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hb : HasDerivAt (fun s : ℝ => fderiv ℝ Φ (y, z + s • v))
        (fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v)) s :=
      (h1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hc : HasDerivAt (fun s : ℝ => fderiv ℝ Φ (y, z + s • v) (0, v))
        (fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v)) s := by
      simpa using hb.clm_apply (hasDerivAt_const s ((0 : PlaneCoord), v))
    have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := (hasDerivAt_id s).const_sub 1
    have he := ha.add (hd.mul hc)
    have key : fderiv ℝ Φ (y, z + s • v) (0, v) +
        ((-1 : ℝ) * fderiv ℝ Φ (y, z + s • v) (0, v) +
          (1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v)) =
        (1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v) := by ring
    rwa [key] at he
  have hcont : Continuous (fun s : ℝ => ((y, z + s • v) : PlaneCoord × (κ → ℝ))) :=
    continuous_const.prod_mk (continuous_const.add (continuous_id.smul continuous_const))
  have hint : IntervalIntegrable
      (fun s : ℝ => (1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) hint
  have hlin : fderiv ℝ Φ (y, z) (0, v) = ∑ c, D1Fiber Φ c (y, z) * v c := by
    have hv : ((0, v) : PlaneCoord × (κ → ℝ)) =
        ∑ c : κ, v c • ((0, Pi.single c 1) : PlaneCoord × (κ → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simp only [Prod.snd_sum, Prod.smul_snd]
      exact (sum_single v).symm
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_comm]; rfl
  have hlhs : Φ (y, z + v) - Φ (y, z) - ∑ c, D1Fiber Φ c (y, z) * v c =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v) := by
    rw [← hlin, hftc]
    simp only [one_smul, sub_self, zero_mul, add_zero, zero_smul, sub_zero, one_mul]
    ring
  have hv_dec : ((0, v) : PlaneCoord × (κ → ℝ)) =
      ∑ c : κ, v c • ((0, Pi.single c 1) : PlaneCoord × (κ → ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_sum, Prod.smul_snd]
    exact (sum_single v).symm
  have hexp : ∀ w : κ → ℝ, fderiv ℝ (fderiv ℝ Φ) (y, w) (0, v) (0, v) =
      ∑ c₁, ∑ c₂, (v c₁ * v c₂) * D2Fiber Φ c₁ c₂ (y, w) := fun w => by
    calc fderiv ℝ (fderiv ℝ Φ) (y, w) (0, v) (0, v)
        = fderiv ℝ (fderiv ℝ Φ) (y, w)
            (∑ c : κ, v c • ((0, Pi.single c 1) : PlaneCoord × (κ → ℝ)))
            (∑ c : κ, v c • ((0, Pi.single c 1) : PlaneCoord × (κ → ℝ))) := by rw [hv_dec]
      _ = _ := by
        rw [map_sum (fderiv ℝ (fderiv ℝ Φ) (y, w)), ContinuousLinearMap.sum_apply]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [ContinuousLinearMap.map_smul (fderiv ℝ (fderiv ℝ Φ) (y, w)),
          ContinuousLinearMap.smul_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]; rfl
  have hterm : ∀ c₁ c₂ : κ, IntervalIntegrable
      (fun s : ℝ => (v c₁ * v c₂) * ((1 - s) * D2Fiber Φ c₁ c₂ (y, z + s • v))) volume 0 1 :=
    fun c₁ c₂ =>
      (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (((h2.continuous.comp hcont).clm_apply continuous_const).clm_apply
          continuous_const))).intervalIntegrable _ _
  rw [hlhs]
  have hcongr : (∫ s in (0 : ℝ)..1,
        (1 - s) * fderiv ℝ (fderiv ℝ Φ) (y, z + s • v) (0, v) (0, v)) =
      ∫ s in (0 : ℝ)..1, ∑ c₁, ∑ c₂,
        (v c₁ * v c₂) * ((1 - s) * D2Fiber Φ c₁ c₂ (y, z + s • v)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by ring
  rw [hcongr, intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [intervalIntegral.integral_const_mul]
      simp only [remFiber, smul_eq_mul, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    · exact fun c₂ _ => hterm c₁ c₂
  · intro c₁ _
    have h := IntervalIntegrable.sum (μ := volume) (a := (0 : ℝ)) (b := 1) Finset.univ
      (f := fun c₂ => fun s : ℝ =>
        (v c₁ * v c₂) * ((1 - s) * D2Fiber Φ c₁ c₂ (y, z + s • v)))
      (fun c₂ _ => hterm c₁ c₂)
    have hfun : (∑ c₂ : κ, fun s : ℝ =>
          (v c₁ * v c₂) * ((1 - s) * D2Fiber Φ c₁ c₂ (y, z + s • v))) =
        fun s : ℝ => ∑ c₂, (v c₁ * v c₂) * ((1 - s) * D2Fiber Φ c₁ c₂ (y, z + s • v)) := by
      funext s; simp only [Finset.sum_apply]
    rwa [hfun] at h

end FiberTaylor

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

end
