import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.ChartSpace
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem

/-!
# Holomorphic jet bootstrap into `ChartW` via Cauchy's integral formula

If `f : ℂ × E → ℂ` is `C^r` on `ball w₀ (2 * ρ) ×ˢ R` and holomorphic in `w ∈ ball w₀ (2 * ρ)`
for each `t ∈ R`, then for any open `V ⊂⊂ planeOfComplex '' ball w₀ ρ` and any Sobolev order
`(k₀, p)` with `k₀ * p > 2`, both `t ↦ f(·, t)` and `t ↦ ∂_w f(·, t)` (real and imaginary parts)
define `C^r` maps from `R` into `ChartW V hV k₀ p hp`.

The proof separates the `(w, θ)` Cauchy kernel from `f(circleMap w₀ R₁ θ, t)` inside the Bochner
integral in the Banach space `ChartW V hV k₀ p hp`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem

set_option maxHeartbeats 1000000

/-! ### Identification between `PlaneCoord` and `ℂ` -/

/-- The canonical ℝ-linear map `PlaneCoord →L[ℝ] ℂ`, `y ↦ ⟨y 0, y 1⟩`. -/
def complexOfPlaneCLM : PlaneCoord →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨y 0, y 1⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c y => by apply Complex.ext <;> simp }

/-- `y ↦ ⟨y 0, y 1⟩` as a function `PlaneCoord → ℂ`. -/
abbrev complexOfPlane (y : PlaneCoord) : ℂ := complexOfPlaneCLM y

@[simp] theorem complexOfPlane_re (y : PlaneCoord) : (complexOfPlane y).re = y 0 := rfl
@[simp] theorem complexOfPlane_im (y : PlaneCoord) : (complexOfPlane y).im = y 1 := rfl

/-! ### General Banach-space parametric integral smoothness -/

section ParametricIntegral

private theorem exists_ball_bound_on_Icc {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    {R : Set E} (hR : IsOpen R) {a b : ℝ} {φ : ℝ × E → G}
    (hφ : ContinuousOn φ (Set.univ ×ˢ R)) {t₀ : E} (ht₀ : t₀ ∈ R) :
    ∃ δ > 0, ∃ M ≥ 0, Metric.ball t₀ δ ⊆ R ∧
      ∀ θ ∈ Set.Icc a b, ∀ t ∈ Metric.ball t₀ δ, ‖φ (θ, t)‖ ≤ M := by
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hR t₀ ht₀
  have hloc : ∀ θ ∈ Set.Icc a b, ∃ r > 0, ∀ q ∈ Metric.ball (θ, t₀) r, ‖φ q‖ ≤ ‖φ (θ, t₀)‖ + 1 := by
    intro θ _
    have hcont : ContinuousAt φ (θ, t₀) :=
      (hφ.continuousWithinAt ⟨mem_univ _, ht₀⟩).continuousAt
        ((isOpen_univ.prod hR).mem_nhds ⟨mem_univ _, ht₀⟩)
    have hev : ∀ᶠ q in 𝓝 (θ, t₀), ‖φ q‖ ≤ ‖φ (θ, t₀)‖ + 1 := by
      filter_upwards [hcont.norm.eventually (ge_mem_nhds (lt_add_one ‖φ (θ, t₀)‖))] with q hq
      exact hq
    exact Metric.eventually_nhds_iff_ball.mp hev
  choose r hr_pos hr_bdd using hloc
  let Ucov : ℝ → Set ℝ := fun θ => if h : θ ∈ Set.Icc a b then Metric.ball θ (r θ h) else ∅
  have hUcov_open : ∀ θ ∈ Set.Icc a b, IsOpen (Ucov θ) := fun θ hθ => by
    simp only [Ucov, dif_pos hθ]; exact isOpen_ball
  have hcov : Set.Icc a b ⊆ ⋃ θ ∈ Set.Icc a b, Ucov θ := fun θ hθ =>
    mem_biUnion hθ (by simp only [Ucov, dif_pos hθ]; exact mem_ball_self (hr_pos θ hθ))
  obtain ⟨s₀, hs₀_sub, hs₀_fin, hs₀_cov⟩ := isCompact_Icc.elim_finite_subcover_image hUcov_open hcov
  let s : Finset ℝ := hs₀_fin.toFinset
  have hs_sub : ∀ θ ∈ s, θ ∈ Set.Icc a b := fun θ hθ => hs₀_sub (hs₀_fin.mem_toFinset.mp hθ)
  have hδ_ex : ∃ δ > 0, δ ≤ δ₀ ∧ ∀ θ ∈ s, ∀ hθ : θ ∈ Set.Icc a b, δ ≤ r θ hθ := by
    have : ∀ (t : Finset ℝ), (∀ θ ∈ t, θ ∈ Set.Icc a b) →
        ∃ δ > 0, δ ≤ δ₀ ∧ ∀ θ ∈ t, ∀ hθ : θ ∈ Set.Icc a b, δ ≤ r θ hθ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨δ₀, hδ₀, le_rfl, fun _ h => absurd h (Finset.not_mem_empty _)⟩
      | @insert c t hc ih =>
        intro ht_sub
        obtain ⟨δ₁, hδ₁, hδ₁₀, hδ₁t⟩ := ih (fun x hx => ht_sub x (Finset.mem_insert_of_mem hx))
        have hcI : c ∈ Set.Icc a b := ht_sub c (Finset.mem_insert_self c t)
        refine ⟨min δ₁ (r c hcI), lt_min hδ₁ (hr_pos c hcI), (min_le_left _ _).trans hδ₁₀, ?_⟩
        intro θ hθ hθI
        rcases Finset.mem_insert.mp hθ with rfl | hθt
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδ₁t θ hθt hθI)
    exact this s hs_sub
  obtain ⟨δ, hδ, hδ_le, hδ_r⟩ := hδ_ex
  set M : ℝ := ∑ θ ∈ s, (‖φ (θ, t₀)‖ + 1)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun θ _ => by positivity
  refine ⟨δ, hδ, M, hM0, (Metric.ball_subset_ball hδ_le).trans hball₀, fun θ hθ t ht => ?_⟩
  obtain ⟨θ₀, hθ₀s₀, hθ_in⟩ := mem_iUnion₂.mp (hs₀_cov hθ)
  have hθ₀s : θ₀ ∈ s := hs₀_fin.mem_toFinset.mpr hθ₀s₀
  have hθ₀I : θ₀ ∈ Set.Icc a b := hs₀_sub hθ₀s₀
  simp only [Ucov, dif_pos hθ₀I] at hθ_in
  have hq : (θ, t) ∈ Metric.ball (θ₀, t₀) (r θ₀ hθ₀I) := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hθ_in, lt_of_lt_of_le ht (hδ_r θ₀ hθ₀s hθ₀I)⟩
  calc ‖φ (θ, t)‖ ≤ ‖φ (θ₀, t₀)‖ + 1 := hr_bdd θ₀ hθ₀I (θ, t) hq
    _ ≤ M := Finset.single_le_sum (f := fun x => ‖φ (x, t₀)‖ + 1) (fun x _ => by positivity) hθ₀s

theorem contDiffOn_integral_bil {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Set E} (hR : IsOpen R) {a b : ℝ} (hab : a ≤ b) (r : ℕ) :
    ∀ (G B₁ B₂ : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
      [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [CompleteSpace B₂]
      (bil : G →L[ℝ] B₁ →L[ℝ] B₂) (K : ℝ → B₁) (_hK : ContinuousOn K (Set.Icc a b))
      (φ : ℝ × E → G) (_hφ : ContDiffOn ℝ r φ (Set.univ ×ˢ R)),
      ContDiffOn ℝ r (fun t => ∫ θ in a..b, bil (φ (θ, t)) (K θ)) R := by
  induction r with
  | zero =>
    intro G B₁ B₂ _ _ _ _ _ _ _ bil K hK φ hφ
    rw [Nat.cast_zero, contDiffOn_zero] at hφ ⊢
    obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
    have hMK0 : 0 ≤ max MK 0 := le_max_right _ _
    intro t₀ ht₀
    obtain ⟨δ, hδ, M, hM0, hball, hφbdd⟩ := exists_ball_bound_on_Icc hR hφ ht₀
    have hcont : ContinuousAt (fun t => ∫ θ in a..b, bil (φ (θ, t)) (K θ)) t₀ := by
      have heq : (fun t => ∫ θ in a..b, bil (φ (θ, t)) (K θ)) =
          (fun t => ∫ θ in Set.Ioc a b, bil (φ (θ, t)) (K θ)) := by
        funext t; exact intervalIntegral.integral_of_le hab
      rw [heq]
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ => ‖bil‖ * M * max MK 0) ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        have hct : ContinuousOn (fun θ => bil (φ (θ, t)) (K θ)) (Set.Icc a b) :=
          (bil.continuous.comp_continuousOn
            (hφ.comp (continuousOn_id.prod continuousOn_const) fun θ _ => ⟨mem_univ _, hball ht⟩)).clm_apply hK
        exact (hct.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hθI : θ ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hθ
        exact (bil.le_opNorm₂ (φ (θ, t)) (K θ)).trans
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (hφbdd θ hθI t ht) (ContinuousLinearMap.opNorm_nonneg _))
            ((hMK θ hθI).trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM0))
      · exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        have hφ_at : ContinuousAt (fun t => φ (θ, t)) t₀ :=
          ((hφ.continuousWithinAt ⟨mem_univ _, ht₀⟩).continuousAt
            ((isOpen_univ.prod hR).mem_nhds ⟨mem_univ _, ht₀⟩)).comp
            (continuousAt_const.prod continuousAt_id)
        exact ((bil.flip (K θ)).continuous.continuousAt).comp hφ_at
    exact hcont.continuousWithinAt
  | succ n ih =>
    intro G B₁ B₂ _ _ _ _ _ _ _ bil K hK φ hφ
    obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
    have hMK0 : 0 ≤ max MK 0 := le_max_right _ _
    let bil' : (E →L[ℝ] G) →L[ℝ] B₁ →L[ℝ] (E →L[ℝ] B₂) :=
      ((ContinuousLinearMap.compL ℝ E G B₂).comp bil.flip).flip
    let φ' : ℝ × E → (E →L[ℝ] G) :=
      fun q => (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hφ'_cd : ContDiffOn ℝ n φ' (Set.univ ×ˢ R) := by
      have hfd : ContDiffOn ℝ n (fderiv ℝ φ) (Set.univ ×ˢ R) :=
        hφ.fderiv_of_isOpen (isOpen_univ.prod hR) (by exact_mod_cast le_rfl)
      exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) G).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn hfd
    have hfd_at : ∀ t₀ ∈ R, HasFDerivAt
        (fun t => ∫ θ in a..b, bil (φ (θ, t)) (K θ))
        (∫ θ in a..b, bil' (φ' (θ, t₀)) (K θ)) t₀ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, M, hM0, hball, hφ'bdd⟩ :=
        exists_ball_bound_on_Icc hR (contDiffOn_zero.mp (hφ'_cd.of_le (by exact_mod_cast Nat.zero_le n))) ht₀
      have hcont_F : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (fun θ => bil (φ (θ, t)) (K θ)) (Set.Icc a b) := by
        intro t ht
        exact (bil.continuous.comp_continuousOn
          ((contDiffOn_zero.mp (hφ.of_le (by exact_mod_cast Nat.zero_le (n + 1)))).comp
            (continuousOn_id.prod continuousOn_const) fun θ _ => ⟨mem_univ _, hball ht⟩)).clm_apply hK
      have hcont_F' : ContinuousOn (fun θ => bil' (φ' (θ, t₀)) (K θ)) (Set.Icc a b) :=
        (bil'.continuous.comp_continuousOn
          ((contDiffOn_zero.mp (hφ'_cd.of_le (by exact_mod_cast Nat.zero_le n))).comp
            (continuousOn_id.prod continuousOn_const) fun θ _ => ⟨mem_univ _, ht₀⟩)).clm_apply hK
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun t θ => bil (φ (θ, t)) (K θ))
        (F' := fun t θ => bil' (φ' (θ, t)) (K θ))
        (bound := fun _ => ‖bil‖ * max MK 0 * M) hδ ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        rw [Set.uIoc_of_le hab]
        exact ((hcont_F t ht).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · exact (hcont_F t₀ (mem_ball_self hδ)).intervalIntegrable_of_Icc hab
      · rw [Set.uIoc_of_le hab]
        exact (hcont_F'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun θ hθ t ht => ?_
        rw [Set.uIoc_of_le hab] at hθ
        have hθI : θ ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hθ
        change ‖(bil.flip (K θ)).comp (φ' (θ, t))‖ ≤ ‖bil‖ * max MK 0 * M
        have hflip : ‖bil.flip (K θ)‖ ≤ ‖bil‖ * max MK 0 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hMK0) fun g => ?_
          calc ‖bil g (K θ)‖ ≤ ‖bil‖ * ‖g‖ * ‖K θ‖ := bil.le_opNorm₂ g (K θ)
            _ ≤ ‖bil‖ * ‖g‖ * max MK 0 :=
                mul_le_mul_of_nonneg_left ((hMK θ hθI).trans (le_max_left _ _))
                  (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))
            _ = ‖bil‖ * max MK 0 * ‖g‖ := by ring
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hflip (hφ'bdd θ hθI t ht) (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hMK0))
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun θ _ t ht => ?_
        have hdiff_φ : DifferentiableAt ℝ φ (θ, t) :=
          (hφ.differentiableOn (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))).differentiableAt
            ((isOpen_univ.prod hR).mem_nhds ⟨mem_univ _, hball ht⟩)
        have hinr : HasFDerivAt (fun t' : E => (θ, t')) (ContinuousLinearMap.inr ℝ ℝ E) t :=
          (hasFDerivAt_const θ t).prod (hasFDerivAt_id t)
        have hcomp : HasFDerivAt (fun t' : E => φ (θ, t')) (φ' (θ, t)) t :=
          hdiff_φ.hasFDerivAt.comp t hinr
        exact ((bil.flip (K θ)).hasFDerivAt.comp t hcomp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hR]
    refine ⟨fun t ht => (hfd_at t ht).differentiableAt.differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    exact (ih (E →L[ℝ] G) B₁ (E →L[ℝ] B₂) bil' K hK φ' hφ'_cd).congr fun t ht =>
      (hfd_at t ht).fderiv

end ParametricIntegral

/-! ### Continuous curves of smooth kernels into `ChartW` -/

section SmoothKernel

private theorem chartWordDeriv_param_contDiffOn {U_ker : Set PlaneCoord} (hU_ker : IsOpen U_ker)
    {K : ℝ × PlaneCoord → ℝ} (hK : ContDiffOn ℝ ∞ K (Set.univ ×ˢ U_ker)) :
    ∀ w : List PlaneCoord,
      ContDiffOn ℝ ∞
        (fun q : ℝ × PlaneCoord =>
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
            (fun y => K (q.1, y)) q.2)
        (Set.univ ×ˢ U_ker)
  | [] => by simpa [ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv] using hK
  | v :: w => by
    have ih := chartWordDeriv_param_contDiffOn hU_ker hK w
    have hfd : ContDiffOn ℝ ∞
        (fderiv ℝ (fun q : ℝ × PlaneCoord =>
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
            (fun y => K (q.1, y)) q.2))
        (Set.univ ×ˢ U_ker) :=
      ih.fderiv_of_isOpen (isOpen_univ.prod hU_ker) (by simp)
    have hclm : ContDiffOn ℝ ∞
        (fun q : ℝ × PlaneCoord =>
          fderiv ℝ (fun q' : ℝ × PlaneCoord =>
            ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
              (fun y => K (q'.1, y)) q'.2) q ((0 : ℝ), v))
        (Set.univ ×ˢ U_ker) :=
      hfd.clm_apply contDiffOn_const
    refine hclm.congr fun q hq => ?_
    change ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv (v :: w)
        (fun y => K (q.1, y)) q.2 = _
    simp only [ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv]
    have hdiff : DifferentiableAt ℝ
        (fun q' : ℝ × PlaneCoord =>
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
            (fun y => K (q'.1, y)) q'.2) q :=
      (ih.differentiableOn (by simp)).differentiableAt ((isOpen_univ.prod hU_ker).mem_nhds hq)
    have hinr : HasFDerivAt (fun y : PlaneCoord => (q.1, y))
        (ContinuousLinearMap.inr ℝ ℝ PlaneCoord) q.2 :=
      (hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2)
    have hcomp := hdiff.hasFDerivAt.comp q.2 hinr
    change (fderiv ℝ ((fun q' : ℝ × PlaneCoord =>
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
        (fun y => K (q'.1, y)) q'.2) ∘ fun y : PlaneCoord => (q.1, y)) q.2) v = _
    rw [hcomp.fderiv]
    rfl

private theorem chartWordDeriv_sub {U_ker : Set PlaneCoord} (hU_ker : IsOpen U_ker)
    {f g : PlaneCoord → ℝ} (hf : ContDiffOn ℝ ∞ f U_ker) (hg : ContDiffOn ℝ ∞ g U_ker) :
    ∀ w : List PlaneCoord, ∀ y ∈ U_ker,
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
        (fun x => f x - g x) y =
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f y -
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w g y
  | [], y, _ => rfl
  | v :: w, y, hy => by
    simp only [ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv]
    have ih : EqOn
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w (fun x => f x - g x))
        (fun x =>
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f x -
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w g x) U_ker :=
      fun x hx => chartWordDeriv_sub hU_ker hf hg w x hx
    have hfeq : fderiv ℝ (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w
        (fun x => f x - g x)) y =
        fderiv ℝ (fun x =>
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f x -
          ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w g x) y :=
      Filter.EventuallyEq.fderiv_eq (ih.eventuallyEq_of_mem (hU_ker.mem_nhds hy))
    rw [hfeq]
    have hfw : ContDiffOn ℝ (1 : ℕ)
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f) U_ker := by
      have h1 := ChartW.chartWordDeriv_contDiffOn hU_ker (m := w.length + 1)
        (hf.of_le (by exact_mod_cast (le_top : ((w.length + 1 : ℕ) : ℕ∞) ≤ ⊤))) w (Nat.le_succ _)
      simpa [Nat.add_sub_cancel_left] using h1
    have hgw : ContDiffOn ℝ (1 : ℕ)
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w g) U_ker := by
      have h1 := ChartW.chartWordDeriv_contDiffOn hU_ker (m := w.length + 1)
        (hg.of_le (by exact_mod_cast (le_top : ((w.length + 1 : ℕ) : ℕ∞) ≤ ⊤))) w (Nat.le_succ _)
      simpa [Nat.add_sub_cancel_left] using h1
    have hdf : DifferentiableAt ℝ
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f) y :=
      (hfw.differentiableOn le_rfl).differentiableAt (hU_ker.mem_nhds hy)
    have hdg : DifferentiableAt ℝ
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w g) y :=
      (hgw.differentiableOn le_rfl).differentiableAt (hU_ker.mem_nhds hy)
    rw [fderiv_sub hdf hdg, ContinuousLinearMap.sub_apply]

/-- A smooth kernel `K : ℝ × PlaneCoord → ℝ` on `Set.univ ×ˢ U_ker` defines a continuous curve
`ℝ → ChartW V hV k₀ p hp` whenever `V ⊂⊂ U_ker`. -/
theorem continuous_chartW_of_smoothKernel {V U_ker : Set PlaneCoord} (hV : IsOpen V)
    (hU_ker : IsOpen U_ker) (hVU : IsChartRelCompact V U_ker)
    {k₀ : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {K : ℝ × PlaneCoord → ℝ} (hK : ContDiffOn ℝ ∞ K (Set.univ ×ˢ U_ker)) :
    ∃ Kchart : ℝ → ChartW V hV k₀ p hp,
      Continuous Kchart ∧
      ∀ θ : ℝ, ((Kchart θ).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] (fun y => K (θ, y)) := by
  have hKθ : ∀ θ : ℝ, ContDiffOn ℝ ∞ (fun y => K (θ, y)) U_ker := fun θ =>
    hK.comp (contDiffOn_const.prod contDiffOn_id) fun y hy => ⟨mem_univ _, hy⟩
  have hmem : ∀ θ : ℝ, IsChartSobolev V k₀ p (fun y => K (θ, y)) := fun θ =>
    ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hV hU_ker hVU
      ((hKθ θ).of_le (by exact_mod_cast (le_top : (k₀ : ℕ∞) ≤ ⊤)))⟩
  refine ⟨fun θ => ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ, y)) (hmem θ), ?_,
    fun θ => ChartW.coeFn_ofFun _ (hmem θ)⟩
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  set Cnorm : ℝ := ((chartMultiIndices k₀).card : ℝ) ^ (1 / p.toReal) *
      (volume V).toReal ^ (1 / p.toReal)
  have hCnorm : 0 ≤ Cnorm := by positivity
  set η : ℝ := ε / (Cnorm + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hδ_ab : ∀ ab ∈ chartMultiIndices k₀, ∃ δ > 0, ∀ θ, |θ - θ₀| < δ → ∀ y ∈ closure V,
      ‖ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) (fun x => K (θ, x)) y -
       ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) (fun x => K (θ₀, x)) y‖ ≤ η := by
    intro ab _
    let D : ℝ × PlaneCoord → ℝ := fun q =>
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) (fun x => K (q.1, x)) q.2
    have hDcont : ContinuousOn D (Set.univ ×ˢ U_ker) :=
      (chartWordDeriv_param_contDiffOn hU_ker hK (chartDirectionWord ab)).continuousOn
    have hloc : ∀ y ∈ closure V, ∃ r > 0, ∀ q ∈ Metric.ball (θ₀, y) r, ‖D q - D (θ₀, y)‖ < η / 2 := by
      intro y hy
      have hcat : ContinuousAt D (θ₀, y) :=
        (hDcont.continuousWithinAt ⟨mem_univ _, hVU.2 hy⟩).continuousAt
          ((isOpen_univ.prod hU_ker).mem_nhds ⟨mem_univ _, hVU.2 hy⟩)
      exact Metric.eventually_nhds_iff_ball.mp
        (Metric.tendsto_nhds.mp hcat (η / 2) (half_pos hη))
    choose r hr_pos hr_lt using hloc
    classical
    let Ucov : PlaneCoord → Set PlaneCoord :=
      fun y => if h : y ∈ closure V then Metric.ball y (r y h) else ∅
    have hUopen : ∀ y ∈ closure V, IsOpen (Ucov y) := fun y hy => by
      simp only [Ucov, dif_pos hy]; exact isOpen_ball
    have hcov : closure V ⊆ ⋃ y ∈ closure V, Ucov y := fun y hy =>
      mem_biUnion hy (by simp only [Ucov, dif_pos hy]; exact mem_ball_self (hr_pos y hy))
    obtain ⟨s₀, hs₀_sub, hs₀_fin, hs₀_cov⟩ := hVU.1.elim_finite_subcover_image hUopen hcov
    let s : Finset PlaneCoord := hs₀_fin.toFinset
    have hs_sub : ∀ y ∈ s, y ∈ closure V := fun y hy => hs₀_sub (hs₀_fin.mem_toFinset.mp hy)
    have hδ_ex : ∃ δ > 0, ∀ y ∈ s, ∀ hy : y ∈ closure V, δ ≤ r y hy := by
      have : ∀ (t : Finset PlaneCoord), (∀ y ∈ t, y ∈ closure V) →
          ∃ δ > 0, ∀ y ∈ t, ∀ hy : y ∈ closure V, δ ≤ r y hy := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; exact ⟨1, one_pos, fun _ h => absurd h (Finset.not_mem_empty _)⟩
        | @insert c t hc ih =>
          intro ht_sub
          obtain ⟨δ₁, hδ₁, hδ₁t⟩ := ih (fun x hx => ht_sub x (Finset.mem_insert_of_mem hx))
          have hcV : c ∈ closure V := ht_sub c (Finset.mem_insert_self c t)
          refine ⟨min δ₁ (r c hcV), lt_min hδ₁ (hr_pos c hcV), fun y hy hyV => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyt
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hδ₁t y hyt hyV)
      exact this s hs_sub
    obtain ⟨δ, hδ, hδ_le⟩ := hδ_ex
    refine ⟨δ, hδ, fun θ hθ y hy => ?_⟩
    obtain ⟨y₀, hy₀s₀, hy_in⟩ := mem_iUnion₂.mp (hs₀_cov hy)
    have hy₀s : y₀ ∈ s := hs₀_fin.mem_toFinset.mpr hy₀s₀
    have hy₀V : y₀ ∈ closure V := hs₀_sub hy₀s₀
    simp only [Ucov, dif_pos hy₀V] at hy_in
    have hq1 : (θ, y) ∈ Metric.ball (θ₀, y₀) (r y₀ hy₀V) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hθ (hδ_le y₀ hy₀s hy₀V), hy_in⟩
    have hq2 : (θ₀, y) ∈ Metric.ball (θ₀, y₀) (r y₀ hy₀V) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hr_pos y₀ hy₀V], hy_in⟩
    have h1 := hr_lt y₀ hy₀V (θ, y) hq1
    have h2 := hr_lt y₀ hy₀V (θ₀, y) hq2
    calc ‖D (θ, y) - D (θ₀, y)‖
        = ‖(D (θ, y) - D (θ₀, y₀)) - (D (θ₀, y) - D (θ₀, y₀))‖ := by ring_nf
      _ ≤ ‖D (θ, y) - D (θ₀, y₀)‖ + ‖D (θ₀, y) - D (θ₀, y₀)‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1.le h2.le
      _ = η := add_halves η
  choose δab hδab_pos hδab_le using hδ_ab
  have hδ_all : ∃ δ > 0, ∀ ab (hab : ab ∈ chartMultiIndices k₀), δ ≤ δab ab hab := by
    let S := chartMultiIndices k₀
    have : ∀ (T : Finset (ℕ × ℕ)) (hsub : ∀ ab ∈ T, ab ∈ chartMultiIndices k₀),
        ∃ δ > 0, ∀ ab (hab : ab ∈ T), δ ≤ δab ab (hsub ab hab) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, fun _ h => absurd h (Finset.not_mem_empty _)⟩
      | @insert c t hc ih =>
        intro hsub
        obtain ⟨δ₁, hδ₁, hδ₁t⟩ := ih (fun x hx => hsub x (Finset.mem_insert_of_mem hx))
        have hcM : c ∈ chartMultiIndices k₀ := hsub c (Finset.mem_insert_self c t)
        refine ⟨min δ₁ (δab c hcM), lt_min hδ₁ (hδab_pos c hcM), fun ab hab => ?_⟩
        rcases Finset.mem_insert.mp hab with rfl | habt
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδ₁t ab habt)
    exact this S (fun _ h => h)
  obtain ⟨δ, hδ, hδ_le⟩ := hδ_all
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  rw [dist_eq_norm]
  have hdiff_mem : IsChartSobolev V k₀ p (fun y => K (θ, y) - K (θ₀, y)) :=
    ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hV hU_ker hVU
      (((hKθ θ).sub (hKθ θ₀)).of_le (by exact_mod_cast (le_top : (k₀ : ℕ∞) ≤ ⊤)))⟩
  have hsub_eq : ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ, y)) (hmem θ) -
      ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ₀, y)) (hmem θ₀) =
      ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ, y) - K (θ₀, y)) hdiff_mem := by
    ext1
    refine AEEqFun.ext ?_
    have h1 := AEEqFun.coeFn_sub
      (ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ, y)) (hmem θ)).val
      (ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ₀, y)) (hmem θ₀)).val
    have h2 := ChartW.coeFn_ofFun (hU := hV) (hp := hp) (fun y => K (θ, y)) (hmem θ)
    have h3 := ChartW.coeFn_ofFun (hU := hV) (hp := hp) (fun y => K (θ₀, y)) (hmem θ₀)
    have h4 := ChartW.coeFn_ofFun (hU := hV) (hp := hp) (fun y => K (θ, y) - K (θ₀, y)) hdiff_mem
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    change ((ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ, y)) (hmem θ) -
      ChartW.ofFun (hU := hV) (hp := hp) (fun y => K (θ₀, y)) (hmem θ₀)).val : PlaneCoord → ℝ) y = _
    rw [ChartW.val_sub, hy1, Pi.sub_apply, hy2, hy3, hy4]
  rw [hsub_eq, ChartW.norm_ofFun]
  have hnorm_le := ChartW.chartSobolevNorm_le_of_contDiffOn hV hp hU_ker hVU
    (((hKθ θ).sub (hKθ θ₀)).of_le (by exact_mod_cast (le_top : (k₀ : ℕ∞) ≤ ⊤)))
    hη.le (fun ab hab y hy => by
      rw [chartWordDeriv_sub hU_ker (hKθ θ) (hKθ θ₀) (chartDirectionWord ab) y (hVU.2 (subset_closure hy))]
      exact hδab_le ab hab θ (lt_of_lt_of_le (by simpa [Real.dist_eq] using hθ) (hδ_le ab hab)) y (subset_closure hy))
  calc chartSobolevNorm V k₀ p (fun y => K (θ, y) - K (θ₀, y))
      ≤ Cnorm * η := hnorm_le
    _ < (Cnorm + 1) * η := mul_lt_mul_of_pos_right (lt_add_one Cnorm) hη
    _ = ε := mul_div_cancel₀ ε (by linarith)

end SmoothKernel

/-! ### Pointwise evaluation functional on `ChartW` -/

section EvalCLM

/-- Pointwise evaluation `f ↦ rep hk f y` as a continuous ℝ-linear functional on `ChartW V`. -/
def evalCLM {V : Set PlaneCoord} (hV : IsOpen V) {k₀ : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}
    (hk : ChartSobolevPointwiseCondition k₀ 0 p) {y : PlaneCoord} (hy : y ∈ V) :
    ChartW V hV k₀ p hp →L[ℝ] ℝ := by
  have hex : ∃ C ≥ 0, ∀ f : ChartW V hV k₀ p hp, ‖rep hk f y‖ ≤ C * ‖f‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV y hy
    have hrel : IsChartRelCompact (Metric.ball y (r / 2)) V := by
      refine ⟨(isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall, ?_⟩
      exact closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
    obtain ⟨C, hC, hsup⟩ := exists_sup_bound (hU := hV) (hp := hp) hk isOpen_ball hrel
    exact ⟨C, hC.le, fun f => hsup f y (subset_closure (mem_ball_self (half_pos hr)))⟩
  exact LinearMap.mkContinuous
    ({ toFun := fun f => rep hk f y
       map_add' := fun f g => rep_add hk f g hy
       map_smul' := fun c f => by simp [rep_smul hk c f hy] } : ChartW V hV k₀ p hp →ₗ[ℝ] ℝ)
    (Classical.choose hex)
    (Classical.choose_spec hex).2

@[simp] theorem evalCLM_apply {V : Set PlaneCoord} (hV : IsOpen V) {k₀ : ℕ} {p : ℝ≥0∞}
    {hp : IsSobolevExponent p} (hk : ChartSobolevPointwiseCondition k₀ 0 p)
    {y : PlaneCoord} (hy : y ∈ V) (f : ChartW V hV k₀ p hp) :
    evalCLM hV hk hy f = rep hk f y := rfl

end EvalCLM

/-! ### Cauchy integral formula for `f` and `deriv f` -/

section CauchyFormula

private theorem cauchy_deriv_formula {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball w₀ (2 * ρ)))
    {w : ℂ} (hw : w ∈ Metric.ball w₀ ρ) :
    deriv g w = (2 * Real.pi * Complex.I)⁻¹ •
      ∮ z in C(w₀, 3 * ρ / 2), ((z - w) ^ 2)⁻¹ • g z := by
  let R₁ : ℝ := 3 * ρ / 2
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have hcl_sub : Metric.closedBall w₀ R₁ ⊆ Metric.ball w₀ (2 * ρ) :=
    Metric.closedBall_subset_ball (by dsimp [R₁]; linarith)
  have hdiff_cl : DiffContOnCl ℂ g (Metric.ball w₀ R₁) := by
    refine ⟨hg.mono (Metric.ball_subset_ball (by dsimp [R₁]; linarith)), ?_⟩
    exact (hg.continuousOn).mono (closure_ball_subset_closedBall.trans hcl_sub)
  have hcauchy_val : ∀ u ∈ Metric.ball w₀ ρ,
      g u = (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(w₀, R₁), (z - u)⁻¹ • g z := by
    intro u hu
    have hu1 : u ∈ Metric.ball w₀ R₁ := Metric.ball_subset_ball (by dsimp [R₁]; linarith) hu
    have hci := hdiff_cl.circleIntegral_sub_inv_smul hu1
    rw [hci, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  have hg_cont : ContinuousOn (fun θ => g (circleMap w₀ R₁ θ)) (Set.Icc 0 (2 * Real.pi)) :=
    (hg.continuousOn.mono hcl_sub).comp (continuous_circleMap w₀ R₁).continuousOn
      fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere w₀ hR₁_pos.le θ)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hMg0 : 0 ≤ max Mg 0 := le_max_right _ _
  have hsep : ∀ θ : ℝ, ∀ u ∈ Metric.ball w₀ (5 * ρ / 4),
      ρ / 4 ≤ ‖circleMap w₀ R₁ θ - u‖ := by
    intro θ u hu
    have h1 : ‖circleMap w₀ R₁ θ - w₀‖ = 3 * ρ / 2 := by
      have : ‖circleMap w₀ R₁ θ - w₀‖ = R₁ := by simp [circleMap, abs_of_pos hR₁_pos]
      exact this
    have h2 : ‖u - w₀‖ < 5 * ρ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have htri : ‖circleMap w₀ R₁ θ - w₀‖ ≤ ‖circleMap w₀ R₁ θ - u‖ + ‖u - w₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap w₀ R₁ θ - u) (u - w₀)
    rw [h1] at htri
    linarith
  have hball_sub : Metric.ball w (ρ / 4) ⊆ Metric.ball w₀ (5 * ρ / 4) := by
    intro u hu
    rw [Metric.mem_ball] at hu hw ⊢
    calc dist u w₀ ≤ dist u w + dist w w₀ := dist_triangle u w w₀
      _ < ρ / 4 + ρ := add_lt_add hu hw
      _ = 5 * ρ / 4 := by ring
  have hd_cont : Continuous (deriv (circleMap w₀ R₁)) := by
    have : deriv (circleMap w₀ R₁) = fun θ => circleMap 0 R₁ θ * Complex.I := by
      funext θ; exact deriv_circleMap w₀ R₁ θ
    rw [this]
    exact (continuous_circleMap 0 R₁).mul continuous_const
  have hhd_int : HasDerivAt
      (fun u => ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap w₀ R₁) θ • ((circleMap w₀ R₁ θ - u)⁻¹ • g (circleMap w₀ R₁ θ)))
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap w₀ R₁) θ • (((circleMap w₀ R₁ θ - w) ^ 2)⁻¹ • g (circleMap w₀ R₁ θ))) w := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u θ => deriv (circleMap w₀ R₁) θ •
        ((circleMap w₀ R₁ θ - u)⁻¹ • g (circleMap w₀ R₁ θ)))
      (F' := fun u θ => deriv (circleMap w₀ R₁) θ •
        (((circleMap w₀ R₁ θ - u) ^ 2)⁻¹ • g (circleMap w₀ R₁ θ)))
      (bound := fun _ => R₁ * (((ρ / 4) ^ 2)⁻¹ * max Mg 0))
      (by linarith : (0 : ℝ) < ρ / 4) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds w (by linarith : (0 : ℝ) < ρ / 4)] with u hu
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      have hnz : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circleMap w₀ R₁ θ - u ≠ 0 := fun θ _ h0 => by
        have := hsep θ u (hball_sub hu)
        rw [h0, norm_zero] at this; linarith
      have hct : ContinuousOn (fun θ => deriv (circleMap w₀ R₁) θ •
          ((circleMap w₀ R₁ θ - u)⁻¹ • g (circleMap w₀ R₁ θ))) (Set.Icc 0 (2 * Real.pi)) :=
        hd_cont.continuousOn.smul
          ((((continuous_circleMap w₀ R₁).continuousOn.sub continuousOn_const).inv₀ hnz).smul hg_cont)
      exact (hct.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hnz : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circleMap w₀ R₁ θ - w ≠ 0 := fun θ _ h0 => by
        have := hsep θ w (hball_sub (mem_ball_self (by linarith)))
        rw [h0, norm_zero] at this; linarith
      exact (hd_cont.continuousOn.smul
        ((((continuous_circleMap w₀ R₁).continuousOn.sub continuousOn_const).inv₀ hnz).smul
          hg_cont)).intervalIntegrable_of_Icc Real.two_pi_pos.le
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      have hnz : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (circleMap w₀ R₁ θ - w) ^ 2 ≠ 0 := fun θ _ h0 => by
        have h0' := pow_eq_zero h0
        have := hsep θ w (hball_sub (mem_ball_self (by linarith)))
        rw [h0', norm_zero] at this; linarith
      exact ((hd_cont.continuousOn.smul
        (((((continuous_circleMap w₀ R₁).continuousOn.sub continuousOn_const).pow 2).inv₀ hnz).smul
          hg_cont)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun θ hθ u hu => ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
      have hθI : θ ∈ Set.Icc 0 (2 * Real.pi) := Set.Ioc_subset_Icc_self hθ
      have hd_norm : ‖deriv (circleMap w₀ R₁) θ‖ = R₁ := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simp [circleMap, abs_of_pos hR₁_pos]
      have hinv_le : ‖((circleMap w₀ R₁ θ - u) ^ 2)⁻¹‖ ≤ ((ρ / 4) ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow]
        exact inv_anti₀ (sq_pos_of_pos (by linarith))
          (pow_le_pow_left₀ (by linarith) (hsep θ u (hball_sub hu)) 2)
      simp only [smul_eq_mul, norm_mul, hd_norm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hinv_le ((hMg θ hθI).trans (le_max_left _ _)) (norm_nonneg _)
          (inv_nonneg.mpr (sq_nonneg _))) hR₁_pos.le
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ u hu => ?_
      have hnz : circleMap w₀ R₁ θ - u ≠ 0 := fun h0 => by
        have := hsep θ u (hball_sub hu)
        rw [h0, norm_zero] at this; linarith
      have hsub : HasDerivAt (fun u' => circleMap w₀ R₁ θ - u') (-1) u :=
        (hasDerivAt_id u).const_sub (circleMap w₀ R₁ θ)
      have hinv : HasDerivAt (fun u' => (circleMap w₀ R₁ θ - u')⁻¹)
          (((circleMap w₀ R₁ θ - u) ^ 2)⁻¹) u := by
        have h := hsub.inv hnz
        simpa [div_eq_mul_inv] using h
      exact (hinv.smul_const (g (circleMap w₀ R₁ θ))).const_smul (deriv (circleMap w₀ R₁) θ)
  have hhd_g : HasDerivAt g
      ((2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(w₀, R₁), ((z - w) ^ 2)⁻¹ • g z) w := by
    have h1 := hhd_int.const_smul (2 * Real.pi * Complex.I)⁻¹
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    exact hcauchy_val u hu
  exact hhd_g.deriv

private lemma rep_integral_lsmul {V : Set PlaneCoord} {hV : IsOpen V}
    {k₀ : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}
    (hk : ChartSobolevPointwiseCondition k₀ 0 p)
    {a : ℝ → ℝ} (ha : Continuous a)
    {K : ℝ → ChartW V hV k₀ p hp} (hK : Continuous K)
    {y : PlaneCoord} (hy : y ∈ V) :
    rep hk (∫ θ in (0 : ℝ)..2 * Real.pi,
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ChartW V hV k₀ p hp)) (a θ) (K θ)) y =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a θ * rep hk (K θ) y := by
  have hfun : (fun θ => (ContinuousLinearMap.lsmul ℝ ℝ (E := ChartW V hV k₀ p hp)) (a θ) (K θ)) =
      fun θ => a θ • K θ := rfl
  rw [hfun]
  have hint : IntervalIntegrable (fun θ => a θ • K θ) volume 0 (2 * Real.pi) :=
    (ha.smul hK).intervalIntegrable _ _
  have hcomm := (evalCLM hV hk hy).intervalIntegral_comp_comm hint
  change evalCLM hV hk hy (∫ θ in (0 : ℝ)..2 * Real.pi, a θ • K θ) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [evalCLM_apply, rep_smul hk _ _ hy, smul_eq_mul]

private def cauchyKernel (w₀ : ℂ) (ρ : ℝ) (m : ℕ) (q : ℝ × PlaneCoord) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((circleMap w₀ (3 * ρ / 2) q.1 - complexOfPlane q.2) ^ (m + 1))⁻¹ *
    deriv (circleMap w₀ (3 * ρ / 2)) q.1

private lemma cauchy_kernel_contDiffOn {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ContDiffOn ℝ ∞ (cauchyKernel w₀ ρ m)
      (Set.univ ×ˢ {y : PlaneCoord | complexOfPlane y ∈ Metric.ball w₀ (5 * ρ / 4)}) := by
  unfold cauchyKernel
  let R₁ : ℝ := 3 * ρ / 2
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  let U_ker : Set PlaneCoord := {y | complexOfPlane y ∈ Metric.ball w₀ (5 * ρ / 4)}
  have hcm : ContDiff ℝ ∞ (fun θ : ℝ => circleMap w₀ R₁ θ) := by
    unfold circleMap
    exact contDiff_const.add
      (contDiff_const.mul (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  have hdcm : ContDiff ℝ ∞ (fun θ : ℝ => deriv (circleMap w₀ R₁) θ) := by
    have heq : (fun θ : ℝ => deriv (circleMap w₀ R₁) θ) =
        fun θ => circleMap 0 R₁ θ * Complex.I := by
      funext θ; exact deriv_circleMap w₀ R₁ θ
    rw [heq]
    unfold circleMap
    exact (contDiff_const.add (contDiff_const.mul
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))).mul
      contDiff_const
  have hdiff : ContDiffOn ℝ ∞
      (fun q : ℝ × PlaneCoord => (circleMap w₀ R₁ q.1 - complexOfPlane q.2) ^ (m + 1))
      (Set.univ ×ˢ U_ker) :=
    (((hcm.comp contDiff_fst).sub (complexOfPlaneCLM.contDiff.comp contDiff_snd)).pow (m + 1)).contDiffOn
  have hnz : ∀ q ∈ Set.univ ×ˢ U_ker,
      (circleMap w₀ R₁ q.1 - complexOfPlane q.2) ^ (m + 1) ≠ 0 := by
    intro q hq h0
    have h0' := pow_eq_zero h0
    have h1 : ‖circleMap w₀ R₁ q.1 - w₀‖ = 3 * ρ / 2 := by
      have : ‖circleMap w₀ R₁ q.1 - w₀‖ = R₁ := by simp [circleMap, abs_of_pos hR₁_pos]
      exact this
    have h2 : ‖complexOfPlane q.2 - w₀‖ < 5 * ρ / 4 := by
      simpa [U_ker, Metric.mem_ball, dist_eq_norm] using hq.2
    have htri : ‖circleMap w₀ R₁ q.1 - w₀‖ ≤
        ‖circleMap w₀ R₁ q.1 - complexOfPlane q.2‖ + ‖complexOfPlane q.2 - w₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (circleMap w₀ R₁ q.1 - complexOfPlane q.2) (complexOfPlane q.2 - w₀)
    rw [h0', norm_zero, zero_add, h1] at htri
    linarith
  exact (contDiffOn_const.mul (hdiff.inv hnz)).mul (hdcm.comp contDiff_fst).contDiffOn

private lemma integral_lsmul_chartW {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Set E} (hR : IsOpen R) {r : ℕ}
    {V : Set PlaneCoord} {hV : IsOpen V} {k₀ : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}
    (hk : ChartSobolevPointwiseCondition k₀ 0 p)
    {a : ℝ × E → ℝ} (ha : ContDiffOn ℝ r a (Set.univ ×ˢ R))
    {K : ℝ → ChartW V hV k₀ p hp} (hK : Continuous K)
    {kfun : ℝ → PlaneCoord → ℝ} (hkfun : ∀ θ, ∀ y ∈ V, rep hk (K θ) y = kfun θ y) :
    ∃ G : E → ChartW V hV k₀ p hp, ContDiffOn ℝ r G R ∧
      ∀ t ∈ R, ∀ y ∈ V, rep hk (G t) y = ∫ θ in (0 : ℝ)..2 * Real.pi, a (θ, t) * kfun θ y := by
  let bil : ℝ →L[ℝ] ChartW V hV k₀ p hp →L[ℝ] ChartW V hV k₀ p hp :=
    ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, bil (a (θ, t)) (K θ),
    contDiffOn_integral_bil hR Real.two_pi_pos.le r ℝ
      (ChartW V hV k₀ p hp) (ChartW V hV k₀ p hp) bil K hK.continuousOn a ha,
    fun t ht y hy => ?_⟩
  have ha_t : Continuous (fun θ => a (θ, t)) :=
    continuous_iff_continuousOn_univ.mpr
      (ha.continuousOn.comp
        (continuousOn_id (s := Set.univ) |>.prod continuousOn_const)
        fun θ _ => ⟨mem_univ _, ht⟩)
  rw [rep_integral_lsmul hk ha_t hK hy]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [hkfun θ y hy]

private lemma cauchy_mode_re_im {w₀ : ℂ} {ρ : ℝ} {m : ℕ} {y : PlaneCoord}
    {g : ℂ → ℂ}
    (hg_cont : Continuous (fun θ : ℝ => g (circleMap w₀ (3 * ρ / 2) θ)))
    (hK_cont : Continuous (fun θ : ℝ => cauchyKernel w₀ ρ m (θ, y))) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (m + 1))⁻¹ • g z)).re =
      (∫ θ in (0 : ℝ)..2 * Real.pi, (g (circleMap w₀ (3 * ρ / 2) θ)).re * (cauchyKernel w₀ ρ m (θ, y)).re) -
      (∫ θ in (0 : ℝ)..2 * Real.pi, (g (circleMap w₀ (3 * ρ / 2) θ)).im * (cauchyKernel w₀ ρ m (θ, y)).im) ∧
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (m + 1))⁻¹ • g z)).im =
      (∫ θ in (0 : ℝ)..2 * Real.pi, (g (circleMap w₀ (3 * ρ / 2) θ)).re * (cauchyKernel w₀ ρ m (θ, y)).im) +
      (∫ θ in (0 : ℝ)..2 * Real.pi, (g (circleMap w₀ (3 * ρ / 2) θ)).im * (cauchyKernel w₀ ρ m (θ, y)).re) := by
  have hint_C : IntervalIntegrable (fun θ => cauchyKernel w₀ ρ m (θ, y) * g (circleMap w₀ (3 * ρ / 2) θ))
      volume 0 (2 * Real.pi) :=
    (hK_cont.mul hg_cont).intervalIntegrable _ _
  have hci_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (m + 1))⁻¹ • g z) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, cauchyKernel w₀ ρ m (θ, y) * g (circleMap w₀ (3 * ρ / 2) θ) := by
    unfold circleIntegral cauchyKernel
    rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [smul_eq_mul]
    ring
  have hre_cont : Continuous (fun θ => (g (circleMap w₀ (3 * ρ / 2) θ)).re) :=
    Complex.continuous_re.comp hg_cont
  have him_cont : Continuous (fun θ => (g (circleMap w₀ (3 * ρ / 2) θ)).im) :=
    Complex.continuous_im.comp hg_cont
  have hKre : Continuous (fun θ => (cauchyKernel w₀ ρ m (θ, y)).re) := Complex.continuous_re.comp hK_cont
  have hKim : Continuous (fun θ => (cauchyKernel w₀ ρ m (θ, y)).im) := Complex.continuous_im.comp hK_cont
  constructor
  · rw [hci_eq, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_C,
      ← intervalIntegral.integral_sub
        ((hre_cont.mul hKre).intervalIntegrable _ _)
        ((him_cont.mul hKim).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.reCLM_apply, Complex.mul_re]
    ring
  · rw [hci_eq, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_C,
      ← intervalIntegral.integral_add
        ((hre_cont.mul hKim).intervalIntegrable _ _)
        ((him_cont.mul hKre).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.imCLM_apply, Complex.mul_im]
    ring

private lemma cauchy_kernel_chartW {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVsub : ∀ y ∈ closure V, complexOfPlane y ∈ Metric.ball w₀ ρ)
    {k₀ : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k₀ 0 p) (m : ℕ) :
    ∃ K_re K_im : ℝ → ChartW V hV k₀ p hp,
      Continuous K_re ∧ Continuous K_im ∧
      (∀ θ, ∀ y ∈ V, rep hk (K_re θ) y = (cauchyKernel w₀ ρ m (θ, y)).re) ∧
      (∀ θ, ∀ y ∈ V, rep hk (K_im θ) y = (cauchyKernel w₀ ρ m (θ, y)).im) ∧
      (∀ y ∈ V, Continuous (fun θ => cauchyKernel w₀ ρ m (θ, y))) := by
  let U_ker : Set PlaneCoord := {y | complexOfPlane y ∈ Metric.ball w₀ (5 * ρ / 4)}
  have hU_ker : IsOpen U_ker := isOpen_ball.preimage complexOfPlaneCLM.continuous
  have hVU_ker : IsChartRelCompact V U_ker :=
    ⟨hVc, fun y hy => Metric.ball_subset_ball (by linarith) (hVsub y hy)⟩
  have hker_smooth : ContDiffOn ℝ ∞ (cauchyKernel w₀ ρ m) (Set.univ ×ˢ U_ker) :=
    cauchy_kernel_contDiffOn hρ m
  have hK_re_sm : ContDiffOn ℝ ∞ (fun q => (cauchyKernel w₀ ρ m q).re) (Set.univ ×ˢ U_ker) :=
    Complex.reCLM.contDiff.comp_contDiffOn hker_smooth
  have hK_im_sm : ContDiffOn ℝ ∞ (fun q => (cauchyKernel w₀ ρ m q).im) (Set.univ ×ˢ U_ker) :=
    Complex.imCLM.contDiff.comp_contDiffOn hker_smooth
  obtain ⟨K_re, hK_re_cont, hK_re_ae⟩ :=
    continuous_chartW_of_smoothKernel hV hU_ker hVU_ker hp hK_re_sm
  obtain ⟨K_im, hK_im_cont, hK_im_ae⟩ :=
    continuous_chartW_of_smoothKernel hV hU_ker hVU_ker hp hK_im_sm
  refine ⟨K_re, K_im, hK_re_cont, hK_im_cont, ?_, ?_, ?_⟩
  · intro θ y hy
    have hcont : ContinuousOn (fun x => (cauchyKernel w₀ ρ m (θ, x)).re) V :=
      hK_re_sm.continuousOn.comp
        ((continuousOn_const (c := θ)).prod continuousOn_id)
        fun x hx => ⟨mem_univ _, hVU_ker.2 (subset_closure hx)⟩
    exact rep_eqOn hk (K_re θ) hcont (hK_re_ae θ).symm hy
  · intro θ y hy
    have hcont : ContinuousOn (fun x => (cauchyKernel w₀ ρ m (θ, x)).im) V :=
      hK_im_sm.continuousOn.comp
        ((continuousOn_const (c := θ)).prod continuousOn_id)
        fun x hx => ⟨mem_univ _, hVU_ker.2 (subset_closure hx)⟩
    exact rep_eqOn hk (K_im θ) hcont (hK_im_ae θ).symm hy
  · intro y hy
    exact continuous_iff_continuousOn_univ.mpr
      (hker_smooth.continuousOn.comp
        ((continuousOn_id (s := Set.univ)).prod (continuousOn_const (c := y)))
        fun θ _ => ⟨mem_univ _, hVU_ker.2 (subset_closure hy)⟩)

private lemma contDiff_circleMap (w₀ : ℂ) (R : ℝ) :
    ContDiff ℝ ∞ (fun θ : ℝ => circleMap w₀ R θ) := by
  have h1 : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
    Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))
  have h2 : ContDiff ℝ ∞ (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp h1
  have h3 : ContDiff ℝ ∞ (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    (contDiff_const (c := (R : ℂ))).mul h2
  have h4 : ContDiff ℝ ∞ (fun θ : ℝ => w₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    (contDiff_const (c := w₀)).add h3
  exact h4

private lemma contDiffOn_comp_circleMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {R : Set E} {r : ℕ}
    {f : ℂ × E → ℂ}
    (hf_smooth : ContDiffOn ℝ r f (Metric.ball w₀ (2 * ρ) ×ˢ R)) :
    ContDiffOn ℝ r (fun q : ℝ × E => f (circleMap w₀ (3 * ρ / 2) q.1, q.2)) (Set.univ ×ˢ R) := by
  have hcm : ContDiff ℝ r (fun θ : ℝ => circleMap w₀ (3 * ρ / 2) θ) :=
    (contDiff_circleMap w₀ (3 * ρ / 2)).of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))
  have hmap : ContDiffOn ℝ r (fun q : ℝ × E => (circleMap w₀ (3 * ρ / 2) q.1, q.2)) (Set.univ ×ˢ R) :=
    ((hcm.comp contDiff_fst).prod contDiff_snd).contDiffOn
  refine hf_smooth.comp hmap fun q hq => ⟨?_, hq.2⟩
  have hmem : circleMap w₀ (3 * ρ / 2) q.1 ∈ Metric.sphere w₀ (3 * ρ / 2) :=
    circleMap_mem_sphere w₀ (by linarith) q.1
  exact Metric.closedBall_subset_ball (by linarith) (Metric.sphere_subset_closedBall hmem)

private lemma continuous_comp_circleMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {R : Set E} {r : ℕ}
    {f : ℂ × E → ℂ}
    (hf_smooth : ContDiffOn ℝ r f (Metric.ball w₀ (2 * ρ) ×ˢ R))
    {t : E} (ht : t ∈ R) :
    Continuous (fun θ : ℝ => f (circleMap w₀ (3 * ρ / 2) θ, t)) := by
  have h1 : Continuous (fun θ : ℝ => circleMap w₀ (3 * ρ / 2) θ) :=
    (contDiff_circleMap w₀ (3 * ρ / 2)).continuous
  have h2 : Continuous (fun θ : ℝ => (circleMap w₀ (3 * ρ / 2) θ, t)) :=
    h1.prod_mk continuous_const
  exact hf_smooth.continuousOn.comp_continuous h2 fun θ =>
    ⟨Metric.closedBall_subset_ball (by linarith)
      (Metric.sphere_subset_closedBall (circleMap_mem_sphere w₀ (by linarith) θ)), ht⟩

private lemma combine_re_im_chartW {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Set E} (hR : IsOpen R) {r : ℕ}
    {V : Set PlaneCoord} {hV : IsOpen V} {k₀ : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}
    (hk : ChartSobolevPointwiseCondition k₀ 0 p)
    {a_re a_im : ℝ × E → ℝ}
    (ha_re : ContDiffOn ℝ r a_re (Set.univ ×ˢ R))
    (ha_im : ContDiffOn ℝ r a_im (Set.univ ×ˢ R))
    {K_re K_im : ℝ → ChartW V hV k₀ p hp}
    (hK_re : Continuous K_re) (hK_im : Continuous K_im)
    {k_re k_im : ℝ → PlaneCoord → ℝ}
    (hk_re : ∀ θ, ∀ y ∈ V, rep hk (K_re θ) y = k_re θ y)
    (hk_im : ∀ θ, ∀ y ∈ V, rep hk (K_im θ) y = k_im θ y) :
    ∃ G_re G_im : E → ChartW V hV k₀ p hp,
      ContDiffOn ℝ r G_re R ∧ ContDiffOn ℝ r G_im R ∧
      ∀ t ∈ R, ∀ y ∈ V,
        rep hk (G_re t) y =
          (∫ θ in (0 : ℝ)..2 * Real.pi, a_re (θ, t) * k_re θ y) -
          (∫ θ in (0 : ℝ)..2 * Real.pi, a_im (θ, t) * k_im θ y) ∧
        rep hk (G_im t) y =
          (∫ θ in (0 : ℝ)..2 * Real.pi, a_re (θ, t) * k_im θ y) +
          (∫ θ in (0 : ℝ)..2 * Real.pi, a_im (θ, t) * k_re θ y) := by
  obtain ⟨G1, hG1_cd, hG1_rep⟩ := integral_lsmul_chartW hR hk ha_re hK_re hk_re
  obtain ⟨G2, hG2_cd, hG2_rep⟩ := integral_lsmul_chartW hR hk ha_im hK_im hk_im
  obtain ⟨G3, hG3_cd, hG3_rep⟩ := integral_lsmul_chartW hR hk ha_re hK_im hk_im
  obtain ⟨G4, hG4_cd, hG4_rep⟩ := integral_lsmul_chartW hR hk ha_im hK_re hk_re
  refine ⟨fun t => G1 t - G2 t, fun t => G3 t + G4 t, hG1_cd.sub hG2_cd, hG3_cd.add hG4_cd,
    fun t ht y hy => ⟨?_, ?_⟩⟩
  · rw [rep_sub hk _ _ hy, hG1_rep t ht y hy, hG2_rep t ht y hy]
  · rw [rep_add hk _ _ hy, hG3_rep t ht y hy, hG4_rep t ht y hy]

private theorem cauchy_chartW_mode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {R : Set E} (hR : IsOpen R) {r : ℕ}
    {f : ℂ × E → ℂ}
    (hf_smooth : ContDiffOn ℝ r f (Metric.ball w₀ (2 * ρ) ×ˢ R))
    {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVsub : ∀ y ∈ closure V, complexOfPlane y ∈ Metric.ball w₀ ρ)
    {k₀ : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k₀ 0 p) (m : ℕ) :
    ∃ G_re G_im : E → ChartW V hV k₀ p hp,
      ContDiffOn ℝ r G_re R ∧ ContDiffOn ℝ r G_im R ∧
      ∀ t ∈ R, ∀ y ∈ V,
        rep hk (G_re t) y =
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (m + 1))⁻¹ • f (z, t))).re ∧
        rep hk (G_im t) y =
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (m + 1))⁻¹ • f (z, t))).im := by
  have hf_bdy := contDiffOn_comp_circleMap hρ hf_smooth
  have hf_re_cd : ContDiffOn ℝ r (fun q : ℝ × E => (f (circleMap w₀ (3 * ρ / 2) q.1, q.2)).re) (Set.univ ×ˢ R) :=
    Complex.reCLM.contDiff.comp_contDiffOn hf_bdy
  have hf_im_cd : ContDiffOn ℝ r (fun q : ℝ × E => (f (circleMap w₀ (3 * ρ / 2) q.1, q.2)).im) (Set.univ ×ˢ R) :=
    Complex.imCLM.contDiff.comp_contDiffOn hf_bdy
  obtain ⟨K_re, K_im, hK_re_cont, hK_im_cont, hK_re_rep, hK_im_rep, hK_y_cont⟩ :=
    cauchy_kernel_chartW hρ hV hVc hVsub hp hk m
  obtain ⟨G_re, G_im, hG_re_cd, hG_im_cd, hG_rep⟩ :=
    combine_re_im_chartW hR hk
      (a_re := fun q : ℝ × E => (f (circleMap w₀ (3 * ρ / 2) q.1, q.2)).re)
      (a_im := fun q : ℝ × E => (f (circleMap w₀ (3 * ρ / 2) q.1, q.2)).im)
      hf_re_cd hf_im_cd hK_re_cont hK_im_cont
      (k_re := fun θ y => (cauchyKernel w₀ ρ m (θ, y)).re)
      (k_im := fun θ y => (cauchyKernel w₀ ρ m (θ, y)).im)
      hK_re_rep hK_im_rep
  exact ⟨G_re, G_im, hG_re_cd, hG_im_cd, fun t ht y hy => by
    have hf_t_cont := continuous_comp_circleMap hρ hf_smooth ht
    have hri := cauchy_mode_re_im (ρ := ρ) (g := fun z => f (z, t)) hf_t_cont (hK_y_cont y hy)
    obtain ⟨h1, h2⟩ := hG_rep t ht y hy
    exact ⟨h1.trans hri.1.symm, h2.trans hri.2.symm⟩⟩

/-- Main holomorphic jet bootstrap theorem into `ChartW V hV k₀ p hp`. -/
theorem holo_chartW_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {R : Set E} (hR : IsOpen R) {r : ℕ}
    {f : ℂ × E → ℂ}
    (hf_smooth : ContDiffOn ℝ r f (Metric.ball w₀ (2 * ρ) ×ˢ R))
    (hf_holo : ∀ t ∈ R, DifferentiableOn ℂ (fun w => f (w, t)) (Metric.ball w₀ (2 * ρ)))
    {V : Set PlaneCoord} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVsub : ∀ y ∈ closure V, complexOfPlane y ∈ Metric.ball w₀ ρ)
    {k₀ : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (hk : ChartSobolevPointwiseCondition k₀ 0 p) :
    (∃ F_re F_im : E → ChartW V hV k₀ p hp,
      ContDiffOn ℝ r F_re R ∧ ContDiffOn ℝ r F_im R ∧
      ∀ t ∈ R, ∀ y ∈ V,
        rep hk (F_re t) y = (f (complexOfPlane y, t)).re ∧
        rep hk (F_im t) y = (f (complexOfPlane y, t)).im) ∧
    (∃ DF_re DF_im : E → ChartW V hV k₀ p hp,
      ContDiffOn ℝ r DF_re R ∧ ContDiffOn ℝ r DF_im R ∧
      ∀ t ∈ R, ∀ y ∈ V,
        rep hk (DF_re t) y = (deriv (fun w => f (w, t)) (complexOfPlane y)).re ∧
        rep hk (DF_im t) y = (deriv (fun w => f (w, t)) (complexOfPlane y)).im) := by
  obtain ⟨F_re, F_im, hF_re_cd, hF_im_cd, hF_eq⟩ :=
    cauchy_chartW_mode hρ hR hf_smooth hV hVc hVsub hp hk 0
  obtain ⟨DF_re, DF_im, hDF_re_cd, hDF_im_cd, hDF_eq⟩ :=
    cauchy_chartW_mode hρ hR hf_smooth hV hVc hVsub hp hk 1
  refine ⟨⟨F_re, F_im, hF_re_cd, hF_im_cd, fun t ht y hy => ?_⟩,
    ⟨DF_re, DF_im, hDF_re_cd, hDF_im_cd, fun t ht y hy => ?_⟩⟩
  · have hcl_sub : Metric.closedBall w₀ (3 * ρ / 2) ⊆ Metric.ball w₀ (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    have hdiff_cl : DiffContOnCl ℂ (fun w => f (w, t)) (Metric.ball w₀ (3 * ρ / 2)) :=
      ⟨(hf_holo t ht).mono (Metric.ball_subset_ball (by linarith)),
        (hf_holo t ht).continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
    have hy1 : complexOfPlane y ∈ Metric.ball w₀ (3 * ρ / 2) :=
      Metric.ball_subset_ball (by linarith) (hVsub y (subset_closure hy))
    have hci := hdiff_cl.circleIntegral_sub_inv_smul hy1
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hval : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(w₀, 3 * ρ / 2), ((z - complexOfPlane y) ^ (0 + 1))⁻¹ • f (z, t)) =
        f (complexOfPlane y, t) := by
      simp_rw [zero_add, pow_one]
      rw [hci, ← smul_eq_mul, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
    have hEq := hF_eq t ht y hy
    rw [hval] at hEq
    exact hEq
  · have hder := cauchy_deriv_formula hρ (hf_holo t ht) (hVsub y (subset_closure hy))
    rw [smul_eq_mul] at hder
    have hEq := hDF_eq t ht y hy
    rw [hder]
    exact hEq

end CauchyFormula

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
