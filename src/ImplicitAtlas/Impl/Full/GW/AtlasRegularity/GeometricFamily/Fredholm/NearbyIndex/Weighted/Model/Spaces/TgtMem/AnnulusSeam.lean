import Mathlib
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge

/-!
# Periodic Cylinder Weak Derivatives and Seam Extension

Provides translation invariance of weak derivatives on periodic strips and extends
`L^2` bounds of weak jets from `(0, 1) × (s₁, s₂)` across the `y₀ = 0` seam to
`(-1/2, 1/2) × (s₁, s₂)`.
-/

noncomputable section
open scoped ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

private lemma chartWeakDeriv_mono_open' {V U : Set PlaneCoord} (hU : IsOpen U)
    (hVU : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have h1 := h.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hL : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have hR : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← hL, ← hR]; exact h1

private lemma chartWeakDerivWord_mono_open' {V U : Set PlaneCoord} (hU : IsOpen U)
    (hVU : V ⊆ U) :
    ∀ {w : List PlaneCoord} {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: _, _, _, ⟨mid, hmid, hd⟩ =>
      ⟨mid, chartWeakDerivWord_mono_open' hU hVU hmid, chartWeakDeriv_mono_open' hU hVU hd⟩

/-! ### 1. Translation invariance & periodicity of weak derivatives -/

lemma locallyIntegrableOn_comp_add_right {U : Set PlaneCoord} {v₀ : PlaneCoord}
    (_hU : IsOpen U) (hshift : ∀ y, y + v₀ ∈ U ↔ y ∈ U)
    {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => f (y + v₀)) U volume := by
  intro x hx
  have hx' : x + v₀ ∈ U := (hshift x).mpr hx
  obtain ⟨s, hs, hint⟩ := hf (x + v₀) hx'
  obtain ⟨t, htOpen, hxt, hts⟩ := mem_nhdsWithin.mp hs
  have hpre : (fun y : PlaneCoord => y + v₀) ⁻¹' t ∈ 𝓝 x :=
    (continuous_add_right v₀).continuousAt.preimage_mem_nhds (htOpen.mem_nhds hxt)
  refine ⟨((fun y => y + v₀) ⁻¹' t) ∩ U,
    inter_mem (mem_nhdsWithin_of_mem_nhds hpre) self_mem_nhdsWithin, ?_⟩
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hsub : ((fun y => y + v₀) ⁻¹' t) ∩ U = (fun y => y + v₀) ⁻¹' (t ∩ U) := by
    ext y; simp [hshift y]
  rw [hsub]
  have hint' : IntegrableOn f (t ∩ U) volume := hint.mono_set hts
  exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight v₀).measurableEmbedding).mpr hint'

lemma chartWeakDeriv_translate {U : Set PlaneCoord} {v₀ v : PlaneCoord}
    (hU : IsOpen U) (hshift : ∀ y, y + v₀ ∈ U ↔ y ∈ U)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => f (y + v₀)) (fun y => g (y + v₀)) := by
  refine ⟨locallyIntegrableOn_comp_add_right hU hshift h.1,
    locallyIntegrableOn_comp_add_right hU hshift h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (y - v₀)
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · exact hφ.2.1.comp_homeomorph (Homeomorph.subRight v₀)
    · intro y hy
      have hy' : y - v₀ ∈ tsupport φ := by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 (y - v₀)] 0 := not_mem_tsupport_iff_eventuallyEq.mp hnot
        have hev' : ψ =ᶠ[𝓝 y] 0 :=
          ((continuous_sub_right v₀).continuousAt).eventually hev
        exact not_mem_tsupport_iff_eventuallyEq.mpr hev' hy
      have hmem : y - v₀ ∈ U := hφ.2.2 hy'
      simpa [sub_add_cancel] using (hshift (y - v₀)).mpr hmem
  have hfd : ∀ y, fderiv ℝ ψ y v = fderiv ℝ φ (y - v₀) v := by
    intro y
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ (y - v₀)).comp (ContinuousLinearMap.id ℝ PlaneCoord)) y :=
      ((hφ.1 1).differentiable (by norm_num) (y - v₀)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const v₀)
    simp [h1.fderiv]
  have hpreU : (fun y : PlaneCoord => y + v₀) ⁻¹' U = U := by
    ext y; exact hshift y
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hL : (∫ y in U, f (y + v₀) * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ ψ y v := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight v₀).measurableEmbedding
      (fun y => f y * fderiv ℝ ψ y v) U
    rw [hpreU] at h1
    simpa [hfd, add_sub_cancel_right] using h1
  have hR : (∫ y in U, g (y + v₀) * φ y) = ∫ y in U, g y * ψ y := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight v₀).measurableEmbedding
      (fun y => g y * ψ y) U
    rw [hpreU] at h1
    simpa [ψ, add_sub_cancel_right] using h1
  rw [hL, hR]
  exact h.2.2 ψ hψ_test

lemma chartWeakDerivWord_translate {U : Set PlaneCoord} {v₀ : PlaneCoord}
    (hU : IsOpen U) (hshift : ∀ y, y + v₀ ∈ U ↔ y ∈ U) :
    ∀ {w : List PlaneCoord} {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g →
      chartWeakDerivWord U w (fun y => f (y + v₀)) (fun y => g (y + v₀))
  | [], f, g, h => by
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
        measurePreserving_add_right volume v₀
      have hpreU : (fun y : PlaneCoord => y + v₀) ⁻¹' U = U := by ext y; exact hshift y
      have hmpU := hmp.restrict_preimage_emb (MeasurableEquiv.addRight v₀).measurableEmbedding U
      rw [hpreU] at hmpU
      exact hmpU.quasiMeasurePreserving.ae_eq_comp h
  | _ :: _, _, _, ⟨mid, hmid, hd⟩ =>
      ⟨fun y => mid (y + v₀), chartWeakDerivWord_translate hU hshift hmid,
        chartWeakDeriv_translate hU hshift hd⟩

lemma weakDerivWord_periodic_ae {U : Set PlaneCoord} (hU : IsOpen U)
    (hshift : ∀ y, y + planeDir 0 ∈ U ↔ y ∈ U)
    {w : List PlaneCoord} {f g : PlaneCoord → ℝ}
    (hper : (fun y => f (y + planeDir 0)) =ᵐ[volume.restrict U] f)
    (hw : chartWeakDerivWord U w f g) :
    (fun y => g (y + planeDir 0)) =ᵐ[volume.restrict U] g :=
  weakWordUnique_ae U hU w _ _ _ _ hper (chartWeakDerivWord_translate hU hshift hw) hw

/-! ### 2. Rectangles and seam extension for periodic jets -/

def rect (a b s₁ s₂ : ℝ) : Set PlaneCoord :=
  {y | a < y 0 ∧ y 0 < b ∧ s₁ < y 1 ∧ y 1 < s₂}

lemma isOpen_rect (a b s₁ s₂ : ℝ) : IsOpen (rect a b s₁ s₂) := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma volume_y0_eq_zero : volume {y : PlaneCoord | y 0 = 0} = 0 := by
  let L : PlaneCoord →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hset : {y : PlaneCoord | y 0 = 0} = (LinearMap.ker L : Set PlaneCoord) := by
    ext y; simp [L]
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) ?_
  intro htop
  have hmem : planeDir 0 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  have : (planeDir 0) 0 = 0 := hmem
  simp [planeDir, EuclideanSpace.single_apply] at this

lemma integrableOn_rect_mid_of_periodic {U : Set PlaneCoord} {s₁ s₂ : ℝ}
    (hsub : rect (-1 / 2) 1 s₁ s₂ ⊆ U)
    {g : PlaneCoord → ℝ}
    (hper : (fun y => g (y + planeDir 0)) =ᵐ[volume.restrict U] g)
    (hint : IntegrableOn (fun y => (g y) ^ 2) (rect 0 1 s₁ s₂) volume) :
    IntegrableOn (fun y => (g y) ^ 2) (rect (-1 / 2) (1 / 2) s₁ s₂) volume := by
  have hleft_sub_U : rect (-1 / 2) 0 s₁ s₂ ⊆ U := fun y hy =>
    hsub ⟨hy.1, by linarith [hy.2.1], hy.2.2.1, hy.2.2.2⟩
  have hright_sub : rect 0 (1 / 2) s₁ s₂ ⊆ rect 0 1 s₁ s₂ := fun y hy =>
    ⟨hy.1, by linarith [hy.2.1], hy.2.2.1, hy.2.2.2⟩
  have hshift_eq : (fun y => y + planeDir 0) ⁻¹' rect (1 / 2) 1 s₁ s₂ = rect (-1 / 2) 0 s₁ s₂ := by
    ext y
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by
      change y 0 + (planeDir 0) 0 = y 0 + 1
      simp [planeDir, EuclideanSpace.single_apply]
    have h1 : (y + planeDir 0) 1 = y 1 := by
      change y 1 + (planeDir 0) 1 = y 1
      simp [planeDir, EuclideanSpace.single_apply]
    simp only [mem_preimage, rect, mem_setOf_eq, h0, h1]
    constructor <;> intro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
  have hhalf_sub : rect (1 / 2) 1 s₁ s₂ ⊆ rect 0 1 s₁ s₂ := fun y hy =>
    ⟨by linarith [hy.1], hy.2.1, hy.2.2.1, hy.2.2.2⟩
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0) volume volume :=
    measurePreserving_add_right volume (planeDir 0)
  have hint_shift : IntegrableOn (fun y => (g (y + planeDir 0)) ^ 2) (rect (-1 / 2) 0 s₁ s₂) volume := by
    rw [← hshift_eq]
    exact (hmp.integrableOn_comp_preimage (f := fun y => (g y) ^ 2)
      (MeasurableEquiv.addRight (planeDir 0)).measurableEmbedding).mpr
      (hint.mono_set hhalf_sub)
  have hper_left : (fun y => (g (y + planeDir 0)) ^ 2) =ᵐ[volume.restrict (rect (-1 / 2) 0 s₁ s₂)]
      (fun y => (g y) ^ 2) :=
    (ae_restrict_of_ae_restrict_of_subset hleft_sub_U hper).mono fun y hy => by
      dsimp only at hy ⊢; rw [hy]
  have hint_left : IntegrableOn (fun y => (g y) ^ 2) (rect (-1 / 2) 0 s₁ s₂) volume :=
    hint_shift.congr hper_left
  have hint_right : IntegrableOn (fun y => (g y) ^ 2) (rect 0 (1 / 2) s₁ s₂) volume :=
    hint.mono_set hright_sub
  have hint_union : IntegrableOn (fun y => (g y) ^ 2)
      (rect (-1 / 2) 0 s₁ s₂ ∪ rect 0 (1 / 2) s₁ s₂) volume :=
    hint_left.union hint_right
  have hae_eq : (rect (-1 / 2) (1 / 2) s₁ s₂ : Set PlaneCoord) =ᵐ[volume]
      (rect (-1 / 2) 0 s₁ s₂ ∪ rect 0 (1 / 2) s₁ s₂ : Set PlaneCoord) := by
    have hdiff1 : rect (-1 / 2) (1 / 2) s₁ s₂ \ (rect (-1 / 2) 0 s₁ s₂ ∪ rect 0 (1 / 2) s₁ s₂) ⊆
        {y : PlaneCoord | y 0 = 0} := by
      intro y ⟨hy, hnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hy.1, hlt, hy.2.2.1, hy.2.2.2⟩)
      · exact hnot (Or.inr ⟨hgt, hy.2.1, hy.2.2.1, hy.2.2.2⟩)
    have hdiff2 : (rect (-1 / 2) 0 s₁ s₂ ∪ rect 0 (1 / 2) s₁ s₂) \ rect (-1 / 2) (1 / 2) s₁ s₂ = ∅ := by
      rw [diff_eq_empty]
      rintro y (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, h2, h3, h4⟩
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff1 volume_y0_eq_zero, by rw [hdiff2, measure_empty]⟩
  rw [IntegrableOn, Measure.restrict_congr_set hae_eq]
  exact hint_union

lemma memℒp_two_of_sq_integrableOn {R : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict R))
    (hint : IntegrableOn (fun y => (g y) ^ 2) R volume) :
    Memℒp g 2 (volume.restrict R) := by
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hlint : ∫⁻ y in R, ‖g y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ y in R, (g y) ^ 2) := by
    calc ∫⁻ y in R, ‖g y‖ₑ ^ (2 : ℝ)
        = ∫⁻ y in R, ENNReal.ofReal ((g y) ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ = ENNReal.ofReal (∫ y in R, (g y) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => sq_nonneg _)).symm
  rw [hlint]
  exact ENNReal.ofReal_lt_top

private lemma aestronglyMeasurable_rect_of_locallyIntegrableOn
    {U : Set PlaneCoord} {a b s₁ s₂ : ℝ} (hRU : rect a b s₁ s₂ ⊆ U)
    {g : PlaneCoord → ℝ} (hg : LocallyIntegrableOn g U volume) :
    AEStronglyMeasurable g (volume.restrict (rect a b s₁ s₂)) := by
  let K : ℕ → Set PlaneCoord := fun n =>
    {y | a + 1 / (n + 1 : ℝ) ≤ y 0 ∧ y 0 ≤ b - 1 / (n + 1 : ℝ) ∧
      s₁ + 1 / (n + 1 : ℝ) ≤ y 1 ∧ y 1 ≤ s₂ - 1 / (n + 1 : ℝ)}
  have hK_sub : ∀ n, K n ⊆ rect a b s₁ s₂ := by
    intro n y hy
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
  have hK_union : (⋃ n : ℕ, K n) = rect a b s₁ s₂ := by
    refine Subset.antisymm (iUnion_subset hK_sub) ?_
    intro y hy
    have hδ : 0 < min (min (y 0 - a) (b - y 0)) (min (y 1 - s₁) (s₂ - y 1)) := by
      simp only [lt_min_iff]
      exact ⟨⟨by linarith [hy.1], by linarith [hy.2.1]⟩,
        ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    rw [lt_min_iff, lt_min_iff, lt_min_iff] at hn
    exact mem_iUnion.mpr ⟨n, by linarith [hn.1.1], by linarith [hn.1.2],
      by linarith [hn.2.1], by linarith [hn.2.2]⟩
  have hK_compact : ∀ n, IsCompact (K n) := by
    intro n
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 =>
      if i = 0 then Icc (a + 1 / (n + 1 : ℝ)) (b - 1 / (n + 1 : ℝ))
      else Icc (s₁ + 1 / (n + 1 : ℝ)) (s₂ - 1 / (n + 1 : ℝ))
    have hS : IsCompact S := isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc
    have hK_eq : K n = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' S := by
      ext y
      constructor
      · intro hy
        refine ⟨EuclideanSpace.equiv (Fin 2) ℝ y, ?_, by simp⟩
        intro i _
        fin_cases i
        · simp only [S, ite_true, mem_Icc]
          exact ⟨hy.1, hy.2.1⟩
        · simp only [S, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, mem_Icc]
          exact ⟨hy.2.2.1, hy.2.2.2⟩
      · rintro ⟨x, hx, rfl⟩
        have h0 := hx 0 (mem_univ 0)
        have h1 := hx 1 (mem_univ 1)
        simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, mem_Icc] at h0 h1
        exact ⟨h0.1, h0.2, h1.1, h1.2⟩
    rw [hK_eq]
    exact hS.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hmeas_sum : AEStronglyMeasurable g (Measure.sum fun n => volume.restrict (K n)) :=
    aestronglyMeasurable_sum_measure_iff.mpr fun n =>
      ((hg.mono_set ((hK_sub n).trans hRU)).integrableOn_isCompact (hK_compact n)).aestronglyMeasurable
  refine hmeas_sum.mono_ac (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_)
  rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_zero] at h0
  rw [Measure.restrict_apply hs, ← hK_union, inter_iUnion]
  exact measure_iUnion_null fun n => by
    have := h0 n
    rwa [Measure.restrict_apply hs] at this

private lemma isChartSobolevVec_rect_of_jet {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {a b s₁ s₂ : ℝ} (hRU : rect a b s₁ s₂ ⊆ U)
    {k : ℕ} {F : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hF_meas : ∀ i, AEStronglyMeasurable (fun y => F y i) (volume.restrict U))
    (hjet : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord U (w.map planeDir) (fun y => F y i) (fun y => G w y i))
    (hRint : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      IntegrableOn (fun y => (G w y i) ^ 2) (rect a b s₁ s₂) volume) :
    IsChartSobolevVec (rect a b s₁ s₂) k 2 F := by
  intro i
  refine ⟨fun ab y => G (multiWord ab) y i, fun ab hab => ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter] at hab
  have hlen : (multiWord ab).length ≤ k := by rw [multiWord_length]; exact hab.2
  have hwdU : chartWeakDerivMulti U ab (fun y => F y i) (fun y => G (multiWord ab) y i) := by
    simpa [chartWeakDerivMulti, multiWord_map_planeDir] using hjet i (multiWord ab) hlen
  have hmeas_R : AEStronglyMeasurable (fun y => G (multiWord ab) y i)
      (volume.restrict (rect a b s₁ s₂)) := by
    by_cases hnil : multiWord ab = []
    · have hwd : (fun y => F y i) =ᵐ[volume.restrict U] (fun y => G (multiWord ab) y i) := by
        have h := hjet i (multiWord ab) hlen
        rw [hnil, List.map_nil] at h
        simpa [hnil, chartWeakDerivWord] using h
      exact ((hF_meas i).congr hwd).mono_measure (Measure.restrict_mono hRU (le_refl volume))
    · obtain ⟨d, w', hmw⟩ := List.exists_cons_of_ne_nil hnil
      have hwd := hjet i (multiWord ab) hlen
      rw [hmw, List.map_cons] at hwd
      rcases hwd with ⟨_, _, hd⟩
      have hm := aestronglyMeasurable_rect_of_locallyIntegrableOn hRU hd.2.1
      simpa [hmw] using hm
  exact ⟨chartWeakDerivWord_mono_open' hU hRU hwdU,
    memℒp_two_of_sq_integrableOn hmeas_R (hRint i _ hlen)⟩

lemma isChartSobolevVec_rects_of_periodic {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) (hshift : ∀ y, y + planeDir 0 ∈ U ↔ y ∈ U)
    {s₁ s₂ : ℝ} (hsub : rect (-1 / 2) 1 s₁ s₂ ⊆ U)
    {k : ℕ} {F : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : (fun y => F (y + planeDir 0)) =ᵐ[volume.restrict U] F)
    (hF_meas : ∀ i, AEStronglyMeasurable (fun y => F y i) (volume.restrict U))
    (hjet : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord U (w.map planeDir) (fun y => F y i) (fun y => G w y i))
    (hG_int : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      IntegrableOn (fun y => (G w y i) ^ 2) (rect 0 1 s₁ s₂) volume) :
    IsChartSobolevVec (rect 0 1 s₁ s₂) k 2 F ∧
      IsChartSobolevVec (rect (-1 / 2) (1 / 2) s₁ s₂) k 2 F := by
  have hsub0 : rect 0 1 s₁ s₂ ⊆ U := fun y hy => hsub ⟨by linarith [hy.1], hy.2.1, hy.2.2.1, hy.2.2.2⟩
  have hsubM : rect (-1 / 2) (1 / 2) s₁ s₂ ⊆ U := fun y hy => hsub ⟨hy.1, by linarith [hy.2.1], hy.2.2.1, hy.2.2.2⟩
  refine ⟨isChartSobolevVec_rect_of_jet hU hsub0 hF_meas hjet hG_int,
    isChartSobolevVec_rect_of_jet hU hsubM hF_meas hjet fun i w hw =>
      integrableOn_rect_mid_of_periodic (g := fun y => G w y i) hsub
        (weakDerivWord_periodic_ae (f := fun y => F y i) (g := fun y => G w y i) hU hshift
          (hper.mono fun y hy => congrFun hy i) (hjet i w hw))
        (hG_int i w hw)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
