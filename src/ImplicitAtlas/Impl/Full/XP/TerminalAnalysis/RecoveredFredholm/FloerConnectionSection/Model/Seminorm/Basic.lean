import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra

/-!
# `alongNorm` on periodic sections along a Floer cylinder

On the set of periodic sections which are locally `W^{m,2}` in every patch and have a tail of
finite weighted norm on both ends, `FloerNormChoice.alongNorm` is a seminorm, and convergence of
the norms at a geometric rate gives almost everywhere convergence.

Pardon, arXiv:1309.2370v6, C.1.6 and C.4.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm

/-! ### Weak derivative words without integrability of the highest order -/

theorem integrableOn_mul_test {U : Set PlaneCoord} (hU : IsOpen U) {f ψ : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : Continuous ψ) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ x, x ∉ K → ψ x = 0) :
    IntegrableOn (fun x => f x * ψ x) U volume := by
  have h1 : IntegrableOn (fun x => f x * ψ x) K volume :=
    (hf.integrableOn_compact_subset hKU hK).mul_continuousOn hψ.continuousOn hK
  exact h1.of_forall_diff_eq_zero hU.measurableSet (fun x hx => by rw [h0 x hx.2, mul_zero])

theorem weakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g f' g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) (h' : chartWeakDeriv U v f' g') :
    chartWeakDeriv U v (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdc : Continuous fun x => (fderiv ℝ φ x) v :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ x, x ∉ tsupport φ → (fderiv ℝ φ x) v = 0 := by
    intro x hx
    have : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hx (support_fderiv_subset ℝ hne)
    rw [this]
    rfl
  have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have i1 := integrableOn_mul_test hU h.1 hdc hφ.2.1 hφ.2.2 hd0
  have i2 := integrableOn_mul_test hU h'.1 hdc hφ.2.1 hφ.2.2 hd0
  have i3 := integrableOn_mul_test hU h.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i4 := integrableOn_mul_test hU h'.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  simp only [add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, h.2.2 φ hφ, h'.2.2 φ hφ, neg_add]

theorem weakDeriv_smul {U : Set PlaneCoord} {v : PlaneCoord} {f g : PlaneCoord → ℝ} (c : ℝ)
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * g x) := by
  have hs : ∀ {F : PlaneCoord → ℝ}, LocallyIntegrableOn F U volume →
      LocallyIntegrableOn (fun x => c * F x) U volume := by
    intro F hF x hx
    obtain ⟨s, hs, hi⟩ := hF x hx
    exact ⟨s, hs, hi.const_mul c⟩
  refine ⟨hs h.1, hs h.2.1, fun φ hφ => ?_⟩
  simp only [mul_assoc]
  rw [integral_mul_left, integral_mul_left, h.2.2 φ hφ, mul_neg]

theorem weakDeriv_zero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) :=
  ⟨(locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U,
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U, fun φ _ => by simp⟩

theorem word_add {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    {f g f' g' : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g)
    (h' : chartWeakDerivWord U w f' g') :
    chartWeakDerivWord U w (fun x => f x + f' x) (fun x => g x + g' x) := by
  induction w generalizing g g' with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    change f' =ᵐ[volume.restrict U] g' at h'
    exact h.add h'
  | cons v w ih =>
    obtain ⟨a, ha, da⟩ := h
    obtain ⟨a', ha', da'⟩ := h'
    exact ⟨_, ih ha ha', weakDeriv_add hU da da'⟩

theorem word_smul {U : Set PlaneCoord} (w : List PlaneCoord) (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord U w (fun x => c * f x) (fun x => c * g x) := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact h.fun_comp (fun t => c * t)
  | cons v w ih =>
    obtain ⟨a, ha, da⟩ := h
    exact ⟨_, ih ha, weakDeriv_smul c da⟩

theorem word_zero {U : Set PlaneCoord} (w : List PlaneCoord) {f : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] fun _ => 0) : chartWeakDerivWord U w f (fun _ => 0) := by
  induction w with
  | nil => exact h
  | cons v w ih => exact ⟨_, ih, weakDeriv_zero U v⟩

/-! ### Null sets and symmetries of the plane -/

theorem isOpen_endStrip' (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

theorem ae_ne_line (N : ℝ) : ∀ᵐ y : PlaneCoord, y 1 ≠ N := by
  set K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap with hK
  have hne : K ≠ ⊤ := by
    intro h
    have hm : planeDir 1 ∈ K := h ▸ Submodule.mem_top
    have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hm
    simp [planeDir] at h1
  have h0 : volume (K : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume K hne
  rw [ae_iff]
  have he : {y : PlaneCoord | ¬ y 1 ≠ N} =
      (fun y => y + (-N) • planeDir 1) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    have hk : y + (-N) • planeDir 1 ∈ K ↔ y 1 - N = 0 := by
      show (y + (-N) • planeDir 1 : PlaneCoord) 1 = 0 ↔ y 1 - N = 0
      simp [planeDir, sub_eq_add_neg]
    rw [Set.mem_preimage, SetLike.mem_coe, hk, Set.mem_setOf_eq, not_not, sub_eq_zero]
  rw [he, measure_preimage_add_right]
  exact h0

theorem restrict_endPeriod_le (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.restrict_mono_ae ?_
  filter_upwards [ae_ne_line N] with y hy
  intro h
  exact lt_of_le_of_ne h.2.2 (Ne.symm hy)

theorem ae_shift {P : PlaneCoord → Prop} (v : PlaneCoord) (h : ∀ᵐ y : PlaneCoord, P y) :
    ∀ᵐ y : PlaneCoord, P (y + v) :=
  (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h

/-- The reflection `s ↦ -s` as a linear isometry. -/
def flipS : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  (reflection (ℝ ∙ (planeDir 1 : PlaneCoord))).trans (LinearIsometryEquiv.neg ℝ)

theorem flipS_eq (y : PlaneCoord) : flipS y = reflectAt false y := by
  have hn : ‖(planeDir 1 : PlaneCoord)‖ = 1 := by
    simp [planeDir, EuclideanSpace.norm_single]
  have hi : inner (planeDir 1 : PlaneCoord) y = (y 1 : ℝ) := by
    simp [planeDir, EuclideanSpace.inner_single_left]
  unfold flipS reflectAt
  rw [LinearIsometryEquiv.trans_apply, reflection_singleton_apply, hn, hi]
  simp only [Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.coe_neg]
  norm_num
  module

theorem reflectAt_apply_one (y : PlaneCoord) : reflectAt false y 1 = -(y 1) := by
  simp [reflectAt, planeDir]
  ring

theorem reflectAt_reflectAt (b : Bool) (y : PlaneCoord) : reflectAt b (reflectAt b y) = y := by
  cases b
  · have h := reflectAt_apply_one y
    simp only [reflectAt, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [h]
    module
  · simp [reflectAt]

theorem ae_reflect (b : Bool) {P : PlaneCoord → Prop} (h : ∀ᵐ y : PlaneCoord, P y) :
    ∀ᵐ y : PlaneCoord, P (reflectAt b y) := by
  cases b
  · have h' := flipS.measurePreserving.quasiMeasurePreserving.ae h
    filter_upwards [h'] with y hy
    rwa [flipS_eq] at hy
  · simpa [reflectAt] using h

/-! ### Square integrals -/

theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_nnnorm two_ne_zero ENNReal.two_ne_top]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rfl

theorem ae_tendsto_zero_of_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (u : ℕ → α → E) (hm : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu : ∀ n, eLpNorm (u n) 2 μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0) := by
  have hsq : ∀ n, ∫⁻ x, (‖u n x‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    intro n
    rw [← eLpNorm_two_sq]
    refine (pow_le_pow_left' (hu n) 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hmeas : ∀ n, AEMeasurable (fun x => (‖u n x‖₊ : ℝ≥0∞) ^ 2) μ :=
    fun n => (hm n).ennnorm.pow_const 2
  have hsum : ∫⁻ x, ∑' n, (‖u n x‖₊ : ℝ≥0∞) ^ 2 ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have hs : Summable fun n : ℕ => (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsq)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hmeas) hsum] with x hx
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h1 := h0.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have h2 : Tendsto (fun n => (‖u n x‖₊ : ℝ≥0∞)) atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : Tendsto (fun n => ‖u n x‖₊) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => (‖u n x‖₊ : ℝ≥0∞)) atTop (𝓝 ((0 : NNReal) : ℝ≥0∞)) := by
      simpa using h2
    exact ENNReal.tendsto_coe.1 h4
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simpa using NNReal.tendsto_coe.2 h3

/-! ### Weighted tail jets -/

section Tail

variable {n k : ℕ} {δ N : ℝ}

/-- The weighted jet as a vector valued function. -/
def jetVec (k : ℕ) (δ : ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin n × {ab // ab ∈ chartMultiIndices k}) :=
  (WithLp.equiv 2 _).symm fun idx => G idx.1 idx.2.1 y * Real.exp (δ * y 1)

@[simp] theorem jetVec_apply (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord)
    (idx : Fin n × {ab // ab ∈ chartMultiIndices k}) :
    jetVec k δ G y idx = G idx.1 idx.2.1 y * Real.exp (δ * y 1) := rfl

/-- The weighted norm of a jet. -/
def jetQ (k : ℕ) (δ N : ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) : ℝ≥0∞ :=
  eLpNorm (jetVec k δ G) 2 (volume.restrict (endPeriod N))

theorem jetVec_aesm {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) :
    AEStronglyMeasurable (jetVec k δ G) (volume.restrict (endPeriod N)) := by
  have e : jetVec k δ G = fun y => ∑ idx : Fin n × {ab // ab ∈ chartMultiIndices k},
      (G idx.1 idx.2.1 y * Real.exp (δ * y 1)) • EuclideanSpace.single idx (1 : ℝ) := by
    funext y
    ext j
    have hp : ∀ v : EuclideanSpace ℝ (Fin n × {ab // ab ∈ chartMultiIndices k}),
        v j = EuclideanSpace.proj (𝕜 := ℝ) j v := fun _ => rfl
    rw [jetVec_apply, hp (∑ idx : Fin n × {ab // ab ∈ chartMultiIndices k},
      (G idx.1 idx.2.1 y * Real.exp (δ * y 1)) • EuclideanSpace.single idx (1 : ℝ)), map_sum]
    rw [Finset.sum_eq_single j]
    · rw [ContinuousLinearMap.map_smul, ← hp, EuclideanSpace.single_apply, if_pos rfl,
        smul_eq_mul, mul_one]
    · intro i _ hi
      rw [ContinuousLinearMap.map_smul, ← hp, EuclideanSpace.single_apply, if_neg (Ne.symm hi),
        smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [e]
  refine Finset.aestronglyMeasurable_sum _ fun idx _ => ?_
  have h1 := (hG idx.1 idx.2.1 idx.2.2).2.2.mono_measure (restrict_endPeriod_le N)
  have h2 : Continuous fun y : PlaneCoord => Real.exp (δ * y 1) :=
    Real.continuous_exp.comp
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact (h1.mul h2.aestronglyMeasurable).smul_const _

theorem floerTailJetPow_eq {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) : floerTailJetPow k δ N G = jetQ k δ N G ^ 2 := by
  unfold jetQ
  rw [eLpNorm_two_sq]
  have hpt : ∀ y : PlaneCoord, ((‖jetVec k δ G y‖₊ : ℝ≥0∞)) ^ 2 =
      ∑ idx : Fin n × {ab // ab ∈ chartMultiIndices k},
        ENNReal.ofReal ((G idx.1 idx.2.1 y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro y
    have h1 : (‖jetVec k δ G y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖jetVec k δ G y‖ :=
      (ofReal_norm_eq_coe_nnnorm _).symm
    rw [h1, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun idx _ => congrArg _ ?_
    rw [Real.norm_eq_abs, sq_abs, jetVec_apply, mul_pow, sq (Real.exp (δ * y 1)),
      ← Real.exp_add]
    ring_nf
  simp only [hpt]
  have hm : ∀ idx ∈ (Finset.univ : Finset (Fin n × {ab // ab ∈ chartMultiIndices k})),
      AEMeasurable (fun y => ENNReal.ofReal ((G idx.1 idx.2.1 y) ^ 2 * Real.exp (2 * δ * y 1)))
        (volume.restrict (endPeriod N)) := by
    intro idx _
    have h1 := ((hG idx.1 idx.2.1 idx.2.2).2.2.mono_measure
      (restrict_endPeriod_le N)).aemeasurable
    have h2 : Continuous fun y : PlaneCoord => Real.exp (2 * δ * y 1) :=
      Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    exact ((h1.pow_const 2).mul h2.aemeasurable).ennreal_ofReal
  rw [lintegral_finset_sum' _ hm, Fintype.sum_prod_type]
  unfold floerTailJetPow
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_coe_sort (chartMultiIndices k)
    (fun ab => ∫⁻ y in endPeriod N,
      ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))).symm

theorem jet_add {f f' : PlaneCoord → Fin n → ℝ} {G G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (h : FloerTailJet k N f G) (h' : FloerTailJet k N f' G') :
    FloerTailJet k N (fun y => f y + f' y) (fun i ab y => G i ab y + G' i ab y) := by
  intro i ab hab
  obtain ⟨h1, h2, h3⟩ := h i ab hab
  obtain ⟨h1', h2', h3'⟩ := h' i ab hab
  exact ⟨word_add (isOpen_endStrip' N) _ h1 h1', h2.add h2', h3.add h3'⟩

theorem jet_smul (a : ℝ) {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (h : FloerTailJet k N f G) :
    FloerTailJet k N (fun y => a • f y) (fun i ab y => a * G i ab y) := by
  intro i ab hab
  obtain ⟨h1, h2, h3⟩ := h i ab hab
  exact ⟨word_smul _ a h1, fun y => congrArg (a * ·) (h2 y), h3.const_mul a⟩

theorem jet_zero {f : PlaneCoord → Fin n → ℝ}
    (h : ∀ᵐ y ∂(volume.restrict (endStrip N)), f y = 0) :
    FloerTailJet k N f (fun _ _ _ => 0) := by
  intro i ab _
  refine ⟨word_zero _ ?_, fun _ => rfl, aestronglyMeasurable_const⟩
  filter_upwards [h] with y hy
  rw [hy]
  rfl

theorem jetQ_add_le {f f' : PlaneCoord → Fin n → ℝ} {G G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (h : FloerTailJet k N f G) (h' : FloerTailJet k N f' G') :
    jetQ k δ N (fun i ab y => G i ab y + G' i ab y) ≤ jetQ k δ N G + jetQ k δ N G' := by
  have e : jetVec k δ (fun i ab y => G i ab y + G' i ab y) =
      jetVec k δ G + jetVec k δ G' := by
    funext y
    ext idx
    show (G idx.1 idx.2.1 y + G' idx.1 idx.2.1 y) * Real.exp (δ * y 1) =
      G idx.1 idx.2.1 y * Real.exp (δ * y 1) + G' idx.1 idx.2.1 y * Real.exp (δ * y 1)
    ring
  unfold jetQ
  rw [e]
  exact eLpNorm_add_le (jetVec_aesm h) (jetVec_aesm h') one_le_two

theorem jetQ_smul (a : ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    jetQ k δ N (fun i ab y => a * G i ab y) = (‖a‖₊ : ℝ≥0∞) * jetQ k δ N G := by
  have e : jetVec k δ (fun i ab y => a * G i ab y) = a • jetVec k δ G := by
    funext y
    ext idx
    show a * G idx.1 idx.2.1 y * Real.exp (δ * y 1) =
      a * (G idx.1 idx.2.1 y * Real.exp (δ * y 1))
    ring
  unfold jetQ
  rw [e]
  exact eLpNorm_const_smul a _ _ _

theorem jetQ_zero : jetQ k δ N (fun (_ : Fin n) _ _ => (0 : ℝ)) = 0 := by
  have e : jetVec k δ (fun (_ : Fin n) _ _ => (0 : ℝ)) = 0 := by
    funext y
    ext idx
    show (0 : ℝ) * Real.exp (δ * y 1) = 0
    rw [zero_mul]
  unfold jetQ
  rw [e]
  exact eLpNorm_zero

theorem jetQ_unique {f : PlaneCoord → Fin n → ℝ} {G G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (h : FloerTailJet k N f G) (h' : FloerTailJet k N f G') :
    jetQ k δ N G = jetQ k δ N G' := by
  have hae : ∀ᵐ y ∂(volume.restrict (endStrip N)),
      ∀ idx : Fin n × {ab // ab ∈ chartMultiIndices k},
        G idx.1 idx.2.1 y = G' idx.1 idx.2.1 y := by
    rw [ae_all_iff]
    intro idx
    exact weakWordUnique_ae _ (isOpen_endStrip' N) _ _ _ _ _ (EventuallyEq.refl _ _)
      (h idx.1 idx.2.1 idx.2.2).1 (h' idx.1 idx.2.1 idx.2.2).1
  refine eLpNorm_congr_ae ?_
  filter_upwards [hae.filter_mono (ae_mono (restrict_endPeriod_le N))] with y hy
  ext idx
  simp only [jetVec_apply, hy idx]

theorem floerTailNorm_eq {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) : floerTailNorm k δ N f = (jetQ k δ N G).toReal := by
  have hinf : (⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet k N f G'),
      floerTailJetPow k δ N G') = floerTailJetPow k δ N G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun G' hG' => le_of_eq ?_)
    rw [floerTailJetPow_eq hG, floerTailJetPow_eq hG', jetQ_unique hG hG']
  unfold floerTailNorm
  rw [hinf, floerTailJetPow_eq hG, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem isFloerTail_iff_jetQ {f : PlaneCoord → Fin n → ℝ} :
    IsFloerTail k δ N f ↔ ∃ G, FloerTailJet k N f G ∧ jetQ k δ N G < ⊤ := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, ?_⟩
    rw [floerTailJetPow_eq hG] at h
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, sq, ENNReal.top_mul_top] at h
    exact lt_irrefl _ h
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, ?_⟩
    rw [floerTailJetPow_eq hG]
    exact ENNReal.pow_lt_top h 2

end Tail

/-! ### The seminorm -/

section Along

variable {X : FloerCylinderInput}

theorem expr_add (P : FloerPatch X) (f g : FloerAlong X) (y : PlaneCoord) :
    P.expr (f + g) y = P.expr f y + P.expr g y := by
  unfold FloerPatch.expr
  exact (congrArg P.frame (ContinuousLinearMap.map_add _ _ _)).trans (map_add P.frame _ _)

theorem expr_smul (P : FloerPatch X) (a : ℝ) (f : FloerAlong X) (y : PlaneCoord) :
    P.expr (a • f) y = a • P.expr f y := by
  unfold FloerPatch.expr
  exact (congrArg P.frame (ContinuousLinearMap.map_smul _ _ _)).trans (map_smul P.frame _ _)

theorem expr_zero (P : FloerPatch X) (f : FloerAlong X) (y : PlaneCoord) (h : f y = 0) :
    P.expr f y = 0 := by
  unfold FloerPatch.expr
  rw [h]
  exact (congrArg P.frame (ContinuousLinearMap.map_zero _)).trans (map_zero P.frame)

theorem tubeExpr_add (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) (f g : FloerAlong X) :
    X.tubeExpr b A (f + g) = fun y => X.tubeExpr b A f y + X.tubeExpr b A g y := by
  funext y
  unfold FloerCylinderInput.tubeExpr
  exact ContinuousLinearMap.map_add _ _ _

theorem tubeExpr_smul (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) (a : ℝ)
    (f : FloerAlong X) : X.tubeExpr b A (a • f) = fun y => a • X.tubeExpr b A f y := by
  funext y
  unfold FloerCylinderInput.tubeExpr
  exact ContinuousLinearMap.map_smul _ _ _

theorem tubeExpr_zero (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) (f : FloerAlong X)
    (y : PlaneCoord) (h : f (reflectAt b y) = 0) : X.tubeExpr b A f y = 0 := by
  unfold FloerCylinderInput.tubeExpr
  rw [h]
  exact ContinuousLinearMap.map_zero _

/-- The patch coordinates determine the value of a section. -/
theorem patch_recover (P : FloerPatch X) {y : PlaneCoord} (hy : y ∈ P.region) :
    ∃ M : X.target.E →L[ℝ] X.target.E, ∀ f : FloerAlong X,
      f y = M (P.frame.symm (P.expr f y)) := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set z := X.liftMap y with hz
  have hzs : z ∈ (extChartAt X.target.I P.base).source := P.inPatch (subset_closure hy)
  have hzt : extChartAt X.target.I P.base z ∈ (extChartAt X.target.I P.base).target :=
    (extChartAt X.target.I P.base).map_source hzs
  have d1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base) z :=
    (contMDiffAt_extChartAt' (I := X.target.I) (n := ∞)
      (by rwa [extChartAt_source] at hzs)).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I
      (extChartAt X.target.I P.base).symm (extChartAt X.target.I P.base z) :=
    ((contMDiffOn_extChartAt_symm (I := X.target.I) (n := ∞) P.base).contMDiffAt
      ((isOpen_extChartAt_target P.base).mem_nhds hzt)).mdifferentiableAt (by simp)
  have hinv : (extChartAt X.target.I P.base).symm (extChartAt X.target.I P.base z) = z :=
    (extChartAt X.target.I P.base).left_inv hzs
  have hc := d2.hasMFDerivAt.comp z d1.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : X.target.M → X.target.M)) (by
    filter_upwards [(isOpen_extChartAt_source (I := X.target.I) P.base).mem_nhds hzs] with w hw
    exact ((extChartAt X.target.I P.base).left_inv hw).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := X.target.I) (x := z))
  refine ⟨mfderiv 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I P.base).symm
    (extChartAt X.target.I P.base z), fun f => ?_⟩
  unfold FloerPatch.expr
  rw [P.frame.symm_apply_apply]
  exact (DFunLike.congr_fun huniq (f y)).symm

/-- The tube coordinates determine the value of a section. -/
theorem tube_recover (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) {y : PlaneCoord}
    (hy : X.map.outward b y ∈ A.image (y 0 : FloerTime)) :
    ∃ M : (Fin A.n → ℝ) →L[ℝ] X.target.E, ∀ f : FloerAlong X,
      f (reflectAt b y) = M (X.tubeExpr b A f y) := by
  letI := X.target.σ.manifold
  set s : ℝ := y 0 with hs
  set t : FloerTime := (s : FloerTime) with ht
  set z := X.map.outward b y with hz
  have hIo : IsOpen (A.image t) := by
    have h : Continuous fun w : X.target.M => ((s, w) : ℝ × X.target.M) :=
      continuous_const.prod_mk continuous_id
    exact A.openImage.preimage h
  have hDo : IsOpen (A.dom t) := by
    have h : Continuous fun w : Fin A.n → ℝ => ((s, w) : ℝ × (Fin A.n → ℝ)) :=
      continuous_const.prod_mk continuous_id
    exact A.openDom.preimage h
  have hlog := (A.exp_log t z hy).1
  have d1 : MDifferentiableAt X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) z := by
    have h1 : ContMDiffOn X.target.I (𝓘(ℝ, ℝ).prod X.target.I) ∞
        (fun w : X.target.M => (s, w)) (A.image t) :=
      (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
    have h2 := A.smoothLog.comp h1 (fun w hw => hw)
    exact (h2.contMDiffAt (hIo.mem_nhds hy)).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp t) (A.log t z) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
        (fun w : Fin A.n → ℝ => (s, w)) (A.dom t) :=
      (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
    have h2 := A.smoothExp.comp h1 (fun w hw => hw)
    exact (h2.contMDiffAt (hDo.mem_nhds hlog)).mdifferentiableAt (by simp)
  have hc := d2.hasMFDerivAt.comp z d1.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : X.target.M → X.target.M)) (by
    filter_upwards [hIo.mem_nhds hy] with w hw
    exact ((A.exp_log t w hw).2).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := X.target.I) (x := z))
  refine ⟨mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp t) (A.log t z), fun f => ?_⟩
  unfold FloerCylinderInput.tubeExpr
  exact (DFunLike.congr_fun huniq (f (reflectAt b y))).symm

end Along

/-- `alongNorm` is a seminorm on the periodic sections with local Sobolev regularity and finite
weighted tails, definite up to null sets in the summable sense. -/
theorem alongSeminorm :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ),
      let S : Set (FloerAlong x.raw) := {f | IsPeriodicAE f ∧ x.raw.IsLocalSobolev m f ∧
        ∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)}
      (∀ f : FloerAlong x.raw, (∀ᵐ y : PlaneCoord, f y = 0) →
        f ∈ S ∧ c.alongNorm m x.raw.δ f = 0) ∧
      (∀ f ∈ S, ∀ g ∈ S, f + g ∈ S ∧
        c.alongNorm m x.raw.δ (f + g) ≤ c.alongNorm m x.raw.δ f + c.alongNorm m x.raw.δ g) ∧
      (∀ (a : ℝ), ∀ f ∈ S, a • f ∈ S ∧
        c.alongNorm m x.raw.δ (a • f) = |a| * c.alongNorm m x.raw.δ f) ∧
      (∀ f : ℕ → FloerAlong x.raw, (∀ n, f n ∈ S) →
        (∀ n, c.alongNorm m x.raw.δ (f n) ≤ (1 / 2 : ℝ) ^ n) →
        ∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)) := by
  intro x c m S
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  set δ := x.raw.δ with hδ
  refine ⟨?zero, ?add, ?smul, ?conv⟩
  case zero =>
    intro f hf
    have hper : IsPeriodicAE f := by
      filter_upwards [hf, ae_shift (planeDir 0) hf] with y h0 h1
      rw [h0, h1]
    have hexpr : ∀ (P : FloerPatch x.raw) (i : Fin P.dim),
        (fun y => P.expr f y i) =ᵐ[volume.restrict P.region] fun _ => 0 := by
      intro P i
      filter_upwards [ae_restrict_of_ae hf] with y hy
      rw [expr_zero P f y hy]
      rfl
    have hloc : x.raw.IsLocalSobolev m f := fun P i =>
      ⟨_, (hasChartWeakJet_congr (hexpr P i).symm _).mp (zeroJet P.region m 2)⟩
    have htail : ∀ b, FloerTailJet m c.cut (x.raw.tubeExpr b (c.tube b) f) (fun _ _ _ => 0) := by
      intro b
      refine jet_zero (ae_restrict_of_ae ?_)
      filter_upwards [ae_reflect b hf] with y hy
      exact tubeExpr_zero b (c.tube b) f y hy
    have htailS : ∀ b, IsFloerTail m δ c.cut (x.raw.tubeExpr b (c.tube b) f) := fun b =>
      isFloerTail_iff_jetQ.2 ⟨_, htail b, by rw [jetQ_zero]; exact ENNReal.zero_lt_top⟩
    refine ⟨⟨hper, hloc, htailS⟩, ?_⟩
    unfold FloerNormChoice.alongNorm chartSobolevNormVec
    have h1 : ∀ j, ∑ i, chartSobolevNorm (c.patch j).region m 2
        (fun y => (c.patch j).expr f y i) = 0 := by
      intro j
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [chartSobolevNorm_congr_ae (hexpr (c.patch j) i)]
      exact chartNorm_zero _ (c.patch j).isOpen_region m 2 h2
    have h3 : ∀ b, floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) f) = 0 := by
      intro b
      rw [floerTailNorm_eq (htail b), jetQ_zero]
      rfl
    simp only [h1, h3, Finset.sum_const_zero, add_zero]
  case add =>
    intro f hf g hg
    have hper : IsPeriodicAE (f + g) := by
      filter_upwards [hf.1, hg.1] with y h1 h3
      simp only [Pi.add_apply, h1, h3]
    have hexpr : ∀ (P : FloerPatch x.raw) (i : Fin P.dim),
        (fun y => P.expr (f + g) y i) = fun y => P.expr f y i + P.expr g y i := by
      intro P i
      funext y
      rw [expr_add]
      rfl
    have hloc : x.raw.IsLocalSobolev m (f + g) := by
      intro P i
      obtain ⟨F, hF⟩ := hf.2.1 P i
      obtain ⟨G, hG⟩ := hg.2.1 P i
      rw [hexpr P i]
      exact ⟨_, addJet P.region P.isOpen_region m 2 h2 _ _ F G hF hG⟩
    have htail : ∀ b, IsFloerTail m δ c.cut (x.raw.tubeExpr b (c.tube b) (f + g)) ∧
        floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) (f + g)) ≤
          floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) f) +
          floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) g) := by
      intro b
      obtain ⟨G, hG, hGf⟩ := isFloerTail_iff_jetQ.1 (hf.2.2 b)
      obtain ⟨H, hH, hHf⟩ := isFloerTail_iff_jetQ.1 (hg.2.2 b)
      have hsum := jet_add hG hH
      rw [← tubeExpr_add] at hsum
      have hle := jetQ_add_le (δ := δ) hG hH
      refine ⟨isFloerTail_iff_jetQ.2 ⟨_, hsum,
        hle.trans_lt (ENNReal.add_lt_top.2 ⟨hGf, hHf⟩)⟩, ?_⟩
      rw [floerTailNorm_eq hsum, floerTailNorm_eq hG, floerTailNorm_eq hH]
      exact ENNReal.toReal_le_add hle hGf.ne hHf.ne
    refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
    have hN : (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (f + g))) ≤
        (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f)) +
        ∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold chartSobolevNormVec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hexpr (c.patch j) i]
      exact chartNorm_add_le _ (c.patch j).isOpen_region m 2 h2 _ _
        (hf.2.1 (c.patch j) i) (hg.2.1 (c.patch j) i)
    have hT : (∑ b : Bool, floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) (f + g))) ≤
        (∑ b : Bool, floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) f)) +
        ∑ b : Bool, floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) g) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => (htail b).2
    unfold FloerNormChoice.alongNorm
    linarith
  case smul =>
    intro a f hf
    have hper : IsPeriodicAE (a • f) := by
      filter_upwards [hf.1] with y h1
      simp only [Pi.smul_apply, h1]
    have hexpr : ∀ (P : FloerPatch x.raw) (i : Fin P.dim),
        (fun y => P.expr (a • f) y i) = fun y => a * P.expr f y i := by
      intro P i
      funext y
      rw [expr_smul]
      rfl
    have hloc : x.raw.IsLocalSobolev m (a • f) := by
      intro P i
      obtain ⟨F, hF⟩ := hf.2.1 P i
      rw [hexpr P i]
      exact ⟨_, smulJet P.region m 2 a _ F hF⟩
    have htail : ∀ b, IsFloerTail m δ c.cut (x.raw.tubeExpr b (c.tube b) (a • f)) ∧
        floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) (a • f)) =
          |a| * floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) f) := by
      intro b
      obtain ⟨G, hG, hGf⟩ := isFloerTail_iff_jetQ.1 (hf.2.2 b)
      have hs := jet_smul a hG
      rw [← tubeExpr_smul] at hs
      refine ⟨isFloerTail_iff_jetQ.2 ⟨_, hs, by
        rw [jetQ_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hGf⟩, ?_⟩
      rw [floerTailNorm_eq hs, floerTailNorm_eq hG, jetQ_smul, ENNReal.toReal_mul,
        ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
    refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
    have hN : (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (a • f))) =
        |a| * ∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold chartSobolevNormVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hexpr (c.patch j) i]
      exact chartNorm_smul _ (c.patch j).isOpen_region m 2 h2 a _ (hf.2.1 (c.patch j) i)
    unfold FloerNormChoice.alongNorm
    rw [hN, mul_add]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (htail b).2
  case conv =>
    intro f hf hn
    set P : PlaneCoord → Prop := fun y => Tendsto (fun n => f n y) atTop (𝓝 0) with hP
    have hnonneg : ∀ (n : ℕ) (j : Fin c.m),
        0 ≤ chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (f n)) :=
      fun n j => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have htnonneg : ∀ (n : ℕ) (b : Bool),
        0 ≤ floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) (f n)) :=
      fun n b => ENNReal.toReal_nonneg
    have hpatch : ∀ j, ∀ᵐ y : PlaneCoord, y ∈ (c.patch j).region → P y := by
      intro j
      set Q := c.patch j with hQ
      have hcomp : ∀ i : Fin Q.dim, ∀ᵐ y ∂(volume.restrict Q.region),
          Tendsto (fun n => Q.expr (f n) y i) atTop (𝓝 0) := by
        intro i
        have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
        choose G hG using fun n => (hf n).2.1 Q i
        have he : ∀ n, (fun y => Q.expr (f n) y i) =ᵐ[volume.restrict Q.region] G n (0, 0) :=
          fun n => (hG n (0, 0) h00).1
        have hb : ∀ n, eLpNorm (G n (0, 0)) 2 (volume.restrict Q.region) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          intro n
          have hle : chartSobolevNorm Q.region m 2 (fun y => Q.expr (f n) y i) ≤
              (1 / 2 : ℝ) ^ n := by
            refine le_trans ?_ (hn n)
            refine le_trans (Finset.single_le_sum
              (f := fun i => chartSobolevNorm Q.region m 2 fun y => Q.expr (f n) y i)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)) ?_
            refine le_trans (Finset.single_le_sum
              (f := fun j => chartSobolevNormVec (c.patch j).region m 2
                ((c.patch j).expr (f n)))
              (fun j _ => hnonneg n j) (Finset.mem_univ j)) ?_
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => htnonneg n b)
          have hb := (jetNormBounds Q.region Q.isOpen_region m 2 h2 (G n)
            fun ab hab => (hG n ab hab).2).1 (0, 0) h00
          have hjet : chartSobolevNorm Q.region m 2 (fun y => Q.expr (f n) y i) =
              (chartJetNormPow Q.region m 2 (G n) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
            unfold chartSobolevNorm chartSobolevENorm
            rw [weakJetNormAgreement_ae Q.region Q.isOpen_region m 2 _ (G n) (hG n)]
          rw [← hjet] at hb
          exact (ENNReal.le_ofReal_iff_toReal_le (hG n (0, 0) h00).2.eLpNorm_ne_top
            (by positivity)).2 (hb.trans hle)
        have ht := ae_tendsto_zero_of_eLpNorm (volume.restrict Q.region) (fun n => G n (0, 0))
          (fun n => (hG n (0, 0) h00).2.aestronglyMeasurable) hb
        filter_upwards [ht, ae_all_iff.2 he] with y hy hey
        exact hy.congr fun n => (hey n).symm
      have hall : ∀ᵐ y ∂(volume.restrict Q.region), P y := by
        filter_upwards [ae_all_iff.2 hcomp, ae_restrict_mem Q.isOpen_region.measurableSet]
          with y hy hmem
        obtain ⟨M, hM⟩ := patch_recover Q hmem
        have h1 : Tendsto (fun n => Q.expr (f n) y) atTop (𝓝 0) := tendsto_pi_nhds.2 hy
        have h3 := (M.continuous.comp Q.frame.symm.continuous).tendsto
          (0 : Fin Q.dim → ℝ)
        rw [Function.comp_apply, map_zero, map_zero] at h3
        exact (h3.comp h1).congr fun n => (hM (f n)).symm
      exact (ae_restrict_iff' Q.isOpen_region.measurableSet).1 hall
    have htail : ∀ b : Bool, ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut → P (reflectAt b y) := by
      intro b
      set A := c.tube b with hA
      have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
      choose G hG hGf using fun n => isFloerTail_iff_jetQ.1 ((hf n).2.2 b)
      have hb : ∀ n, jetQ m δ c.cut (G n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        intro n
        refine (ENNReal.le_ofReal_iff_toReal_le (hGf n).ne (by positivity)).2 ?_
        rw [← floerTailNorm_eq (hG n)]
        refine le_trans ?_ (hn n)
        refine le_trans (Finset.single_le_sum
          (f := fun b => floerTailNorm m δ c.cut (x.raw.tubeExpr b (c.tube b) (f n)))
          (fun b _ => htnonneg n b) (Finset.mem_univ b)) ?_
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hnonneg n j)
      have hvec := ae_tendsto_zero_of_eLpNorm (volume.restrict (endPeriod c.cut))
        (fun n => jetVec m δ (G n)) (fun n => jetVec_aesm (hG n)) hb
      have hper : ∀ᵐ y : PlaneCoord, y ∈ endPeriod c.cut →
          ∀ i, Tendsto (fun n => G n i (0, 0) y) atTop (𝓝 0) := by
        have hmeas : MeasurableSet (endPeriod c.cut) := by
          have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
          have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
          exact (measurableSet_le measurable_const h0).inter
            ((measurableSet_lt h0 measurable_const).inter
              (measurableSet_le measurable_const h1))
        refine (ae_restrict_iff' hmeas).1 ?_
        filter_upwards [hvec] with y hy
        intro i
        have hc : Continuous fun v : EuclideanSpace ℝ
            (Fin A.n × {ab // ab ∈ chartMultiIndices m}) => v (i, ⟨(0, 0), h00⟩) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin A.n × {ab // ab ∈ chartMultiIndices m})
            (i, ⟨(0, 0), h00⟩)).continuous
        have h1 := (hc.tendsto 0).comp hy
        have h3 := h1.mul_const (Real.exp (-(δ * y 1)))
        simp only [PiLp.zero_apply, zero_mul] at h3
        refine h3.congr fun n => ?_
        show G n i (0, 0) y * Real.exp (δ * y 1) * Real.exp (-(δ * y 1)) = G n i (0, 0) y
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hshift : ∀ᵐ y : PlaneCoord, ∀ k : ℤ,
          y + (k : ℝ) • planeDir 0 ∈ endPeriod c.cut →
          ∀ i, Tendsto (fun n => G n i (0, 0) (y + (k : ℝ) • planeDir 0)) atTop (𝓝 0) :=
        ae_all_iff.2 fun k => ae_shift ((k : ℝ) • planeDir 0) hper
      have hval : ∀ᵐ y : PlaneCoord, y ∈ endStrip c.cut →
          ∀ n i, x.raw.tubeExpr b A (f n) y i = G n i (0, 0) y := by
        refine (ae_restrict_iff' (isOpen_endStrip' c.cut).measurableSet).1 ?_
        refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
        exact (hG n i (0, 0) h00).1
      filter_upwards [hshift, hval] with y hs hv hy
      set k : ℤ := -⌊y 0⌋ with hk
      set w := y + (k : ℝ) • planeDir 0 with hw
      have hw0 : w 0 = Int.fract (y 0) := by
        simp [hw, hk, planeDir, Int.fract, sub_eq_add_neg]
      have hw1 : w 1 = y 1 := by simp [hw, planeDir]
      have hmem : w ∈ endPeriod c.cut :=
        ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ Int.fract_lt_one _, hw1 ▸ le_of_lt hy⟩
      have hG0 := hs k hmem
      have hGy : ∀ n i, G n i (0, 0) w = G n i (0, 0) y := by
        intro n i
        have hp := (hG n i (0, 0) h00).2.1.zsmul k
        have := hp y
        rwa [← Int.cast_smul_eq_zsmul ℝ] at this
      have htube : Tendsto (fun n => x.raw.tubeExpr b A (f n) y) atTop (𝓝 0) := by
        refine tendsto_pi_nhds.2 fun i => ?_
        refine (hG0 i).congr fun n => ?_
        rw [hGy n i, hv hy n i]
      obtain ⟨M, hM⟩ := tube_recover (X := x.raw) b A (c.inTube b y (le_of_lt hy))
      have h3 := M.continuous.tendsto (0 : Fin A.n → ℝ)
      rw [map_zero] at h3
      exact (h3.comp htube).congr fun n => (hM (f n)).symm
    have hpos : ∀ᵐ y : PlaneCoord, c.cut < y 1 → P y := by
      filter_upwards [htail true] with y hy h
      simpa [reflectAt] using hy h
    have hneg : ∀ᵐ y : PlaneCoord, y 1 < -c.cut → P y := by
      filter_upwards [ae_reflect false (htail false)] with y hy h
      have h1 : reflectAt false y ∈ endStrip c.cut := by
        show c.cut < reflectAt false y 1
        rw [reflectAt_apply_one]
        linarith
      have := hy h1
      rwa [reflectAt_reflectAt] at this
    have hperiod : ∀ᵐ y : PlaneCoord, ∀ (k : ℤ) (n : ℕ),
        f n (y + (k : ℝ) • planeDir 0) = f n y := by
      have h1 : ∀ᵐ y : PlaneCoord, ∀ n, f n (y + planeDir 0) = f n y :=
        ae_all_iff.2 fun n => (hf n).1
      refine ae_all_iff.2 fun k => ?_
      induction k using Int.induction_on with
      | hz => exact Eventually.of_forall fun y n => by simp
      | hp k ih =>
        filter_upwards [ih, ae_shift (((k : ℤ) : ℝ) • planeDir 0) h1] with y h3 h4
        intro n
        have e : y + (((k : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
            y + ((k : ℤ) : ℝ) • planeDir 0 + planeDir 0 := by
          push_cast
          module
        rw [e, h4 n, h3 n]
      | hn k ih =>
        filter_upwards [ih, ae_shift ((((-(k : ℤ) - 1 : ℤ)) : ℝ) • planeDir 0) h1] with y h3 h4
        intro n
        have e : y + (((-(k : ℤ) - 1 : ℤ)) : ℝ) • planeDir 0 + planeDir 0 =
            y + ((-(k : ℤ) : ℤ) : ℝ) • planeDir 0 := by
          push_cast
          module
        rw [← h4 n, e, h3 n]
    have hcompact : ∀ᵐ y : PlaneCoord, |y 1| ≤ c.cut → P y := by
      have hU : ∀ᵐ y : PlaneCoord, y ∈ ⋃ j, (c.patch j).region → P y := by
        filter_upwards [ae_all_iff.2 hpatch] with y hy h
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
        exact hy j hj
      have hshift : ∀ᵐ y : PlaneCoord, ∀ k : ℤ,
          y + (k : ℝ) • planeDir 0 ∈ ⋃ j, (c.patch j).region → P (y + (k : ℝ) • planeDir 0) :=
        ae_all_iff.2 fun k => ae_shift ((k : ℝ) • planeDir 0) hU
      filter_upwards [hshift, hperiod] with y hs hp hy
      set k : ℤ := -⌊y 0⌋ with hk
      set w := y + (k : ℝ) • planeDir 0 with hw
      have hw0 : w 0 = Int.fract (y 0) := by
        simp [hw, hk, planeDir, Int.fract, sub_eq_add_neg]
      have hw1 : w 1 = y 1 := by simp [hw, planeDir]
      have hmem : w ∈ ⋃ j, (c.patch j).region :=
        c.covers ⟨hw0 ▸ Int.fract_nonneg _, hw0 ▸ (Int.fract_lt_one _).le, hw1 ▸ hy⟩
      have h1 : P w := hs k hmem
      exact h1.congr fun n => hp k n
    filter_upwards [hpos, hneg, hcompact] with y h1 h3 h4
    by_cases hy1 : c.cut < y 1
    · exact h1 hy1
    by_cases hy2 : y 1 < -c.cut
    · exact h3 hy2
    exact h4 (abs_le.2 ⟨not_lt.1 hy2, not_lt.1 hy1⟩)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm

end
