import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Pardon, arXiv:1309.2370, Appendix B.4 (with Remark C.4.2 and B.1.6): the chain rule for first
order weak derivatives under a smooth coordinate change,
`∂_v (f ∘ Φ) = ∑ i, (DΦ v)_i (∂_i f) ∘ Φ`.
After the change of variables `x = Ψ y` this follows from the product rule with a smooth
multiplier and the Piola identity `∑ i, ∂_i (|det DΨ| (DΦ(Ψ y) v)_i) = 0`, which is checked
distributionally. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

private theorem plane_decomp (w : PlaneCoord) : w = ∑ i : Fin 2, w i • planeDir i := by
  ext j
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]

private theorem clm_decomp (L : PlaneCoord →L[ℝ] ℝ) (w : PlaneCoord) :
    L w = ∑ i : Fin 2, w i * L (planeDir i) := by
  conv_lhs => rw [plane_decomp w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, smul_eq_mul]

private theorem det_plane (L : PlaneCoord →L[ℝ] PlaneCoord) :
    LinearMap.det (L : PlaneCoord →ₗ[ℝ] PlaneCoord) =
      L (planeDir 0) 0 * L (planeDir 1) 1 - L (planeDir 1) 0 * L (planeDir 0) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDir]

private theorem integrableOn_mul_test {U : Set PlaneCoord} {h w : PlaneCoord → ℝ}
    (hh : LocallyIntegrableOn h U volume) (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) : IntegrableOn (fun x => h x * w x) U volume := by
  have hK : IntegrableOn h (tsupport w) volume := hh.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => h x * w x) (tsupport w) volume :=
    hK.mul_continuousOn hw.continuousOn hc
  have hsupp : Function.support (fun x => h x * w x) ⊆ tsupport w := fun x hx =>
    subset_tsupport w (right_ne_zero_of_mul hx)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp h2).integrableOn

private theorem locallyIntegrableOn_continuous_mul {U : Set PlaneCoord} (hU : IsOpen U)
    {a f : PlaneCoord → ℝ} (ha : ContinuousOn a U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => a x * f x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (hf.integrableOn_compact_subset hK hKc).continuousOn_mul (ha.mono hK) hKc

private theorem locallyIntegrableOn_of_memLp {W : Set PlaneCoord} (hW : IsOpen W)
    {h : PlaneCoord → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hh : Memℒp h p (volume.restrict W)) :
    LocallyIntegrableOn h W volume := by
  refine (locallyIntegrableOn_iff hW.isLocallyClosed).mpr fun K hK hKc => ?_
  have := (hh.locallyIntegrable hp).integrableOn_isCompact hKc
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset hK] at this

private theorem fderiv_apply_of_nmem {χ : PlaneCoord → ℝ} {x : PlaneCoord}
    (h : x ∉ tsupport χ) (w : PlaneCoord) : fderiv ℝ χ x w = 0 := by
  have h0 : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp h
  rw [h0.fderiv_eq, fderiv_const_apply]
  rfl

private theorem integral_fderiv_apply_eq_zero {χ : PlaneCoord → ℝ} (hχ : ContDiff ℝ (1 : ℕ) χ)
    (hc : HasCompactSupport χ) (w : PlaneCoord) : ∫ x, fderiv ℝ χ x w = 0 := by
  have hd : Continuous fun x => fderiv ℝ χ x w :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : PlaneCoord => (1 : ℝ)) (g := χ) (v := w) ?_ ?_ ?_
    (differentiable_const 1) (hχ.differentiable (by norm_num))
  · simpa using h
  · simp
  · simpa using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ w)
  · simpa using hχ.continuous.integrable_of_hasCompactSupport hc

private theorem setIntegral_fderiv_test {T : Set PlaneCoord} {χ : PlaneCoord → ℝ}
    (hχ : IsChartTestFunction T χ) (w : PlaneCoord) : ∫ x in T, fderiv ℝ χ x w = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => fderiv_apply_of_nmem (fun h => hx (hχ.2.2 h)) w]
  exact integral_fderiv_apply_eq_zero (hχ.1 1) hχ.2.1 w

/-- Pull a test function back along a smooth map with a continuous inverse, extended by zero. -/
private theorem test_comp {O T D : Set PlaneCoord} (hO : IsOpen O)
    {F G : PlaneCoord → PlaneCoord} (hF : ∀ r : ℕ, ContDiffOn ℝ r F O)
    (hG : ContinuousOn G T) (hmap : MapsTo G T D) (hDO : D ⊆ O) (hinv : ∀ x ∈ O, G (F x) = x)
    {χ : PlaneCoord → ℝ} (hχ : IsChartTestFunction T χ) :
    IsChartTestFunction D (O.indicator fun x => χ (F x)) := by
  set K := G '' tsupport χ with hKdef
  have hK : IsCompact K := IsCompact.image_of_continuousOn hχ.2.1 (hG.mono hχ.2.2)
  have hKD : K ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    exact hmap (hχ.2.2 hy)
  have h0 : ∀ x ∈ O, x ∉ K → χ (F x) = 0 := by
    intro x hx hxK
    by_contra h
    exact hxK ⟨F x, subset_tsupport χ h, hinv x hx⟩
  have hsupp : Function.support (O.indicator fun x => χ (F x)) ⊆ K := by
    intro x hx
    by_contra hxK
    by_cases hxO : x ∈ O
    · exact hx (by rw [indicator_of_mem hxO]; exact h0 x hxO hxK)
    · exact hx (indicator_of_not_mem hxO _)
  have hts : tsupport (O.indicator fun x => χ (F x)) ⊆ K := closure_minimal hsupp hK.isClosed
  refine ⟨fun m => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKD⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · refine (((hχ.1 m).comp_contDiffOn (hF m)).contDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · have hxK : x ∉ K := fun h => hx (hDO (hKD h))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hyO : y ∈ O
    · rw [indicator_of_mem hyO]
      exact h0 y hyO hy
    · exact indicator_of_not_mem hyO _

private theorem chartWeakDeriv_subset {U T : Set PlaneCoord} (hTU : T ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv T v f g := by
  obtain ⟨hf, hg, hid⟩ := h
  refine ⟨hf.mono_set hTU, hg.mono_set hTU, fun φ hφ => ?_⟩
  have key := hid φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hTU⟩
  have z1 : ∀ x, x ∉ T → f x * fderiv ℝ φ x v = 0 := fun x hx => by
    rw [fderiv_apply_of_nmem (fun h => hx (hφ.2.2 h)), mul_zero]
  have z2 : ∀ x, x ∉ T → g x * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => z1 x fun h => hx (hTU h)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => z2 x fun h => hx (hTU h))] at key

/-- The distributional chain rule under a smooth change of coordinates. -/
theorem weakPullback :
    ∀ U V : Set PlaneCoord, IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      HasSmoothChartInverse U Φ →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∀ V' : Set PlaneCoord, IsOpen V' → IsChartRelCompact V' V →
      Set.MapsTo Φ (closure W) V' →
      ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ (f : PlaneCoord → ℝ) (g : Fin 2 → PlaneCoord → ℝ),
        Memℒp f p (volume.restrict V') →
        (∀ i, chartWeakDeriv V' (planeDir i) f (g i) ∧
          Memℒp (g i) p (volume.restrict V')) →
        ∀ v : PlaneCoord,
          chartWeakDeriv W v (fun x => f (Φ x))
            (fun x => ∑ i : Fin 2, ((fderiv ℝ Φ x) v) i * g i (Φ x)) := by
  intro U V hU hV Φ hΦ hmaps hinv W hW hWU V' hV' hV'V hm p hp f g hf hg v
  obtain ⟨C, -, hpull⟩ :=
    pullbackLpBound U V hU hV Φ hΦ hmaps hinv W hW hWU V' hV' hV'V hm p hp
  have hp1 : (1 : ℝ≥0∞) ≤ p := hp.1.le
  obtain ⟨hO, Ψ, hΨ, hleft⟩ := hinv
  set O := Φ '' U with hOdef
  have hWsub : W ⊆ U := subset_closure.trans hWU.2
  have hΨU : MapsTo Ψ O U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hleft hx]
    exact hx
  have hright : ∀ y ∈ O, Φ (Ψ y) = y := by
    rintro y ⟨x, hx, rfl⟩
    rw [hleft hx]
  have hΦd : ∀ x ∈ U, DifferentiableAt ℝ Φ x := fun x hx =>
    ((hΦ 1).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hΨd : ∀ y ∈ O, DifferentiableAt ℝ Ψ y := fun y hy =>
    ((hΨ 1).contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  have hchain : ∀ y ∈ O, ∀ w, fderiv ℝ Ψ y (fderiv ℝ Φ (Ψ y) w) = w := by
    intro y hy w
    have a : HasFDerivAt Ψ (fderiv ℝ Ψ y) (Φ (Ψ y)) := by
      rw [hright y hy]
      exact (hΨd y hy).hasFDerivAt
    have h1 := a.comp (Ψ y) (hΦd _ (hΨU hy)).hasFDerivAt
    have h2 : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ PlaneCoord) (Ψ y) := by
      refine (hasFDerivAt_id (Ψ y)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds (hΨU hy)] with x hx using hleft hx
    exact congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L w) (h1.unique h2)
  -- the Jacobian of the inverse
  set d : PlaneCoord → ℝ := fun y =>
    fderiv ℝ Ψ y (planeDir 0) 0 * fderiv ℝ Ψ y (planeDir 1) 1 -
      fderiv ℝ Ψ y (planeDir 1) 0 * fderiv ℝ Ψ y (planeDir 0) 1 with hddef
  have hdet : ∀ y, (fderiv ℝ Ψ y).det = d y := fun y => det_plane _
  have hfdΨ : ∀ r : ℕ, ContDiffOn ℝ r (fderiv ℝ Ψ) O := fun r =>
    (hΨ (r + 1)).fderiv_of_isOpen hO (by exact_mod_cast le_rfl)
  have hfdΦ : ∀ r : ℕ, ContDiffOn ℝ r (fderiv ℝ Φ) U := fun r =>
    (hΦ (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
  have hentry : ∀ (r : ℕ) (i j : Fin 2),
      ContDiffOn ℝ r (fun y => fderiv ℝ Ψ y (planeDir i) j) O := fun r i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
      ((hfdΨ r).clm_apply contDiffOn_const)
  have hd : ∀ r : ℕ, ContDiffOn ℝ r d O := fun r =>
    ((hentry r 0 0).mul (hentry r 1 1)).sub ((hentry r 1 0).mul (hentry r 0 1))
  have hd0 : ∀ y ∈ O, d y ≠ 0 := by
    intro y hy h
    have e : (fderiv ℝ Ψ y).comp (fderiv ℝ Φ (Ψ y)) = ContinuousLinearMap.id ℝ PlaneCoord :=
      ContinuousLinearMap.ext fun w => hchain y hy w
    have := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord =>
      LinearMap.det (L : PlaneCoord →ₗ[ℝ] PlaneCoord)) e
    simp only [ContinuousLinearMap.coe_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
      LinearMap.det_id] at this
    rw [show LinearMap.det (fderiv ℝ Ψ y : PlaneCoord →ₗ[ℝ] PlaneCoord) = d y from det_plane _,
      h, zero_mul] at this
    exact zero_ne_one this
  have hJ : ∀ r : ℕ, ContDiffOn ℝ r (fun y => |d y|) O := fun r y hy =>
    (((hd r).contDiffAt (hO.mem_nhds hy)).abs (hd0 y hy)).contDiffWithinAt
  -- change of variables
  have hcov : ∀ T : Set PlaneCoord, IsOpen T → T ⊆ U → ∀ F : PlaneCoord → ℝ,
      (∫ x in T, F x) = ∫ y in O ∩ Ψ ⁻¹' T, |d y| * F (Ψ y) := by
    intro T hT hTU F
    have hopen : IsOpen (O ∩ Ψ ⁻¹' T) := (hΨ 0).continuousOn.isOpen_inter_preimage hO hT
    have himg : Ψ '' (O ∩ Ψ ⁻¹' T) = T := by
      ext x
      constructor
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩
        exact hy
      · intro hx
        refine ⟨Φ x, ⟨mem_image_of_mem Φ (hTU hx), ?_⟩, hleft (hTU hx)⟩
        rw [mem_preimage, hleft (hTU hx)]
        exact hx
    have hinj : InjOn Ψ (O ∩ Ψ ⁻¹' T) := fun a ha b hb e => by
      rw [← hright a ha.1, ← hright b hb.1, e]
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hopen.measurableSet
      (fun y hy => (hΨd y hy.1).hasFDerivAt.hasFDerivWithinAt) hinj F]
    simp only [hdet, smul_eq_mul]
  -- the multipliers and the Piola identity
  set a : Fin 2 → PlaneCoord → ℝ := fun i y => |d y| * (fderiv ℝ Φ (Ψ y) v) i with hadef
  have ha : ∀ (i : Fin 2) (r : ℕ), ContDiffOn ℝ r (a i) O := fun i r =>
    (hJ r).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (((hfdΦ r).comp (hΨ r) hΨU).clm_apply contDiffOn_const))
  have hda : ∀ i : Fin 2, ContinuousOn (fun y => fderiv ℝ (a i) y (planeDir i)) O := fun i =>
    ((ha i 2).continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  have hpiola : ∀ y ∈ O, ∑ i : Fin 2, fderiv ℝ (a i) y (planeDir i) = 0 := by
    have hcont : ContinuousOn (fun y => ∑ i : Fin 2, fderiv ℝ (a i) y (planeDir i)) O :=
      continuousOn_finset_sum _ fun i _ => hda i
    have hae : ∀ᵐ y ∂(volume : Measure PlaneCoord), y ∈ O →
        (∑ i : Fin 2, fderiv ℝ (a i) y (planeDir i)) = 0 := by
      refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hcont.locallyIntegrableOn hO.measurableSet) ?_
      intro χ hχ hχc hχs
      have hT : IsChartTestFunction O χ :=
        ⟨fun m => hχ.of_le (by exact_mod_cast le_top), hχc, hχs⟩
      have hχ1 : ContDiff ℝ (1 : ℕ) χ := hT.1 1
      have hdχ : ∀ w : PlaneCoord, Continuous fun x => fderiv ℝ χ x w := fun w =>
        (hχ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hdχs : ∀ w : PlaneCoord, tsupport (fun x => fderiv ℝ χ x w) ⊆ O := fun w =>
        (closure_minimal (fun x hx => by_contra fun h => Function.mem_support.1 hx (fderiv_apply_of_nmem h w))
          (isClosed_tsupport χ)).trans hχs
      have e0 : ∫ x, χ x • (∑ i : Fin 2, fderiv ℝ (a i) x (planeDir i))
          = ∫ x in O, ∑ i : Fin 2, fderiv ℝ (a i) x (planeDir i) * χ x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O)]
        · exact setIntegral_congr_fun hO.measurableSet fun x _ => by
            simp only [smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · intro x hx
          rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hχs h)), zero_smul]
      have I1 : ∀ i : Fin 2, IntegrableOn
          (fun x => fderiv ℝ (a i) x (planeDir i) * χ x) O volume := fun i =>
        integrableOn_mul_test ((hda i).locallyIntegrableOn hO.measurableSet) hχ1.continuous
          hχc hχs
      have I2 : ∀ i : Fin 2, IntegrableOn
          (fun x => a i x * fderiv ℝ χ x (planeDir i)) O volume := fun i =>
        integrableOn_mul_test ((ha i 0).continuousOn.locallyIntegrableOn hO.measurableSet)
          (hdχ _) (hχc.fderiv_apply ℝ _) (hdχs _)
      have hibp : ∀ i : Fin 2, (∫ x in O, fderiv ℝ (a i) x (planeDir i) * χ x)
          = -∫ x in O, a i x * fderiv ℝ χ x (planeDir i) := by
        intro i
        have hone : chartWeakDeriv O (planeDir i) (fun _ => (1 : ℝ)) (fun _ => 0) := by
          refine ⟨continuousOn_const.locallyIntegrableOn hO.measurableSet,
            continuousOn_const.locallyIntegrableOn hO.measurableSet, fun φ hφ => ?_⟩
          simp only [one_mul, zero_mul, integral_zero, neg_zero]
          exact setIntegral_fderiv_test hφ _
        have h := (weakMultiplier O hO (planeDir i) (a i) (fun _ => 1) (fun _ => 0)
          (ha i) hone).2.2 χ hT
        simp only [mul_one, mul_zero, zero_add, one_mul] at h
        rw [h, neg_neg]
      have hF : IsChartTestFunction U (U.indicator fun x => χ (Φ x)) :=
        test_comp hU hΦ (hΨ 0).continuousOn hΨU Subset.rfl (fun x hx => hleft hx) hT
      have hzero : (∫ x in O, ∑ i : Fin 2, a i x * fderiv ℝ χ x (planeDir i)) = 0 := by
        have e1 : (∫ x in O, ∑ i : Fin 2, a i x * fderiv ℝ χ x (planeDir i))
            = ∫ y in O ∩ Ψ ⁻¹' U, |d y| * fderiv ℝ χ (Φ (Ψ y)) (fderiv ℝ Φ (Ψ y) v) := by
          rw [inter_eq_left.2 (show O ⊆ Ψ ⁻¹' U from hΨU)]
          refine setIntegral_congr_fun hO.measurableSet fun y hy => ?_
          simp only [hright y hy]
          rw [clm_decomp (fderiv ℝ χ y) (fderiv ℝ Φ (Ψ y) v), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [hadef]; ring
        rw [e1, ← hcov U hU Subset.rfl (fun x => fderiv ℝ χ (Φ x) (fderiv ℝ Φ x v))]
        have e2 : (∫ x in U, fderiv ℝ χ (Φ x) (fderiv ℝ Φ x v))
            = ∫ x in U, fderiv ℝ (U.indicator fun x => χ (Φ x)) x v := by
          refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
          have h1 : (U.indicator fun x => χ (Φ x)) =ᶠ[𝓝 x] (χ ∘ Φ) := by
            filter_upwards [hU.mem_nhds hx] with z hz
            exact indicator_of_mem hz _
          simp only [h1.fderiv_eq,
            fderiv_comp x (hχ1.differentiable (by norm_num) _) (hΦd x hx),
            ContinuousLinearMap.comp_apply]
        rw [e2]
        exact setIntegral_fderiv_test hF v
      rw [e0, integral_finset_sum _ (fun i _ => I1 i),
        Finset.sum_congr rfl (fun i _ => hibp i), Finset.sum_neg_distrib,
        ← integral_finset_sum _ (fun i _ => I2 i), hzero, neg_zero]
    intro y hy
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure PlaneCoord))
      (g := fun _ => (0 : ℝ)) ?_ hO hcont continuousOn_const hy
    exact (ae_restrict_iff' hO.measurableSet).2 hae
  -- the weak derivative on `W`
  have hfW := (hpull f hf).1
  have hgW : ∀ i, Memℒp (fun x => g i (Φ x)) p (volume.restrict W) := fun i =>
    (hpull (g i) (hg i).2).1
  have hc : ∀ i : Fin 2, ContinuousOn (fun x => (fderiv ℝ Φ x v) i) W := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (((hfdΦ 0).continuousOn.mono hWsub).clm_apply continuousOn_const)
  refine ⟨locallyIntegrableOn_of_memLp hW hp1 hfW, ?_, fun φ hφ => ?_⟩
  · have h : ∀ i : Fin 2,
        LocallyIntegrableOn (fun x => (fderiv ℝ Φ x v) i * g i (Φ x)) W volume := fun i =>
      locallyIntegrableOn_continuous_mul hW (hc i) (locallyIntegrableOn_of_memLp hW hp1 (hgW i))
    simp only [Fin.sum_univ_two]
    exact (h 0).add (h 1)
  set Ω := O ∩ Ψ ⁻¹' W with hΩdef
  have hΩ : IsOpen Ω := (hΨ 0).continuousOn.isOpen_inter_preimage hO hW
  have hΩO : Ω ⊆ O := inter_subset_left
  have hΩV : Ω ⊆ V' := by
    intro y hy
    rw [← hright y hy.1]
    exact hm (subset_closure hy.2)
  set ψ := O.indicator fun y => φ (Ψ y) with hψdef
  have hψ : IsChartTestFunction Ω ψ := by
    refine test_comp hO hΨ ((hΦ 0).continuousOn.mono hWsub) (fun x hx => ?_) hΩO hright hφ
    refine ⟨mem_image_of_mem Φ (hWsub hx), ?_⟩
    rw [mem_preimage, hleft (hWsub hx)]
    exact hx
  have hψ1 : ContDiff ℝ (1 : ℕ) ψ := hψ.1 1
  have hdψ : ∀ w : PlaneCoord, Continuous fun x => fderiv ℝ ψ x w := fun w =>
    (hψ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψs : ∀ w : PlaneCoord, tsupport (fun x => fderiv ℝ ψ x w) ⊆ Ω := fun w =>
    (closure_minimal (fun x hx => by_contra fun h => Function.mem_support.1 hx (fderiv_apply_of_nmem h w))
      (isClosed_tsupport ψ)).trans hψ.2.2
  have hmul : ∀ i : Fin 2, chartWeakDeriv Ω (planeDir i) (fun y => a i y * f y)
      (fun y => a i y * g i y + f y * fderiv ℝ (a i) y (planeDir i)) := fun i =>
    weakMultiplier Ω hΩ (planeDir i) (a i) f (g i) (fun r => (ha i r).mono hΩO)
      (chartWeakDeriv_subset hΩV (hg i).1)
  have I1 : ∀ i : Fin 2, IntegrableOn
      (fun y => (a i y * f y) * fderiv ℝ ψ y (planeDir i)) Ω volume := fun i =>
    integrableOn_mul_test (hmul i).1 (hdψ _) (hψ.2.1.fderiv_apply ℝ _) (hdψs _)
  have I2 : ∀ i : Fin 2, IntegrableOn
      (fun y => (a i y * g i y + f y * fderiv ℝ (a i) y (planeDir i)) * ψ y) Ω volume := fun i =>
    integrableOn_mul_test (hmul i).2.1 hψ1.continuous hψ.2.1 hψ.2.2
  have eL : (∫ x in W, f (Φ x) * fderiv ℝ φ x v)
      = ∫ y in Ω, ∑ i : Fin 2, (a i y * f y) * fderiv ℝ ψ y (planeDir i) := by
    rw [hcov W hW hWsub]
    refine setIntegral_congr_fun hΩ.measurableSet fun y hy => ?_
    have h1 : ψ =ᶠ[𝓝 y] (φ ∘ Ψ) := by
      filter_upwards [hO.mem_nhds hy.1] with z hz
      exact indicator_of_mem hz _
    have h2 : fderiv ℝ ψ y (fderiv ℝ Φ (Ψ y) v) = fderiv ℝ φ (Ψ y) v := by
      rw [h1.fderiv_eq, fderiv_comp y ((hφ.1 1).differentiable (by norm_num) _) (hΨd y hy.1),
        ContinuousLinearMap.comp_apply, hchain y hy.1]
    simp only [hright y hy.1]
    rw [← h2, clm_decomp (fderiv ℝ ψ y) (fderiv ℝ Φ (Ψ y) v), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hadef]; ring
  have eR : (∫ x in W, (∑ i : Fin 2, (fderiv ℝ Φ x v) i * g i (Φ x)) * φ x)
      = ∫ y in Ω, ∑ i : Fin 2,
          (a i y * g i y + f y * fderiv ℝ (a i) y (planeDir i)) * ψ y := by
    rw [hcov W hW hWsub]
    refine setIntegral_congr_fun hΩ.measurableSet fun y hy => ?_
    have h1 : ψ y = φ (Ψ y) := indicator_of_mem hy.1 _
    have h2 : (∑ i : Fin 2, f y * fderiv ℝ (a i) y (planeDir i) * ψ y) = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hpiola y hy.1, mul_zero, zero_mul]
    simp only [hright y hy.1, add_mul]
    rw [Finset.sum_add_distrib, h2, add_zero, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hadef, h1]; ring
  show (∫ x in W, f (Φ x) * fderiv ℝ φ x v)
      = -∫ x in W, (∑ i : Fin 2, (fderiv ℝ Φ x v) i * g i (Φ x)) * φ x
  rw [eL, eR, integral_finset_sum _ (fun i _ => I1 i), integral_finset_sum _ (fun i _ => I2 i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hmul i).2.2 ψ hψ

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
