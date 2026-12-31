import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
Elementary Sobolev helpers on plane domains:
1. Continuous functions that are a.e. equal on an open set are equal everywhere on it.
2. Classically `C^m` functions on an open neighborhood of compact `closure U` lie in `W^{m,p}(U)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open ImplicitAtlas.Full.EL

theorem eqOn_of_ae_eq_open {U : Set PlaneCoord} (hU : IsOpen U) {f g : PlaneCoord → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hae : f =ᵐ[volume.restrict U] g) :
    EqOn f g U := by
  intro x hx
  by_contra hne
  have hcont : ContinuousAt (fun y => f y - g y) x :=
    (hf.continuousAt (hU.mem_nhds hx)).sub (hg.continuousAt (hU.mem_nhds hx))
  obtain ⟨V, hVU, hVopen, hxV⟩ :=
    eventually_nhds_iff.mp ((hcont.eventually_ne (sub_ne_zero.mpr hne)).and (hU.mem_nhds hx))
  have hVpos : volume V ≠ 0 := hVopen.measure_ne_zero volume ⟨x, hxV⟩
  have hzero : volume ({y | f y ≠ g y} ∩ U) = 0 := by
    have h1 := (ae_restrict_iff' hU.measurableSet).mp hae
    have h2 : {y | y ∈ U → f y = g y}ᶜ = {y | f y ≠ g y} ∩ U := by ext y; simp [and_comm]
    rwa [← h2]
  have hsub : V ⊆ {y | f y ≠ g y} ∩ U := fun y hy =>
    ⟨sub_ne_zero.mp (hVU y hy).1, (hVU y hy).2⟩
  exact hVpos (measure_mono_null hsub hzero)

def iterDirDeriv : List PlaneCoord → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], f => f
  | v :: w, f => fun x => fderiv ℝ (iterDirDeriv w f) x v

theorem iterDirDeriv_contDiffOn {O : Set PlaneCoord} (hO : IsOpen O) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ m f O) :
    ∀ w : List PlaneCoord, w.length ≤ m → ContDiffOn ℝ (m - w.length : ℕ) (iterDirDeriv w f) O
  | [], _ => by simpa [iterDirDeriv] using hf
  | v :: w, hw => by
    have hw' : w.length ≤ m := le_trans (Nat.le_succ _) hw
    have ih := iterDirDeriv_contDiffOn hO hf w hw'
    have hsucc : (m - (v :: w).length) + 1 ≤ m - w.length := by
      simp only [List.length_cons] at hw ⊢; omega
    have h1 : ContDiffOn ℝ ((m - (v :: w).length : ℕ) + 1 : ℕ) (iterDirDeriv w f) O :=
      ih.of_le (by exact_mod_cast hsucc)
    exact (h1.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const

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

theorem chartWeakDeriv_of_contDiffOn {U O : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hUO : U ⊆ O) {g : PlaneCoord → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g O) (v : PlaneCoord) :
    chartWeakDeriv U v g (fun x => fderiv ℝ g x v) := by
  have hgd : ContinuousOn (fun x => fderiv ℝ g x v) O :=
    ((hg.continuousOn_fderivWithin hO.uniqueDiffOn (by norm_num)).congr fun x hx => by
      rw [fderivWithin_of_isOpen hO hx]).clm_apply continuousOn_const
  refine ⟨(hg.continuousOn.locallyIntegrableOn hO.measurableSet).mono_set hUO,
    (hgd.locallyIntegrableOn hO.measurableSet).mono_set hUO, fun φ hφ => ?_⟩
  let h : PlaneCoord → ℝ := O.indicator fun x => g x * φ x
  have hsupp : Function.support h ⊆ tsupport φ := by
    intro x hx
    rw [Function.mem_support] at hx
    dsimp only [h] at hx
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO] at hx
      exact subset_tsupport φ (right_ne_zero_of_mul hx)
    · exfalso; exact hx (indicator_of_not_mem hxO _)
  have hts : tsupport h ⊆ tsupport φ := closure_minimal hsupp (isClosed_tsupport φ)
  have hcomp : HasCompactSupport h := hφ.2.1.of_isClosed_subset (isClosed_tsupport h) hts
  have hcd : ContDiff ℝ (1 : ℕ) h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · refine ((hg.contDiffAt (hO.mem_nhds hx)).mul (hφ.1 1).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · have hxts : x ∉ tsupport φ := fun hmem => hx (hUO (hφ.2.2 hmem))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxts] with y hy
      dsimp only [h]
      by_cases hyO : y ∈ O
      · rw [indicator_of_mem hyO, image_eq_zero_of_nmem_tsupport hy, mul_zero]
      · exact indicator_of_not_mem hyO _
  have hintU : ∫ x in U, fderiv ℝ h x v = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU => by
      have h0 : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        not_mem_tsupport_iff_eventuallyEq.mp (fun hmem => hxU (hφ.2.2 (hts hmem)))
      rw [h0.fderiv_eq, fderiv_const_apply]; rfl]
    exact integral_fderiv_apply_eq_zero hcd hcomp v
  have heq : EqOn (fun x => fderiv ℝ h x v)
      (fun x => fderiv ℝ g x v * φ x + g x * fderiv ℝ φ x v) U := by
    intro x hx
    dsimp only
    have hev : h =ᶠ[𝓝 x] fun y => g y * φ y :=
      Filter.eventually_of_mem (hO.mem_nhds (hUO hx)) fun y hy => indicator_of_mem hy _
    rw [hev.fderiv_eq]
    have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.contDiffAt (hO.mem_nhds (hUO hx))).differentiableAt (by norm_num)).hasFDerivAt
    have hdφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
      ((hφ.1 1).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hdg.mul hdφ).fderiv]
    simp [mul_comm, add_comm]
  have hint1 : IntegrableOn (fun x => fderiv ℝ g x v * φ x) U volume :=
    ((integrableOn_iff_integrable_of_support_subset fun x hx =>
      subset_tsupport φ (right_ne_zero_of_mul hx)).mp
      (((hgd.mono (hφ.2.2.trans hUO)).mul (hφ.1 1).continuous.continuousOn).integrableOn_compact
        hφ.2.1)).integrableOn
  have hint2 : IntegrableOn (fun x => g x * fderiv ℝ φ x v) U volume := by
    have hφd : Continuous fun x => fderiv ℝ φ x v :=
      ((hφ.1 1).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hK : IntegrableOn (fun x => g x * fderiv ℝ φ x v) (tsupport φ) volume :=
      ((hg.continuousOn.mono (hφ.2.2.trans hUO)).mul hφd.continuousOn).integrableOn_compact hφ.2.1
    have hs : Function.support (fun x => g x * fderiv ℝ φ x v) ⊆ tsupport φ := fun x hx => by
      by_contra hxts
      have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp hxts
      have : fderiv ℝ φ x v = 0 := by rw [h0.fderiv_eq, fderiv_const_apply]; rfl
      exact hx (by simp [this])
    exact ((integrableOn_iff_integrable_of_support_subset hs).mp hK).integrableOn
  rw [setIntegral_congr_fun hU.measurableSet heq, integral_add hint1 hint2] at hintU
  linarith

theorem chartWeakDerivWord_of_contDiffOn {U O : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hUO : U ⊆ O) {m : ℕ} {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ m f O) :
    ∀ w : List PlaneCoord, w.length ≤ m → chartWeakDerivWord U w f (iterDirDeriv w f)
  | [], _ => Filter.EventuallyEq.refl _ _
  | v :: w, hw => by
    have hw' : w.length ≤ m := le_trans (Nat.le_succ _) hw
    have hle : (1 : ℕ) ≤ m - w.length := by simp only [List.length_cons] at hw; omega
    exact ⟨iterDirDeriv w f, chartWeakDerivWord_of_contDiffOn hU hO hUO hf w hw',
      chartWeakDeriv_of_contDiffOn hU hO hUO
        ((iterDirDeriv_contDiffOn hO hf w hw').of_le (by exact_mod_cast hle)) v⟩

theorem isChartSobolev_of_contDiffOn {U O : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hK : IsCompact (closure U)) (hUO : closure U ⊆ O) {m : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ m f O) :
    IsChartSobolev U m p f := by
  refine ⟨fun ab => iterDirDeriv (chartDirectionWord ab) f, fun ab hab => ?_⟩
  have hlen : (chartDirectionWord ab).length ≤ m := by
    simp only [chartDirectionWord, List.length_append, List.length_replicate]
    exact (Finset.mem_filter.mp hab).2
  refine ⟨chartWeakDerivWord_of_contDiffOn hU hO (subset_closure.trans hUO) hf _ hlen, ?_⟩
  have hcont : ContinuousOn (iterDirDeriv (chartDirectionWord ab) f) (closure U) :=
    (iterDirDeriv_contDiffOn hO hf _ hlen).continuousOn.mono hUO
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top⟩
  exact Memℒp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable hU.measurableSet) C
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx => hC x (subset_closure hx))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
