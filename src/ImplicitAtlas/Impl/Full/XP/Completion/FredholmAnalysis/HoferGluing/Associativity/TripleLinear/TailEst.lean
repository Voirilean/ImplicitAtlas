import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Helpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds

/-!
# Weighted Sobolev tail estimates for smooth multipliers, reflections, and truncations

Provides clean, self-contained `floerTailNorm` bounds on `PlaneCoord → Fin n → ℝ`:
1. Smooth axial multiplier `ψ(y 1)` on `FloerTailJet` and `floerTailNorm`.
2. Smooth `1`-periodic time multiplier `a(y 0)` and matrix multiplier `A(y 0)` on `FloerTailJet`
   and `floerTailNorm`.
3. Reflected-and-shifted cutoff `y ↦ ψ (y 1) • f !₂[y 0, 2 * g - y 1]` with exponential decay
   factor `Real.exp (2 * δ * (v - g))` when `supp ψ ⊆ [u, v]` and `N < u`, `N < 2 * g - v`.
4. Tail truncation decay: for fixed `f` with `IsFloerTail k δ N f`, the tail norm of
   `y ↦ ψ (y 1) • f y` with `supp ψ ⊆ [u, v]` tends to `0` as `u → ∞`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
  (floerTailNorm_le_jet floerTailNorm_nonneg')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ContDiff ENNReal

section WeakHelpers

private theorem mem_multiIndices_iff' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem locallyIntegrableOn_continuous_mul' {U : Set PlaneCoord}
    {a f : PlaneCoord → ℝ} (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x :=
    (ha.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith : ‖a x‖ < ‖a x‖ + 1)))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 := by
    have : ∀ᵐ y ∂volume.restrict t, ‖a y‖ ≤ ‖a x‖ + 1 :=
      (ae_restrict_mem hmeas).mono fun y hy => hy
    exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl) this
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem measurableSet_endPeriod (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)

private theorem volume_slice_eq_zero (N : ℝ) : volume {y : PlaneCoord | y 1 = N} = 0 := by
  let K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hKne : K ≠ ⊤ := by
    intro h
    have hmem : planeDir 1 ∈ K := by rw [h]; trivial
    change (planeDir 1) 1 = 0 at hmem
    simp [planeDir] at hmem
  have hK0 : volume (K : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume K hKne
  have hpre : {y : PlaneCoord | y 1 = N} = (fun y : PlaneCoord => y + !₂[0, -N]) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    change y 1 = N ↔ (y + !₂[0, -N]) 1 = 0
    have h1 : (y + !₂[0, -N]) 1 = y 1 + (-N) := rfl
    rw [h1]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet (K : Set PlaneCoord) := by
    have heq : (K : Set PlaneCoord) = (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' {0} := by
      ext y; rfl
    rw [heq]
    exact isClosed_singleton.measurableSet.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  rw [hpre, (measurePreserving_add_right volume !₂[0, -N]).measure_preimage hmeas.nullMeasurableSet, hK0]

private theorem restrict_endPeriod_le_endStrip (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hdiff : endPeriod N \ endStrip N ⊆ {y : PlaneCoord | y 1 = N} := by
    intro y ⟨hy1, hy2⟩
    change ¬ N < y 1 at hy2
    exact le_antisymm (not_lt.mp hy2) hy1.2.2
  have hmeas0 : volume (s ∩ (endPeriod N \ endStrip N)) = 0 :=
    measure_mono_null (Set.inter_subset_right.trans hdiff) (volume_slice_eq_zero N)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ (s ∩ (endPeriod N \ endStrip N))) :=
        measure_mono fun y ⟨hys, hyp⟩ => by
          by_cases hst : y ∈ endStrip N
          · exact Or.inl ⟨hys, hst⟩
          · exact Or.inr ⟨hys, hyp, hst⟩
    _ ≤ volume (s ∩ endStrip N) + volume (s ∩ (endPeriod N \ endStrip N)) :=
        measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [hmeas0, add_zero]

private theorem contDiff_iteratedDeriv_infty {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r ψ) := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using hψ
  | succ r ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    have h1 : ContDiff ℝ ((n : ℕ∞) + 1) (iteratedDeriv r ψ) := by
      simpa only [Nat.cast_succ] using contDiff_infty.mp ih (n + 1)
    exact (contDiff_succ_iff_deriv.mp h1).2.2

private theorem iteratedDeriv_zero_fun (r : ℕ) (s : ℝ) : iteratedDeriv r (0 : ℝ → ℝ) s = 0 := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv r (0 : ℝ → ℝ) = fun _ => 0 := funext ih
    rw [h, deriv_const]

private theorem periodic_iteratedDeriv {a : ℝ → ℝ} (hper : Function.Periodic a 1) (r : ℕ) :
    Function.Periodic (iteratedDeriv r a) 1 := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using hper
  | succ r ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hcomp : (fun s => iteratedDeriv r a (s + 1)) = iteratedDeriv r a := funext ih
    have hd : deriv (fun s => iteratedDeriv r a (s + 1)) t = deriv (iteratedDeriv r a) (t + 1) :=
      deriv_comp_add_const (iteratedDeriv r a) 1 t
    rw [← hd, hcomp]

private theorem setIntegral_eq_of_compl_zero {S T : Set PlaneCoord}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) {g : PlaneCoord → ℝ}
    (h0 : ∀ y ∈ T, y ∉ S → g y = 0) :
    (∫ y in T, g y) = ∫ y in S, g y := by
  rw [← integral_indicator hT, ← integral_indicator hS]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hyS : y ∈ S
  · rw [Set.indicator_of_mem hyS, Set.indicator_of_mem (hST hyS)]
  · rw [Set.indicator_of_not_mem hyS]
    by_cases hyT : y ∈ T
    · rw [Set.indicator_of_mem hyT]; exact h0 y hyT hyS
    · rw [Set.indicator_of_not_mem hyT]

private theorem chartWeakDeriv_mono' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨h.1.mono_set hUV, h.2.1.mono_set hUV, fun φ hφ => ?_⟩
  have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
  have hstep := h.2.2 φ hφV
  have h1 : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    setIntegral_eq_of_compl_zero hU.measurableSet hV.measurableSet hUV fun y _ hyU => by
      have hnt : y ∉ tsupport φ := fun ht => hyU (hφ.2.2 ht)
      have hfd : fderiv ℝ φ y = 0 := by
        by_contra hne; exact hnt (support_fderiv_subset ℝ hne)
      rw [hfd]; simp
  have h2 : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y :=
    setIntegral_eq_of_compl_zero hU.measurableSet hV.measurableSet hUV fun y _ hyU => by
      have hnt : y ∉ tsupport φ := fun ht => hyU (hφ.2.2 ht)
      rw [image_eq_zero_of_nmem_tsupport hnt, mul_zero]
  rw [← h1, ← h2]
  exact hstep

private theorem chartWeakDerivMulti_mono' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (ab : ℕ × ℕ) {f g : PlaneCoord → ℝ} (h : chartWeakDerivMulti V ab f g) :
    chartWeakDerivMulti U ab f g := by
  unfold chartWeakDerivMulti at h ⊢
  generalize chartDirectionWord ab = w at h ⊢
  induction w generalizing f g with
  | nil => exact ae_mono (Measure.restrict_mono hUV le_rfl) h
  | cons v w ih =>
    obtain ⟨h', hh', hd⟩ := h
    exact ⟨h', ih hh', chartWeakDeriv_mono' hU hV hUV hd⟩

private theorem card_le_ofReal_succ (k m : ℕ) (h : k ≤ m + 1) :
    (k : ℝ≥0∞) ≤ ENNReal.ofReal ((m : ℝ) + 1) := by
  calc (k : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr h
    _ = ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ = ENNReal.ofReal ((m : ℝ) + 1) := by push_cast; rfl

private theorem locallyIntegrableOn_congr_ae' {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (h : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := h x hx
  obtain ⟨t, htopen, hxt, hts⟩ := mem_nhdsWithin.mp hs
  refine ⟨U ∩ t, inter_mem_nhdsWithin U (htopen.mem_nhds hxt), ?_⟩
  have hts' : U ∩ t ⊆ s := by rwa [Set.inter_comm]
  exact (hint.mono_set hts').congr (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hf)

theorem weakDeriv_congr_both' {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae' hf h.1, locallyIntegrableOn_congr_ae' hg h.2.1, fun φ hφ => ?_⟩
  have hf' := (ae_restrict_iff' hU.measurableSet).mp hf
  have hg' := (ae_restrict_iff' hU.measurableSet).mp hg
  have h1 : (∫ y in U, f' y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    setIntegral_congr_ae hU.measurableSet (hf'.mono fun y hy hyU => by rw [hy hyU])
  have h2 : (∫ y in U, g' y * φ y) = ∫ y in U, g y * φ y :=
    setIntegral_congr_ae hU.measurableSet (hg'.mono fun y hy hyU => by rw [hy hyU])
  rw [h1, h2]
  exact h.2.2 φ hφ

theorem weakDeriv_mul_smooth' {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {a f g : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) (hfg : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => a y * f y)
      (fun y => a y * g y + fderiv ℝ a y v * f y) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hda : Continuous (fun y => fderiv ℝ a y v) :=
    (ha1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hloc1 : LocallyIntegrableOn (fun y => a y * f y) U volume :=
    locallyIntegrableOn_continuous_mul' ha.continuous hfg.1
  have hloc2 : LocallyIntegrableOn (fun y => a y * g y + fderiv ℝ a y v * f y) U volume :=
    (locallyIntegrableOn_continuous_mul' ha.continuous hfg.2.1).add
      (locallyIntegrableOn_continuous_mul' hda hfg.1)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a y * φ y) := by
    refine ⟨fun m => (ha.of_le (mod_cast le_top)).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a z * φ z) y v =
      a y * fderiv ℝ φ y v + fderiv ℝ a y v * φ y := by
    intro y
    have hda' : HasFDerivAt a (fderiv ℝ a y) y :=
      (ha.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := (hda'.mul hdφ').fderiv
    have := congrArg (fun L => L v) hmul
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hstep := hfg.2.2 (fun y => a y * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne
      exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a y * f y) * fderiv ℝ φ y v) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => (fderiv ℝ a y v * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul' hda hfg.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a y * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul' ha.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a z * φ z) y v) =
      (∫ y in U, (a y * f y) * fderiv ℝ φ y v) +
      (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a y * φ y)) = ∫ y in U, (a y * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a y * g y + fderiv ℝ a y v * f y) * φ y) =
      (∫ y in U, (a y * g y) * φ y) + (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hadd]; linarith

private theorem word_unique' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | _ :: w, _, _, _, ⟨a₁, ha₁, hd₁⟩, ⟨a₂, ha₂, hd₂⟩ => by
    have ha := word_unique' hU w ha₁ ha₂
    exact weak_unique hU (weakDeriv_congr_both' hU ha EventuallyEq.rfl hd₁) hd₂

theorem weakDeriv_finset_sum' {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) {v : PlaneCoord} {f g : ι → PlaneCoord → ℝ}
    (h : ∀ j ∈ s, chartWeakDeriv U v (f j) (g j)) :
    chartWeakDeriv U v (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, g j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Seminorm.weakDeriv_zero U v
  | insert ha ih =>
    rename_i a s
    simp only [Finset.sum_insert ha]
    exact Seminorm.weakDeriv_add hU (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem chartWeakDerivMulti_finset_sum' {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) (ab : ℕ × ℕ) (f g : ι → PlaneCoord → ℝ)
    (h : ∀ j ∈ s, chartWeakDerivMulti U ab (f j) (g j)) :
    chartWeakDerivMulti U ab (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, g j y) := by
  classical
  unfold chartWeakDerivMulti at h ⊢
  generalize chartDirectionWord ab = w at h ⊢
  induction w generalizing f g with
  | nil =>
    have hall : ∀ᵐ y ∂volume.restrict U, ∀ j ∈ s, f j y = g j y :=
      (ae_ball_iff s.countable_toSet).mpr h
    filter_upwards [hall] with y hy
    exact Finset.sum_congr rfl hy
  | cons v w ih =>
    choose hmid hmid_w hmid_d using fun j (hj : j ∈ s) => h j hj
    refine ⟨fun y => ∑ j ∈ s, if hj : j ∈ s then hmid j hj y else 0, ?_, ?_⟩
    · refine ih f (fun j y => if hj : j ∈ s then hmid j hj y else 0) fun j hj => ?_
      simpa only [dif_pos hj] using hmid_w j hj
    · refine weakDeriv_finset_sum' s hU fun j hj => ?_
      simpa only [dif_pos hj] using hmid_d j hj

private theorem fderiv_comp_proj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i d : Fin 2)
    (y : PlaneCoord) :
    fderiv ℝ (fun z : PlaneCoord => ψ (z i)) y (planeDir d) =
      if d = i then deriv ψ (y i) else 0 := by
  have h1 : HasFDerivAt (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ)
      (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasDerivAt ψ (deriv ψ (y i)) (y i) :=
    (hψ.differentiable (by simp) (y i)).hasDerivAt
  have hcomp := h2.comp_hasFDerivAt y h1
  change fderiv ℝ (ψ ∘ (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ)) y (planeDir d) = _
  rw [hcomp.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change deriv ψ (y i) * (EuclideanSpace.single d (1 : ℝ) i) = _
  rw [EuclideanSpace.single_apply]
  by_cases hdi : d = i
  · subst hdi; simp only [↓reduceIte, mul_one]
  · have hid : i ≠ d := Ne.symm hdi
    simp only [hdi, hid, ↓reduceIte, mul_zero]

private theorem contDiff_iteratedDeriv_comp_proj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (r : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => iteratedDeriv r ψ (y i)) :=
  (contDiff_iteratedDeriv_infty hψ r).comp
    (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).contDiff

end WeakHelpers

section AxialAndTimeMultipliers

/-- Leibniz jet for multiplying a function by an axial profile `ψ(y 1)`. -/
def axisMulJet (ψ : ℝ → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * G (ab.1, j) y

/-- Leibniz jet for multiplying a function by a time profile `a(y 0)`. -/
def timeMulJet (a : ℝ → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ j ∈ Finset.range (ab.1 + 1),
    (Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0) * G (j, ab.2) y

private theorem pascal_sum_helper (b : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * u (j + 1)) +
      (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * u j) =
    ∑ j ∈ Finset.range (b + 2), (Nat.choose (b + 1) j : ℝ) * u j := by
  have h1 : (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * u (j + 1)) =
      ∑ j ∈ Finset.range (b + 2), if j = 0 then 0 else (Nat.choose b (j - 1) : ℝ) * u j := by
    conv_rhs => rw [Finset.sum_range_succ']
    rw [if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  have h2 : (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * u j) =
      ∑ j ∈ Finset.range (b + 2), if j = b + 1 then 0 else (Nat.choose b j : ℝ) * u j := by
    conv_rhs => rw [Finset.sum_range_succ]
    rw [if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, if_neg (Nat.succ_ne_zero b).symm, zero_add, Nat.choose_zero_right,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
  · by_cases hjb : j = b + 1
    · subst hjb
      rw [if_neg hj0, if_pos rfl, add_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.choose_self,
        Nat.cast_one, one_mul]
    · rw [if_neg hj0, if_neg hjb]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hch : (Nat.choose (b + 1) (k + 1) : ℝ) = (Nat.choose b k : ℝ) + (Nat.choose b (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ b k
      rw [hch, Nat.succ_sub_one]
      ring

theorem axisMulJet_weak {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    {a b : ℕ} (hab : a + b ≤ m) :
    chartWeakDerivMulti U (a, b) (fun y => ψ (y 1) * f y) (axisMulJet ψ G (a, b)) := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      have h0 : f =ᵐ[volume.restrict U] G (0, 0) := hG (0, 0) (mem_multiIndices_iff'.2 (by omega))
      refine h0.mono fun y hy => ?_
      simp only [axisMulJet, Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
        Nat.sub_zero, iteratedDeriv_zero, one_mul, hy]
    | succ b ih =>
      have hstep : ∀ j ≤ b, chartWeakDeriv U (planeDir 1) (G (0, j)) (G (0, j + 1)) := by
        intro j hj
        obtain ⟨h, hh, hd⟩ := hG (0, j + 1) (mem_multiIndices_iff'.2 (by omega))
        exact weakDeriv_congr_both' hU (word_unique' hU _ hh
          (hG (0, j) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
      have hmul : ∀ j ∈ Finset.range (b + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv (b - j) ψ (y 1) * G (0, j) y))
            (fun y => (Nat.choose b j : ℝ) *
              (iteratedDeriv (b - j) ψ (y 1) * G (0, j + 1) y +
                iteratedDeriv (b - j + 1) ψ (y 1) * G (0, j) y)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := weakDeriv_mul_smooth' hU (contDiff_iteratedDeriv_comp_proj hψ (b - j) 1)
          (hstep j hjb)
        have hd' : chartWeakDeriv U (planeDir 1)
            (fun y => iteratedDeriv (b - j) ψ (y 1) * G (0, j) y)
            (fun y => iteratedDeriv (b - j) ψ (y 1) * G (0, j + 1) y +
              iteratedDeriv (b - j + 1) ψ (y 1) * G (0, j) y) :=
          weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => by
            rw [fderiv_comp_proj (contDiff_iteratedDeriv_infty hψ (b - j)) 1 1 y,
              if_pos rfl, ← iteratedDeriv_succ]) hd
        exact Seminorm.weakDeriv_smul _ hd'
      have hsum := weakDeriv_finset_sum' (Finset.range (b + 1)) hU hmul
      refine ⟨axisMulJet ψ G (0, b), ih (by omega), ?_⟩
      refine weakDeriv_congr_both' hU (Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_) hsum
      · unfold axisMulJet; refine Finset.sum_congr rfl fun j _ => by ring
      · let term : ℕ → ℝ := fun k => iteratedDeriv (b + 1 - k) ψ (y 1) * G (0, k) y
        have hsplit :
            (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) *
              (iteratedDeriv (b - j) ψ (y 1) * G (0, j + 1) y +
                iteratedDeriv (b - j + 1) ψ (y 1) * G (0, j) y)) =
            (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * term (j + 1)) +
            (∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * term j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have he1 : b + 1 - (j + 1) = b - j := by omega
          have he2 : b + 1 - j = b - j + 1 := by omega
          dsimp only [term]; rw [he1, he2]; ring
        rw [hsplit, pascal_sum_helper b term]
        unfold axisMulJet
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [term]; ring
  | succ a ih =>
    have hstep : ∀ j ≤ b, chartWeakDeriv U (planeDir 0) (G (a, j)) (G (a + 1, j)) := by
      intro j hj
      obtain ⟨h, hh, hd⟩ := hG (a + 1, j) (mem_multiIndices_iff'.2 (by omega))
      exact weakDeriv_congr_both' hU (word_unique' hU _ hh
        (hG (a, j) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
    have hmul : ∀ j ∈ Finset.range (b + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv (b - j) ψ (y 1) * G (a, j) y))
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv (b - j) ψ (y 1) * G (a + 1, j) y)) := by
      intro j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth' hU (contDiff_iteratedDeriv_comp_proj hψ (b - j) 1)
        (hstep j hjb)
      have hd' : chartWeakDeriv U (planeDir 0)
          (fun y => iteratedDeriv (b - j) ψ (y 1) * G (a, j) y)
          (fun y => iteratedDeriv (b - j) ψ (y 1) * G (a + 1, j) y) :=
        weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => by
          rw [fderiv_comp_proj (contDiff_iteratedDeriv_infty hψ (b - j)) 1 0 y]
          simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero]) hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum' (Finset.range (b + 1)) hU hmul
    refine ⟨axisMulJet ψ G (a, b), ih (by omega), ?_⟩
    refine weakDeriv_congr_both' hU (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_) hsum
    · unfold axisMulJet; refine Finset.sum_congr rfl fun j _ => by ring
    · unfold axisMulJet; refine Finset.sum_congr rfl fun j _ => by ring

/-- Weak-derivative preservation for multiplying by a time profile `a(y 0)`. -/
theorem timeMulJet_weak {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    {p q : ℕ} (hpq : p + q ≤ m) :
    chartWeakDerivMulti U (p, q) (fun y => a (y 0) * f y) (timeMulJet a G (p, q)) := by
  induction p with
  | zero =>
    induction q with
    | zero =>
      have h0 : f =ᵐ[volume.restrict U] G (0, 0) := hG (0, 0) (mem_multiIndices_iff'.2 (by omega))
      refine h0.mono fun y hy => ?_
      simp only [timeMulJet, Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
        Nat.sub_zero, iteratedDeriv_zero, one_mul, hy]
    | succ q ih =>
      have hstep : chartWeakDeriv U (planeDir 1) (G (0, q)) (G (0, q + 1)) := by
        obtain ⟨h, hh, hd⟩ := hG (0, q + 1) (mem_multiIndices_iff'.2 (by omega))
        exact weakDeriv_congr_both' hU (word_unique' hU _ hh
          (hG (0, q) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
      have hd := weakDeriv_mul_smooth' hU (contDiff_iteratedDeriv_comp_proj ha 0 0) hstep
      refine ⟨timeMulJet a G (0, q), ih (by omega), ?_⟩
      refine weakDeriv_congr_both' hU (Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_) hd
      · simp only [timeMulJet, Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
          Nat.sub_zero, one_mul]
      · simp only [timeMulJet, Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
          Nat.sub_zero, one_mul]
        rw [fderiv_comp_proj (contDiff_iteratedDeriv_infty ha 0) 0 1 y]
        simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero]
  | succ p ih =>
    have hstep : ∀ j ≤ p, chartWeakDeriv U (planeDir 0) (G (j, q)) (G (j + 1, q)) := by
      intro j hj
      obtain ⟨h, hh, hd⟩ := hG (j + 1, q) (mem_multiIndices_iff'.2 (by omega))
      exact weakDeriv_congr_both' hU (word_unique' hU _ hh
        (hG (j, q) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
    have hmul : ∀ j ∈ Finset.range (p + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose p j : ℝ) * (iteratedDeriv (p - j) a (y 0) * G (j, q) y))
          (fun y => (Nat.choose p j : ℝ) *
            (iteratedDeriv (p - j) a (y 0) * G (j + 1, q) y +
              iteratedDeriv (p - j + 1) a (y 0) * G (j, q) y)) := by
      intro j hj
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth' hU (contDiff_iteratedDeriv_comp_proj ha (p - j) 0)
        (hstep j hjp)
      have hd' : chartWeakDeriv U (planeDir 0)
          (fun y => iteratedDeriv (p - j) a (y 0) * G (j, q) y)
          (fun y => iteratedDeriv (p - j) a (y 0) * G (j + 1, q) y +
            iteratedDeriv (p - j + 1) a (y 0) * G (j, q) y) :=
        weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => by
          rw [fderiv_comp_proj (contDiff_iteratedDeriv_infty ha (p - j)) 0 0 y,
            if_pos rfl, ← iteratedDeriv_succ]) hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum' (Finset.range (p + 1)) hU hmul
    refine ⟨timeMulJet a G (p, q), ih (by omega), ?_⟩
    refine weakDeriv_congr_both' hU (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_) hsum
    · unfold timeMulJet; refine Finset.sum_congr rfl fun j _ => by ring
    · let term : ℕ → ℝ := fun k => iteratedDeriv (p + 1 - k) a (y 0) * G (k, q) y
      have hsplit :
          (∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) *
            (iteratedDeriv (p - j) a (y 0) * G (j + 1, q) y +
              iteratedDeriv (p - j + 1) a (y 0) * G (j, q) y)) =
          (∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * term (j + 1)) +
          (∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * term j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he1 : p + 1 - (j + 1) = p - j := by omega
        have he2 : p + 1 - j = p - j + 1 := by omega
        dsimp only [term]; rw [he1, he2]; ring
      rw [hsplit, pascal_sum_helper p term]
      unfold timeMulJet
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]; ring

/-- Uniform bound on derivatives up to order `m` of a smooth `1`-periodic function `a : ℝ → ℝ`. -/
theorem exists_periodic_deriv_bound {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hper : Function.Periodic a 1) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ m, ∀ t : ℝ, |iteratedDeriv r a t| ≤ B := by
  have hper_r : ∀ r : ℕ, Function.Periodic (iteratedDeriv r a) 1 := periodic_iteratedDeriv hper
  have hbd : ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |iteratedDeriv r a t| ≤ B := by
    intro r
    have hcont : Continuous (iteratedDeriv r a) :=
      (contDiff_iteratedDeriv_infty ha r).continuous
    obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    have hfr : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have heq : iteratedDeriv r a t = iteratedDeriv r a (Int.fract t) := by
      have ht : t = Int.fract t + (⌊t⌋ : ℝ) * (1 : ℝ) := by
        linarith [Int.fract_add_floor t]
      conv_lhs => rw [ht]
      exact (hper_r r).int_mul ⌊t⌋ (Int.fract t)
    rw [heq]
    have h := hB (Int.fract t) hfr
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left B 0)
  choose Br hBr0 hBr using hbd
  refine ⟨∑ r ∈ Finset.range (m + 1), Br r, Finset.sum_nonneg fun r _ => hBr0 r, fun r hr t => ?_⟩
  exact (hBr r t).trans (Finset.single_le_sum (fun j _ => hBr0 j) (Finset.mem_range.mpr (by omega)))

/-- Cauchy-Schwarz for a finite sum of squares: `(∑_{j ∈ s} u j) ^ 2 ≤ s.card * ∑_{j ∈ s} (u j) ^ 2`. -/
private theorem sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ j ∈ s, u j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (u j) ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- `axisMulJet` preserves `FloerTailJet` and satisfies an explicit `floerTailJetPow` bound. -/
theorem axisMulJet_tail {n m : ℕ} {δ N B : ℝ} (hB : 0 ≤ B)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψB : ∀ r ≤ m, ∀ s : ℝ, N < s → |iteratedDeriv r ψ s| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) :
    FloerTailJet m N (fun y => ψ (y 1) • f y) (fun i => axisMulJet ψ (G i)) ∧
    floerTailJetPow m δ N (fun i => axisMulJet ψ (G i)) ≤
      ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ m * B) ^ 2) * floerTailJetPow m δ N G := by
  have hU : IsOpen (endStrip N) := Seminorm.isOpen_endStrip' N
  have hjet : FloerTailJet m N (fun y => ψ (y 1) • f y) (fun i => axisMulJet ψ (G i)) := by
    intro i ab hab
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    refine ⟨axisMulJet_weak hU hψ (fun cd hcd => (hG i cd hcd).1) hab', ?_, ?_⟩
    · intro y
      unfold axisMulJet
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      rw [h1, (hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.1 y]
    · unfold axisMulJet
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc : Continuous (fun y : PlaneCoord =>
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)) :=
        continuous_const.mul (contDiff_iteratedDeriv_comp_proj hψ (ab.2 - j) 1).continuous
      exact hc.aestronglyMeasurable.mul
        (hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2
  refine ⟨hjet, ?_⟩
  set C0 : ℝ := ((2 : ℝ) ^ m * B) ^ 2 with hC0
  have hC0_nn : 0 ≤ C0 := sq_nonneg _
  have hpt : ∀ (i : Fin n) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices m) (y : PlaneCoord),
      N < y 1 →
      (axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
        ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
          (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1) := by
    intro i ab hab y hy
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    have hsq := sq_sum_le_card_mul_sum_sq' (Finset.range (ab.2 + 1))
      (fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * G i (ab.1, j) y)
    rw [Finset.card_range] at hsq
    have hcard : ((ab.2 + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show ab.2 + 1 ≤ m + 1 by omega)
    have hterm : ∑ j ∈ Finset.range (ab.2 + 1),
        ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * G i (ab.1, j) y) ^ 2 ≤
        C0 * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_le : (Nat.choose ab.2 j : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : Nat.choose ab.2 j ≤ 2 ^ ab.2 := by
          have := Nat.sum_range_choose ab.2
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans_eq this
        have h2 : 2 ^ ab.2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h1.trans h2
      have hder_le : |iteratedDeriv (ab.2 - j) ψ (y 1)| ≤ B := hψB (ab.2 - j) (by omega) (y 1) hy
      have hcoef : ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)) ^ 2 ≤ C0 := by
        have habs : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)| ≤ (2 : ℝ) ^ m * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hch_le hder_le (abs_nonneg _) (by positivity)
        have hsq' : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)| ^ 2 ≤ C0 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs] using hsq'
      calc ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * G i (ab.1, j) y) ^ 2
          = ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)) ^ 2 * (G i (ab.1, j) y) ^ 2 := by
            ring
        _ ≤ C0 * (G i (ab.1, j) y) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hcomb : (axisMulJet ψ (G i) ab y) ^ 2 ≤
        ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 := by
      have h1 : (axisMulJet ψ (G i) ab y) ^ 2 ≤
          (m + 1 : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * G i (ab.1, j) y) ^ 2 :=
        hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc (axisMulJet ψ (G i) ab y) ^ 2
          ≤ (m + 1 : ℝ) * (C0 * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
        _ = ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 := by ring
    calc (axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)
        ≤ (((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) *
            Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
            (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1) := by
          rw [mul_assoc, Finset.sum_mul]
  -- Integrate over `endPeriod N` (ignoring the null boundary `y 1 = N`)
  have hgt_ae : ∀ᵐ y ∂volume.restrict (endPeriod N), N < y 1 := by
    have hmem := ae_restrict_mem (μ := volume) (measurableSet_endPeriod N)
    have hne : ∀ᵐ y ∂volume.restrict (endPeriod N), y 1 ≠ N := by
      rw [ae_restrict_iff' (measurableSet_endPeriod N)]
      have hne_ae : ∀ᵐ y : PlaneCoord, y 1 ≠ N :=
        ae_iff.mpr (by simpa only [not_not] using volume_slice_eq_zero N)
      filter_upwards [hne_ae] with y hy _
      exact hy
    filter_upwards [hmem, hne] with y hy hne'
    exact lt_of_le_of_ne hy.2.2 (Ne.symm hne')
  unfold floerTailJetPow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
      ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro ab hab
    have hle_ae : (fun y => ENNReal.ofReal ((axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        ≤ᵐ[volume.restrict (endPeriod N)]
        fun y => ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
          ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      filter_upwards [hgt_ae] with y hy
      calc ENNReal.ofReal ((axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ENNReal.ofReal (((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
              (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            ENNReal.ofReal_le_ofReal (hpt i ab hab y hy)
        _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) *
              ENNReal.ofReal (∑ j ∈ Finset.range (ab.2 + 1),
                (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
      restrict_endPeriod_le_endStrip N
    have hm_each : ∀ j ∈ Finset.range (ab.2 + 1),
        AEMeasurable (fun y => ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)))
          (volume.restrict (endPeriod N)) := by
      intro j hj
      have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmeas_G := ((hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2.mono_measure hsub_meas).aemeasurable
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hmeas_G.pow_const 2).mul (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable)
    refine (lintegral_mono_ae hle_ae).trans ?_
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_sum _ hm_each),
      lintegral_finset_sum' _ hm_each]
  -- Sum over `ab ∈ chartMultiIndices m`: each `(a, j)` occurs at most `m + 1` times
  let I : ℕ × ℕ → ℝ≥0∞ := fun cd =>
    ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1))
  calc ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((axisMulJet ψ (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))
      ≤ ∑ ab ∈ chartMultiIndices m,
          ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j) :=
        Finset.sum_le_sum h1
    _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) *
          ∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((m + 1 : ℝ) * C0) *
          (ENNReal.ofReal (m + 1 : ℝ) * ∑ cd ∈ chartMultiIndices m, I cd) := by
        refine mul_le_mul_left' ?_ _
        have hcount :
            (∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j)) ≤
            ∑ ab ∈ chartMultiIndices m, ∑ cd ∈ chartMultiIndices m,
              if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
          have hsub : (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)) ⊆
              chartMultiIndices m := by
            intro cd hcd
            rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
            have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mem_multiIndices_iff'.2 (by omega)
          have hinj : Set.InjOn (fun j : ℕ => (ab.1, j)) (Finset.range (ab.2 + 1)) :=
            fun _ _ _ _ h => (Prod.mk.inj h).2
          rw [← Finset.sum_image (f := I) (fun _ hj1 _ hj2 h => hinj hj1 hj2 h)]
          calc ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)), I cd
              = ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)),
                  if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 := by
                refine Finset.sum_congr rfl fun cd hcd => ?_
                rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
                have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                simp only [true_and, hjb, ↓reduceIte]
            _ ≤ ∑ cd ∈ chartMultiIndices m, if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 :=
                Finset.sum_le_sum_of_subset hsub
        refine hcount.trans ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun cd hcd => ?_
        have hcd' : cd.1 + cd.2 ≤ m := mem_multiIndices_iff'.mp hcd
        have hfilt : (∑ ab ∈ chartMultiIndices m, if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0) =
            (((chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2)).card : ℝ≥0∞) * I cd := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hfilt]
        refine mul_le_mul_right' ?_ _
        have hcard_le : ((chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2)).card ≤ m + 1 := by
          have hsub : (chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2) ⊆
              (Finset.range (m + 1)).image (fun b => (cd.1, b)) := by
            intro ab hab
            rcases Finset.mem_filter.mp hab with ⟨habM, h1, _⟩
            have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp habM
            exact Finset.mem_image.mpr ⟨ab.2, Finset.mem_range.mpr (by omega), Prod.ext h1 rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
        exact card_le_ofReal_succ _ m hcard_le
    _ = ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * C0) * ∑ cd ∈ chartMultiIndices m, I cd := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- `timeMulJet` preserves `FloerTailJet` and satisfies an explicit `floerTailJetPow` bound. -/
theorem timeMulJet_tail {n m : ℕ} {δ N B : ℝ} (hB : 0 ≤ B)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hper : Function.Periodic a 1)
    (haB : ∀ r ≤ m, ∀ t : ℝ, |iteratedDeriv r a t| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) :
    FloerTailJet m N (fun y => a (y 0) • f y) (fun i => timeMulJet a (G i)) ∧
    floerTailJetPow m δ N (fun i => timeMulJet a (G i)) ≤
      ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ m * B) ^ 2) * floerTailJetPow m δ N G := by
  have hU : IsOpen (endStrip N) := Seminorm.isOpen_endStrip' N
  have hper_r : ∀ r : ℕ, Function.Periodic (iteratedDeriv r a) 1 := periodic_iteratedDeriv hper
  have hjet : FloerTailJet m N (fun y => a (y 0) • f y) (fun i => timeMulJet a (G i)) := by
    intro i ab hab
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    refine ⟨timeMulJet_weak hU ha (fun cd hcd => (hG i cd hcd).1) hab', ?_, ?_⟩
    · intro y
      unfold timeMulJet
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
      rw [h0, hper_r (ab.1 - j) (y 0), (hG i (j, ab.2) (mem_multiIndices_iff'.2 (by omega))).2.1 y]
    · unfold timeMulJet
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc : Continuous (fun y : PlaneCoord =>
          (Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0)) :=
        continuous_const.mul (contDiff_iteratedDeriv_comp_proj ha (ab.1 - j) 0).continuous
      exact hc.aestronglyMeasurable.mul
        (hG i (j, ab.2) (mem_multiIndices_iff'.2 (by omega))).2.2
  refine ⟨hjet, ?_⟩
  set C0 : ℝ := ((2 : ℝ) ^ m * B) ^ 2 with hC0
  have hC0_nn : 0 ≤ C0 := sq_nonneg _
  have hpt : ∀ (i : Fin n) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices m) (y : PlaneCoord),
      (timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
        ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1),
          (G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1) := by
    intro i ab hab y
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    have hsq := sq_sum_le_card_mul_sum_sq' (Finset.range (ab.1 + 1))
      (fun j => (Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0) * G i (j, ab.2) y)
    rw [Finset.card_range] at hsq
    have hcard : ((ab.1 + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show ab.1 + 1 ≤ m + 1 by omega)
    have hterm : ∑ j ∈ Finset.range (ab.1 + 1),
        ((Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0) * G i (j, ab.2) y) ^ 2 ≤
        C0 * ∑ j ∈ Finset.range (ab.1 + 1), (G i (j, ab.2) y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_le : (Nat.choose ab.1 j : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : Nat.choose ab.1 j ≤ 2 ^ ab.1 := by
          have := Nat.sum_range_choose ab.1
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans_eq this
        have h2 : 2 ^ ab.1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h1.trans h2
      have hder_le : |iteratedDeriv (ab.1 - j) a (y 0)| ≤ B := haB (ab.1 - j) (by omega) (y 0)
      have hcoef : ((Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0)) ^ 2 ≤ C0 := by
        have habs : |(Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0)| ≤ (2 : ℝ) ^ m * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hch_le hder_le (abs_nonneg _) (by positivity)
        have hsq' : |(Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0)| ^ 2 ≤ C0 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs] using hsq'
      calc ((Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0) * G i (j, ab.2) y) ^ 2
          = ((Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0)) ^ 2 * (G i (j, ab.2) y) ^ 2 := by
            ring
        _ ≤ C0 * (G i (j, ab.2) y) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hcomb : (timeMulJet a (G i) ab y) ^ 2 ≤
        ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1), (G i (j, ab.2) y) ^ 2 := by
      have h1 : (timeMulJet a (G i) ab y) ^ 2 ≤
          (m + 1 : ℝ) * ∑ j ∈ Finset.range (ab.1 + 1),
            ((Nat.choose ab.1 j : ℝ) * iteratedDeriv (ab.1 - j) a (y 0) * G i (j, ab.2) y) ^ 2 :=
        hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc (timeMulJet a (G i) ab y) ^ 2
          ≤ (m + 1 : ℝ) * (C0 * ∑ j ∈ Finset.range (ab.1 + 1), (G i (j, ab.2) y) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
        _ = ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1), (G i (j, ab.2) y) ^ 2 := by ring
    calc (timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)
        ≤ (((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1), (G i (j, ab.2) y) ^ 2) *
            Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1),
            (G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1) := by
          rw [mul_assoc, Finset.sum_mul]
  have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
    restrict_endPeriod_le_endStrip N
  unfold floerTailJetPow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let I : ℕ × ℕ → ℝ≥0∞ := fun cd =>
    ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1))
  have h1 : ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
      ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1), I (j, ab.2) := by
    intro ab hab
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    have hm_term : ∀ j ∈ Finset.range (ab.1 + 1),
        AEMeasurable (fun y => ENNReal.ofReal ((G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1)))
          (volume.restrict (endPeriod N)) := by
      intro j hj
      have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmeas_G := ((hG i (j, ab.2) (mem_multiIndices_iff'.2 (by omega))).2.2.mono_measure hsub_meas).aemeasurable
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hmeas_G.pow_const 2).mul (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable)
    have hle_ae : (fun y => ENNReal.ofReal ((timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        ≤ fun y => ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1),
          ENNReal.ofReal ((G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      calc ENNReal.ofReal ((timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ENNReal.ofReal (((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1),
              (G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            ENNReal.ofReal_le_ofReal (hpt i ab hab y)
        _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) *
              ENNReal.ofReal (∑ j ∈ Finset.range (ab.1 + 1),
                (G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1),
              ENNReal.ofReal ((G i (j, ab.2) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    refine (lintegral_mono hle_ae).trans ?_
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_sum _ hm_term), lintegral_finset_sum' _ hm_term]
  calc ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((timeMulJet a (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))
      ≤ ∑ ab ∈ chartMultiIndices m,
          ENNReal.ofReal ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.1 + 1), I (j, ab.2) :=
        Finset.sum_le_sum h1
    _ = ENNReal.ofReal ((m + 1 : ℝ) * C0) *
          ∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.1 + 1), I (j, ab.2) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((m + 1 : ℝ) * C0) *
          (ENNReal.ofReal (m + 1 : ℝ) * ∑ cd ∈ chartMultiIndices m, I cd) := by
        refine mul_le_mul_left' ?_ _
        have hcount :
            (∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.1 + 1), I (j, ab.2)) ≤
            ∑ ab ∈ chartMultiIndices m, ∑ cd ∈ chartMultiIndices m,
              if cd.2 = ab.2 ∧ cd.1 ≤ ab.1 then I cd else 0 := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
          have hsub : (Finset.range (ab.1 + 1)).image (fun j => (j, ab.2)) ⊆
              chartMultiIndices m := by
            intro cd hcd
            rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
            have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mem_multiIndices_iff'.2 (by omega)
          have hinj : Set.InjOn (fun j : ℕ => (j, ab.2)) (Finset.range (ab.1 + 1)) :=
            fun _ _ _ _ h => (Prod.mk.inj h).1
          rw [← Finset.sum_image (f := I) (fun _ hj1 _ hj2 h => hinj hj1 hj2 h)]
          calc ∑ cd ∈ (Finset.range (ab.1 + 1)).image (fun j => (j, ab.2)), I cd
              = ∑ cd ∈ (Finset.range (ab.1 + 1)).image (fun j => (j, ab.2)),
                  if cd.2 = ab.2 ∧ cd.1 ≤ ab.1 then I cd else 0 := by
                refine Finset.sum_congr rfl fun cd hcd => ?_
                rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
                have hja : j ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                simp only [true_and, hja, ↓reduceIte]
            _ ≤ ∑ cd ∈ chartMultiIndices m, if cd.2 = ab.2 ∧ cd.1 ≤ ab.1 then I cd else 0 :=
                Finset.sum_le_sum_of_subset hsub
        refine hcount.trans ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun cd hcd => ?_
        have hcd' : cd.1 + cd.2 ≤ m := mem_multiIndices_iff'.mp hcd
        have hfilt : (∑ ab ∈ chartMultiIndices m, if cd.2 = ab.2 ∧ cd.1 ≤ ab.1 then I cd else 0) =
            (((chartMultiIndices m).filter (fun ab => cd.2 = ab.2 ∧ cd.1 ≤ ab.1)).card : ℝ≥0∞) * I cd := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hfilt]
        refine mul_le_mul_right' ?_ _
        have hcard_le : ((chartMultiIndices m).filter (fun ab => cd.2 = ab.2 ∧ cd.1 ≤ ab.1)).card ≤ m + 1 := by
          have hsub : (chartMultiIndices m).filter (fun ab => cd.2 = ab.2 ∧ cd.1 ≤ ab.1) ⊆
              (Finset.range (m + 1)).image (fun a => (a, cd.2)) := by
            intro ab hab
            rcases Finset.mem_filter.mp hab with ⟨habM, h2, _⟩
            have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp habM
            exact Finset.mem_image.mpr ⟨ab.1, Finset.mem_range.mpr (by omega), Prod.ext rfl h2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
        exact card_le_ofReal_succ _ m hcard_le
    _ = ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * C0) * ∑ cd ∈ chartMultiIndices m, I cd := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end AxialAndTimeMultipliers

section NormFromJetPow

/-- Pass from a `floerTailJetPow` scaling inequality to `IsFloerTail` and a `floerTailNorm` bound. -/
theorem floerTailNorm_le_of_jetPow {n m : ℕ} {δ N C : ℝ} (hC : 0 ≤ C)
    {f g : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f)
    (hstep : ∀ G, FloerTailJet m N f G →
      ∃ H, FloerTailJet m N g H ∧ floerTailJetPow m δ N H ≤ ENNReal.ofReal (C ^ 2) * floerTailJetPow m δ N G) :
    IsFloerTail m δ N g ∧ floerTailNorm m δ N g ≤ C * floerTailNorm m δ N f := by
  obtain ⟨G0, hG0, hfin0⟩ := hf
  obtain ⟨H0, hH0, hle0⟩ := hstep G0 hG0
  have hgtail : IsFloerTail m δ N g :=
    ⟨H0, hH0, lt_of_le_of_lt hle0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin0)⟩
  refine ⟨hgtail, ?_⟩
  let I : ℝ≥0∞ := ⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
    floerTailJetPow m δ N G
  let J : ℝ≥0∞ := ⨅ (H : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N g H),
    floerTailJetPow m δ N H
  have hJle : J ≤ ENNReal.ofReal (C ^ 2) * I := by
    by_cases hC0 : C = 0
    · subst hC0
      have h0 : J ≤ 0 := by
        refine (iInf₂_le H0 hH0).trans ?_
        simpa only [zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, zero_mul] using hle0
      exact h0.trans (zero_le _)
    · have hcpos : 0 < C ^ 2 := sq_pos_of_ne_zero hC0
      have hne0 : ENNReal.ofReal (C ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
      have hnetop : ENNReal.ofReal (C ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop)]
      refine le_iInf fun G => le_iInf fun hG => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop), mul_comm]
      obtain ⟨H, hH, hle⟩ := hstep G hG
      exact (iInf₂_le H hH).trans hle
  have hIfin : I ≠ ⊤ := (lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0).ne
  have hpow : J ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C * I ^ (1 / 2 : ℝ) := by
    calc J ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (C ^ 2) * I) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hJle (by norm_num)
      _ = (ENNReal.ofReal (C ^ 2)) ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal C * I ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_pow hC, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  have hfin_rhs : ENNReal.ofReal C * I ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)
  have hto := ENNReal.toReal_mono hfin_rhs hpow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hto
  exact hto

/-- Smooth `1`-periodic matrix multiplier `A(y 0)` on `PlaneCoord → Fin n → ℝ`. -/
theorem matTimeMul_tail {n m : ℕ} {δ N : ℝ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun t => A t i j))
    (hper : ∀ i j, Function.Periodic (fun t => A t i j) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PlaneCoord → Fin n → ℝ, IsFloerTail m δ N f →
      IsFloerTail m δ N (fun y => (A (y 0)).mulVec (f y)) ∧
      floerTailNorm m δ N (fun y => (A (y 0)).mulVec (f y)) ≤ C * floerTailNorm m δ N f := by
  choose Bij hBij0 hBij using fun i j => exists_periodic_deriv_bound (hA i j) (hper i j) m
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, Bij i j
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBij0 i j
  have hB_le : ∀ i j r, r ≤ m → ∀ t, |iteratedDeriv r (fun s => A s i j) t| ≤ B := fun i j r hr t =>
    (hBij i j r hr t).trans
      ((Finset.single_le_sum (fun j' _ => hBij0 i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hBij0 i' j')
          (Finset.mem_univ i)))
  let C : ℝ := (n : ℝ) * (m + 1 : ℝ) * ((2 : ℝ) ^ m * B)
  refine ⟨C, by positivity, fun f hf => ?_⟩
  refine floerTailNorm_le_of_jetPow (C := C) (by positivity) hf fun G hG => ?_
  have hU : IsOpen (endStrip N) := Seminorm.isOpen_endStrip' N
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j : Fin n, timeMulJet (fun t => A t i j) (G j) ab y
  have hH_jet : FloerTailJet m N (fun y => (A (y 0)).mulVec (f y)) H := by
    intro i ab hab
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    have hcomp_each : ∀ j : Fin n,
        chartWeakDerivMulti (endStrip N) ab (fun y => A (y 0) i j * f y j)
          (timeMulJet (fun t => A t i j) (G j) ab) ∧
        Function.Periodic (timeMulJet (fun t => A t i j) (G j) ab) (planeDir 0) ∧
        AEStronglyMeasurable (timeMulJet (fun t => A t i j) (G j) ab)
          (volume.restrict (endStrip N)) := by
      intro j
      have h1 := (timeMulJet_tail (n := n) (m := m) (δ := δ) (N := N) hB0 (hA i j) (hper i j)
        (hB_le i j) hG).1 j ab hab
      exact h1
    refine ⟨?_, ?_, ?_⟩
    · have hsum := chartWeakDerivMulti_finset_sum' (Finset.univ : Finset (Fin n)) hU ab
        (fun j y => A (y 0) i j * f y j)
        (fun j => timeMulJet (fun t => A t i j) (G j) ab)
        (fun j _ => (hcomp_each j).1)
      simpa only [Matrix.mulVec, dotProduct] using hsum
    · intro y
      exact Finset.sum_congr rfl fun j _ => (hcomp_each j).2.1 y
    · exact Finset.aestronglyMeasurable_sum _ fun j _ => (hcomp_each j).2.2
  refine ⟨H, hH_jet, ?_⟩
  have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
    restrict_endPeriod_le_endStrip N
  unfold floerTailJetPow
  calc ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
          ENNReal.ofReal (n : ℝ) * ∑ j : Fin n,
            ∫⁻ y in endPeriod N, ENNReal.ofReal
              ((timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
        have hle : (fun y => ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
            fun y => ENNReal.ofReal (n : ℝ) * ∑ j : Fin n,
              ENNReal.ofReal ((timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          intro y
          have hsq := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin n))
            (fun j => timeMulJet (fun t => A t i j) (G j) ab y)
          rw [Finset.card_univ, Fintype.card_fin] at hsq
          have hmul : (H i ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
              (n : ℝ) * ∑ j : Fin n,
                (timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1) := by
            calc (H i ab y) ^ 2 * Real.exp (2 * δ * y 1)
                ≤ ((n : ℝ) * ∑ j : Fin n, (timeMulJet (fun t => A t i j) (G j) ab y) ^ 2) *
                    Real.exp (2 * δ * y 1) :=
                  mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
              _ = (n : ℝ) * ∑ j : Fin n,
                    (timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1) := by
                  rw [mul_assoc, Finset.sum_mul]
          calc ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
              ≤ ENNReal.ofReal ((n : ℝ) * ∑ j : Fin n,
                  (timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
                ENNReal.ofReal_le_ofReal hmul
            _ = ENNReal.ofReal (n : ℝ) * ∑ j : Fin n,
                  ENNReal.ofReal ((timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
        have hm : ∀ j : Fin n, AEMeasurable (fun y =>
            ENNReal.ofReal ((timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (volume.restrict (endPeriod N)) := by
          intro j
          have h1 := ((timeMulJet_tail (n := n) (m := m) (δ := δ) (N := N) hB0 (hA i j) (hper i j)
            (hB_le i j) hG).1 j ab hab).2.2.mono_measure hsub_meas
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            ((h1.aemeasurable.pow_const 2).mul (Real.continuous_exp.comp
              (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable)
        refine (lintegral_mono hle).trans ?_
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_sum _ fun j _ => hm j),
          lintegral_finset_sum' _ fun j _ => hm j]
    _ = ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal
            ((timeMulJet (fun t => A t i j) (G j) ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        simp_rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ENNReal.ofReal (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ m * B) ^ 2) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
        refine mul_le_mul_left' (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) _
        -- Apply `timeMulJet_tail` on the single component `j` (via constant-`j` function)
        let f1 : PlaneCoord → Fin 1 → ℝ := fun y _ => f y j
        let G1 : Fin 1 → ℕ × ℕ → PlaneCoord → ℝ := fun _ => G j
        have hG1 : FloerTailJet m N f1 G1 := fun _ ab hab => hG j ab hab
        have hbd := (timeMulJet_tail (n := 1) (m := m) (δ := δ) (N := N) hB0 (hA i j) (hper i j)
          (hB_le i j) hG1).2
        simpa only [floerTailJetPow, Fin.sum_univ_one] using hbd
    _ = ENNReal.ofReal (C ^ 2) * ∑ j : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [C]
        ring

end NormFromJetPow

section ReflectedCutoff

/-- Axial reflection around `g`: `(t, s) ↦ (t, 2 * g - s)`. -/
def refShift (g : ℝ) (y : PlaneCoord) : PlaneCoord := !₂[y 0, 2 * g - y 1]

theorem refShift_zero (g : ℝ) (y : PlaneCoord) : (refShift g y) 0 = y 0 := rfl

theorem refShift_one (g : ℝ) (y : PlaneCoord) : (refShift g y) 1 = 2 * g - y 1 := rfl

theorem refShift_invol (g : ℝ) (y : PlaneCoord) : refShift g (refShift g y) = y := by
  ext i; fin_cases i
  · rfl
  · change 2 * g - (2 * g - y 1) = y 1; ring

theorem refShift_add_dir0 (g : ℝ) (y : PlaneCoord) :
    refShift g (y + planeDir 0) = refShift g y + planeDir 0 := by
  ext i; fin_cases i
  · simp [refShift, planeDir]
  · simp [refShift, planeDir]

/-- `refShift g` as an isometric equivalence `PlaneCoord ≃ᵢ PlaneCoord`. -/
def refShiftIso (g : ℝ) : PlaneCoord ≃ᵢ PlaneCoord where
  toFun := refShift g
  invFun := refShift g
  left_inv := refShift_invol g
  right_inv := refShift_invol g
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [refShift_zero, refShift_one, Real.dist_eq]
    have h : (2 * g - x 1) - (2 * g - y 1) = -(x 1 - y 1) := by ring
    rw [h, abs_neg]

theorem refShift_measurePreserving (g : ℝ) :
    MeasurePreserving (refShift g) volume volume := by
  let A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
    { toFun := fun y => !₂[y 0, -(y 1)]
      invFun := fun y => !₂[y 0, -(y 1)]
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp }
  have hcomp : (fun y : PlaneCoord => A y + !₂[0, 2 * g]) = refShift g := by
    funext y; ext i; fin_cases i
    · simp [A, refShift]
    · simp [A, refShift]; ring
  rw [← hcomp]
  exact (measurePreserving_add_right volume !₂[0, 2 * g]).comp A.measurePreserving

theorem refShift_measurableEmbedding (g : ℝ) :
    MeasurableEmbedding (refShift g) :=
  (refShiftIso g).toHomeomorph.measurableEmbedding

private theorem fderiv_refShift (g : ℝ) (φ : PlaneCoord → ℝ) (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun x => φ (refShift g x)) y (planeDir d) =
      (if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ (refShift g y) (planeDir d) := by
  let L : PlaneCoord →L[ℝ] PlaneCoord :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (planeDir 0) -
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1)
  have hhas : HasFDerivAt (refShift g) L y := by
    have heq : refShift g = fun z => L z + !₂[0, 2 * g] := by
      ext z i; fin_cases i
      · simp [refShift, L, planeDir]
      · simp [refShift, L, planeDir]; ring
    rw [heq]
    exact L.hasFDerivAt.add_const _
  have hLd : L (planeDir d) = (if d = 0 then (1 : ℝ) else -1) • planeDir d := by
    fin_cases d
    · ext i; fin_cases i <;> simp [L, planeDir]
    · ext i; fin_cases i <;> simp [L, planeDir]
  by_cases hdiff : DifferentiableAt ℝ φ (refShift g y)
  · have hcomp := hdiff.hasFDerivAt.comp y hhas
    change fderiv ℝ (φ ∘ refShift g) y (planeDir d) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hLd, _root_.map_smul, smul_eq_mul]
  · have hnd : ¬ DifferentiableAt ℝ (fun x => φ (refShift g x)) y := by
      intro h
      apply hdiff
      have hhas' : HasFDerivAt (refShift g) L (refShift g y) := by
        have heq : refShift g = fun z => L z + !₂[0, 2 * g] := by
          ext z i; fin_cases i
          · simp [refShift, L, planeDir]
          · simp [refShift, L, planeDir]; ring
        rw [heq]
        exact L.hasFDerivAt.add_const _
      have h' : DifferentiableAt ℝ (fun x => φ (refShift g x)) (refShift g (refShift g y)) := by
        simpa only [refShift_invol] using h
      have hcomp := h'.comp (refShift g y) hhas'.differentiableAt
      have heq' : (fun x => φ (refShift g x)) ∘ refShift g = φ := funext (fun x => by simp [refShift_invol])
      rwa [heq'] at hcomp
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]
    simp

private theorem chartWeakDeriv_refShift {U : Set PlaneCoord} (hU : IsOpen U) (g : ℝ) (d : Fin 2)
    {f h : PlaneCoord → ℝ} (hfh : chartWeakDeriv (refShift g '' U) (planeDir d) f h) :
    chartWeakDeriv U (planeDir d) (fun y => f (refShift g y))
      (fun y => (if d = 0 then (1 : ℝ) else -1) * h (refShift g y)) := by
  have hmp := refShift_measurePreserving g
  have hme := refShift_measurableEmbedding g
  have hloc : ∀ {p : PlaneCoord → ℝ}, LocallyIntegrableOn p (refShift g '' U) volume →
      LocallyIntegrableOn (fun y => p (refShift g y)) U volume := by
    intro p hp x hx
    obtain ⟨s, hs, hint⟩ := hp (refShift g x) ⟨x, hx, rfl⟩
    refine ⟨refShift g ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage hme).mpr hint⟩
    have hcont : ContinuousWithinAt (refShift g) U x := (refShiftIso g).continuous.continuousWithinAt
    exact hcont.tendsto_nhdsWithin (mapsTo_image _ U) hs
  refine ⟨hloc hfh.1, locallyIntegrableOn_continuous_mul' continuous_const (hloc hfh.2.1), fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (refShift g x)
  have hψ : IsChartTestFunction (refShift g '' U) ψ := by
    let L : PlaneCoord →L[ℝ] PlaneCoord :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (planeDir 0) -
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1)
    have hcd : ContDiff ℝ ∞ (refShift g) := by
      have heq : refShift g = fun z => L z + !₂[0, 2 * g] := by
        ext z i; fin_cases i
        · simp [refShift, L, planeDir]
        · simp [refShift, L, planeDir]; ring
      rw [heq]
      exact L.contDiff.add contDiff_const
    refine ⟨fun m => (hφ.1 m).comp (hcd.of_le (mod_cast le_top)), ?_, ?_⟩
    · exact hφ.2.1.comp_homeomorph (refShiftIso g).toHomeomorph
    · intro x hx
      have hts : tsupport ψ = (refShiftIso g).toHomeomorph ⁻¹' tsupport φ := by
        simp only [tsupport, Homeomorph.preimage_closure]
        rfl
      rw [hts] at hx
      exact ⟨refShift g x, hφ.2.2 hx, refShift_invol g x⟩
  have hstep := hfh.2.2 ψ hψ
  have hpre : refShift g ⁻¹' (refShift g '' U) = U :=
    Set.preimage_image_eq U (refShiftIso g).injective
  have h1 : (∫ x in refShift g '' U, f x * fderiv ℝ ψ x (planeDir d)) =
      ∫ y in U, f (refShift g y) *
        ((if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ y (planeDir d)) := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => f x * fderiv ℝ ψ x (planeDir d)) (refShift g '' U),
      hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    dsimp only [ψ]
    rw [fderiv_refShift g φ (refShift g y) d, refShift_invol]
  have h2 : (∫ x in refShift g '' U, h x * ψ x) = ∫ y in U, h (refShift g y) * φ y := by
    rw [← hmp.setIntegral_preimage_emb hme (fun x => h x * ψ x) (refShift g '' U), hpre]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    simp only [ψ, refShift_invol]
  rw [h1, h2] at hstep
  have hsign : (if d = 0 then (1 : ℝ) else -1) * (if d = 0 then (1 : ℝ) else -1) = (1 : ℝ) := by
    fin_cases d <;> norm_num
  have h3 : (∫ y in U, f (refShift g y) *
      ((if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ y (planeDir d))) =
      (if d = 0 then (1 : ℝ) else -1) * ∫ y in U, f (refShift g y) * fderiv ℝ φ y (planeDir d) := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  have h4 : (∫ y in U, ((if d = 0 then (1 : ℝ) else -1) * h (refShift g y)) * φ y) =
      (if d = 0 then (1 : ℝ) else -1) * ∫ y in U, h (refShift g y) * φ y := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [h3] at hstep
  rw [h4]
  have hmul := congrArg (fun t => (if d = 0 then (1 : ℝ) else -1) * t) hstep
  dsimp only at hmul
  rw [← mul_assoc, hsign, one_mul] at hmul
  linarith

private theorem chartWeakDerivMulti_refShift {U : Set PlaneCoord} (hU : IsOpen U) (g : ℝ)
    (ab : ℕ × ℕ) {f h : PlaneCoord → ℝ}
    (hfh : chartWeakDerivMulti (refShift g '' U) ab f h) :
    chartWeakDerivMulti U ab (fun y => f (refShift g y))
      (fun y => (-1 : ℝ) ^ ab.2 * h (refShift g y)) := by
  have hmp := refShift_measurePreserving g
  have hme := refShift_measurableEmbedding g
  have hpre : refShift g ⁻¹' (refShift g '' U) = U :=
    Set.preimage_image_eq U (refShiftIso g).injective
  rcases ab with ⟨a, b⟩
  induction a generalizing h with
  | zero =>
    induction b generalizing h with
    | zero =>
      have hres : MeasurePreserving (refShift g) (volume.restrict U)
          (volume.restrict (refShift g '' U)) := by
        have := hmp.restrict_preimage_emb hme (refShift g '' U)
        rwa [hpre] at this
      have hae := hres.quasiMeasurePreserving.ae hfh
      filter_upwards [hae] with y hy
      simp only [pow_zero, one_mul, hy]
    | succ b ih =>
      obtain ⟨h', hh', hd⟩ := hfh
      refine ⟨fun y => (-1 : ℝ) ^ b * h' (refShift g y), ih hh', ?_⟩
      have hstep := Seminorm.weakDeriv_smul ((-1 : ℝ) ^ b) (chartWeakDeriv_refShift hU g 1 hd)
      refine weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hstep
      simp only [Fin.reduceEq, ↓reduceIte, pow_succ]
      ring
  | succ a ih =>
    obtain ⟨h', hh', hd⟩ := hfh
    refine ⟨fun y => (-1 : ℝ) ^ b * h' (refShift g y), ih hh', ?_⟩
    have hstep := Seminorm.weakDeriv_smul ((-1 : ℝ) ^ b) (chartWeakDeriv_refShift hU g 0 hd)
    refine weakDeriv_congr_both' hU EventuallyEq.rfl (Eventually.of_forall fun y => ?_) hstep
    simp only [↓reduceIte, one_mul]

/-- Extension by zero of weak derivatives from an open strip `S = {y | u' < y 1 ∧ y 1 < v'}` to
`endStrip N` when `f` and `h` vanish outside `[u, v] ⊂ (u', v')`. -/
private theorem chartWeakDeriv_extend_strip {N u' u v v' : ℝ}
    (hNu' : N ≤ u') (hu'u : u' < u) (huv : u ≤ v) (hvv' : v < v')
    (d : Fin 2) {f h : PlaneCoord → ℝ}
    (hf0 : ∀ y : PlaneCoord, y 1 < u ∨ v < y 1 → f y = 0)
    (hh0 : ∀ y : PlaneCoord, y 1 < u ∨ v < y 1 → h y = 0)
    (hfh : chartWeakDeriv {y : PlaneCoord | u' < y 1 ∧ y 1 < v'} (planeDir d) f h) :
    chartWeakDeriv (endStrip N) (planeDir d) f h := by
  let S : Set PlaneCoord := {y : PlaneCoord | u' < y 1 ∧ y 1 < v'}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hSU : S ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNu' hy.1
  have hloc : ∀ {p : PlaneCoord → ℝ}, (∀ y, y 1 < u ∨ v < y 1 → p y = 0) →
      LocallyIntegrableOn p S volume → LocallyIntegrableOn p (endStrip N) volume := by
    intro p hp0 hpS x hx
    by_cases hxS : x ∈ S
    · obtain ⟨s, hs, hint⟩ := hpS x hxS
      exact ⟨s, mem_nhdsWithin_of_mem_nhds (by
        rw [nhdsWithin_eq_nhds.mpr (hSo.mem_nhds hxS)] at hs; exact hs), hint⟩
    · have hcomp_open : IsOpen {y : PlaneCoord | y 1 < u ∨ v < y 1} :=
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).union
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
      have hxout : x 1 < u ∨ v < x 1 := by
        have hnot : ¬ (u' < x 1 ∧ x 1 < v') := hxS
        by_contra h
        push_neg at h
        exact hnot ⟨lt_of_lt_of_le hu'u h.1, lt_of_le_of_lt h.2 hvv'⟩
      refine ⟨{y | y 1 < u ∨ v < y 1}, mem_nhdsWithin_of_mem_nhds (hcomp_open.mem_nhds hxout), ?_⟩
      refine (integrableOn_zero : IntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) _ volume).congr ?_
      filter_upwards [ae_restrict_mem hcomp_open.measurableSet] with y hy
      exact (hp0 y hy).symm
  -- Build a smooth axial bump `ρ` equal to `1` on `[u, v]` and supported in `(u', v')`
  let δ₁ : ℝ := (u - u') / 3
  let δ₂ : ℝ := (v' - v) / 3
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; linarith
  let ρ : ℝ → ℝ := fun s =>
    Real.smoothTransition ((s - (u' + δ₁)) / δ₁) * Real.smoothTransition (((v' - δ₂) - s) / δ₂)
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hρ_one : ∀ s, u - δ₁ ≤ s → s ≤ v + δ₂ → ρ s = 1 := by
    intro s hs1 hs2
    have h1 : 1 ≤ (s - (u' + δ₁)) / δ₁ := by
      rw [le_div_iff₀ hδ₁]; dsimp only [δ₁] at hs1 ⊢; linarith
    have h2 : 1 ≤ ((v' - δ₂) - s) / δ₂ := by
      rw [le_div_iff₀ hδ₂]; dsimp only [δ₂] at hs2 ⊢; linarith
    simp only [ρ, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
      mul_one]
  have hρ_zero : ∀ s, s ≤ u' + δ₁ ∨ v' - δ₂ ≤ s → ρ s = 0 := by
    intro s hs
    rcases hs with h | h
    · have h1 : (s - (u' + δ₁)) / δ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁.le
      simp only [ρ, Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h2 : ((v' - δ₂) - s) / δ₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂.le
      simp only [ρ, Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  refine ⟨hloc hf0 hfh.1, hloc hh0 hfh.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => ρ (y 1) * φ y
  have hψ : IsChartTestFunction S ψ := by
    have hρy : ContDiff ℝ ∞ (fun y : PlaneCoord => ρ (y 1)) :=
      hρ_cd.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    refine ⟨fun m => (hρy.of_le (mod_cast le_top)).mul (hφ.1 m), hφ.2.1.mul_left, ?_⟩
    have hsupp_sub : Function.support ψ ⊆ {y : PlaneCoord | u' + δ₁ ≤ y 1 ∧ y 1 ≤ v' - δ₂} := by
      intro y hy
      by_contra hnot
      have hor : y 1 ≤ u' + δ₁ ∨ v' - δ₂ ≤ y 1 := by
        by_cases h1 : y 1 ≤ u' + δ₁
        · exact Or.inl h1
        · right
          by_contra h2
          exact hnot ⟨le_of_not_ge h1, le_of_not_ge h2⟩
      exact hy (by simp only [ψ, hρ_zero (y 1) hor, zero_mul])
    have hclosed : IsClosed {y : PlaneCoord | u' + δ₁ ≤ y 1 ∧ y 1 ≤ v' - δ₂} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
    have hts : tsupport ψ ⊆ {y : PlaneCoord | u' + δ₁ ≤ y 1 ∧ y 1 ≤ v' - δ₂} :=
      closure_minimal hsupp_sub hclosed
    intro y hy
    have h1 : u' + δ₁ ≤ y 1 ∧ y 1 ≤ v' - δ₂ := hts hy
    exact ⟨by linarith [h1.1, hδ₁], by linarith [h1.2, hδ₂]⟩
  have hstep := hfh.2.2 ψ hψ
  have hderiv_eq : ∀ y : PlaneCoord, u ≤ y 1 → y 1 ≤ v →
      fderiv ℝ ψ y (planeDir d) = fderiv ℝ φ y (planeDir d) := by
    intro y hy1 hy2
    have hnb : {z : PlaneCoord | u - δ₁ < z 1 ∧ z 1 < v + δ₂} ∈ 𝓝 y :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).mem_nhds
        ⟨by change u - δ₁ < y 1; linarith [hy1, hδ₁], by change y 1 < v + δ₂; linarith [hy2, hδ₂]⟩
    have hev : ψ =ᶠ[𝓝 y] φ := by
      filter_upwards [hnb] with z hz
      simp only [ψ, hρ_one (z 1) hz.1.le hz.2.le, one_mul]
    rw [hev.fderiv_eq]
  have hint1 : (∫ y in endStrip N, f y * fderiv ℝ φ y (planeDir d)) =
      ∫ y in S, f y * fderiv ℝ ψ y (planeDir d) := by
    rw [setIntegral_eq_of_compl_zero hSo.measurableSet (Seminorm.isOpen_endStrip' N).measurableSet hSU ?_]
    · refine setIntegral_congr_fun hSo.measurableSet fun y _ => ?_
      by_cases hyv : u ≤ y 1 ∧ y 1 ≤ v
      · rw [hderiv_eq y hyv.1 hyv.2]
      · have hor : y 1 < u ∨ v < y 1 := by
          by_contra h; push_neg at h; exact hyv h
        simp only [hf0 y hor, zero_mul]
    · intro y _ hyS
      have hor : y 1 < u ∨ v < y 1 := by
        by_contra h; push_neg at h; exact hyS ⟨lt_of_lt_of_le hu'u h.1, lt_of_le_of_lt h.2 hvv'⟩
      simp only [hf0 y hor, zero_mul]
  have hint2 : (∫ y in endStrip N, h y * φ y) = ∫ y in S, h y * ψ y := by
    rw [setIntegral_eq_of_compl_zero hSo.measurableSet (Seminorm.isOpen_endStrip' N).measurableSet hSU ?_]
    · refine setIntegral_congr_fun hSo.measurableSet fun y _ => ?_
      by_cases hyv : u ≤ y 1 ∧ y 1 ≤ v
      · simp only [ψ, hρ_one (y 1) (by linarith [hyv.1, hδ₁]) (by linarith [hyv.2, hδ₂]), one_mul]
      · have hor : y 1 < u ∨ v < y 1 := by
          by_contra h; push_neg at h; exact hyv h
        simp only [hh0 y hor, zero_mul]
    · intro y _ hyS
      have hor : y 1 < u ∨ v < y 1 := by
        by_contra h; push_neg at h; exact hyS ⟨lt_of_lt_of_le hu'u h.1, lt_of_le_of_lt h.2 hvv'⟩
      simp only [hh0 y hor, zero_mul]
  rw [hint1, hint2]
  exact hstep

private theorem iteratedDeriv_zero_outside {ψ : ℝ → ℝ} {u v : ℝ}
    (hsupp : ∀ s : ℝ, s < u ∨ v < s → ψ s = 0) (r : ℕ) (s : ℝ) (hs : s < u ∨ v < s) :
    iteratedDeriv r ψ s = 0 := by
  have hopen : IsOpen {t : ℝ | t < u ∨ v < t} :=
    (isOpen_Iio).union (isOpen_Ioi)
  have hev : ψ =ᶠ[𝓝 s] 0 := by
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact hsupp t ht
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_zero_fun]

private theorem cutoff_refShift_jet {n m : ℕ} {N g u v : ℝ}
    (hNu : N < u) (huv : u ≤ v) (hNv : N < 2 * g - v)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ s = 0)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) :
    FloerTailJet m N (fun y => ψ (y 1) • f (refShift g y))
      (fun i => axisMulJet ψ (fun ab y => (-1 : ℝ) ^ ab.2 * G i ab (refShift g y))) := by
  let u' : ℝ := (N + u) / 2
  let v' : ℝ := v + (2 * g - v - N) / 2
  have hNu' : N ≤ u' := by dsimp only [u']; linarith
  have hu'u : u' < u := by dsimp only [u']; linarith
  have hvv' : v < v' := by dsimp only [v']; linarith
  have hNv' : N < 2 * g - v' := by dsimp only [v']; linarith
  let S : Set PlaneCoord := {y : PlaneCoord | u' < y 1 ∧ y 1 < v'}
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hSref : refShift g '' S ⊆ endStrip N := by
    rintro _ ⟨y, hy, rfl⟩
    change N < 2 * g - y 1
    linarith [hy.2]
  let Gr : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    (-1 : ℝ) ^ ab.2 * G i ab (refShift g y)
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i => axisMulJet ψ (Gr i)
  have hH_zero : ∀ i ab y, y 1 < u ∨ v < y 1 → H i ab y = 0 := by
    intro i ab y hy
    unfold H axisMulJet
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [iteratedDeriv_zero_outside hψ_supp (ab.2 - j) (y 1) hy, mul_zero, zero_mul]
  have hGr_weak : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti S ab (fun y => f (refShift g y) i) (Gr i ab) := by
    intro i ab hab
    have hsub_open : IsOpen (refShift g '' S) := (refShiftIso g).toHomeomorph.isOpenMap S hSo
    have hres : chartWeakDerivMulti (refShift g '' S) ab (fun y => f y i) (G i ab) :=
      chartWeakDerivMulti_mono' hsub_open (Seminorm.isOpen_endStrip' N) hSref ab (hG i ab hab).1
    exact chartWeakDerivMulti_refShift hSo g ab hres
  have hH_weak_S : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti S ab (fun y => ψ (y 1) * f (refShift g y) i) (H i ab) := by
    intro i ab hab
    exact axisMulJet_weak hSo hψ (hGr_weak i) (mem_multiIndices_iff'.mp hab)
  have hH_weak : ∀ i (a b : ℕ), a + b ≤ m →
      chartWeakDerivMulti (endStrip N) (a, b) (fun y => ψ (y 1) * f (refShift g y) i) (H i (a, b)) := by
    intro i a b hab'
    induction a with
    | zero =>
      induction b with
      | zero =>
        have hS0 : ∀ᵐ y ∂volume.restrict S, ψ (y 1) * f (refShift g y) i = H i (0, 0) y :=
          hH_weak_S i (0, 0) (mem_multiIndices_iff'.2 (by omega))
        change ∀ᵐ y ∂volume.restrict (endStrip N), ψ (y 1) * f (refShift g y) i = H i (0, 0) y
        rw [ae_restrict_iff' hSo.measurableSet] at hS0
        rw [ae_restrict_iff' (Seminorm.isOpen_endStrip' N).measurableSet]
        filter_upwards [hS0] with y hy _
        by_cases hyS : y ∈ S
        · exact hy hyS
        · have hor : y 1 < u ∨ v < y 1 := by
            by_contra h; push_neg at h
            exact hyS ⟨lt_of_lt_of_le hu'u h.1, lt_of_le_of_lt h.2 hvv'⟩
          rw [hψ_supp (y 1) hor, zero_mul, hH_zero i (0, 0) y hor]
      | succ b ih =>
        have hstepS : chartWeakDeriv S (planeDir 1) (H i (0, b)) (H i (0, b + 1)) := by
          obtain ⟨h', hh', hd⟩ := hH_weak_S i (0, b + 1) (mem_multiIndices_iff'.2 (by omega))
          exact weakDeriv_congr_both' hSo (word_unique' hSo _ hh'
            (hH_weak_S i (0, b) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
        exact ⟨H i (0, b), ih (by omega),
          chartWeakDeriv_extend_strip hNu' hu'u huv hvv' 1 (hH_zero i (0, b))
            (hH_zero i (0, b + 1)) hstepS⟩
    | succ a ih =>
      have hstepS : chartWeakDeriv S (planeDir 0) (H i (a, b)) (H i (a + 1, b)) := by
        obtain ⟨h', hh', hd⟩ := hH_weak_S i (a + 1, b) (mem_multiIndices_iff'.2 (by omega))
        exact weakDeriv_congr_both' hSo (word_unique' hSo _ hh'
          (hH_weak_S i (a, b) (mem_multiIndices_iff'.2 (by omega)))) EventuallyEq.rfl hd
      exact ⟨H i (a, b), ih (by omega),
        chartWeakDeriv_extend_strip hNu' hu'u huv hvv' 0 (hH_zero i (a, b))
          (hH_zero i (a + 1, b)) hstepS⟩
  intro i ab hab
  have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
  refine ⟨hH_weak i ab.1 ab.2 hab', ?_, ?_⟩
  · intro y
    change H i ab (y + planeDir 0) = H i ab y
    unfold H axisMulJet Gr
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h1, refShift_add_dir0, (hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.1]
  · change AEStronglyMeasurable (H i ab) (volume.restrict (endStrip N))
    have hmS : AEStronglyMeasurable (H i ab) (volume.restrict S) := by
      unfold H axisMulJet Gr
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc : Continuous (fun y : PlaneCoord =>
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * (-1 : ℝ) ^ j) :=
        (continuous_const.mul (contDiff_iteratedDeriv_comp_proj hψ (ab.2 - j) 1).continuous).mul
          continuous_const
      have hmp_S : MeasurePreserving (refShift g) (volume.restrict S)
          (volume.restrict (refShift g '' S)) := by
        have hpre : refShift g ⁻¹' (refShift g '' S) = S :=
          Set.preimage_image_eq S (refShiftIso g).injective
        have := (refShift_measurePreserving g).restrict_preimage_emb
          (refShift_measurableEmbedding g) (refShift g '' S)
        rwa [hpre] at this
      have hmG : AEStronglyMeasurable (fun y => G i (ab.1, j) (refShift g y))
          (volume.restrict S) :=
        ((hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2.mono_set hSref).comp_measurePreserving hmp_S
      have heq : (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) *
          ((-1 : ℝ) ^ j * G i (ab.1, j) (refShift g y))) =
          fun y => ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * (-1 : ℝ) ^ j) *
            G i (ab.1, j) (refShift g y) := funext fun y => by ring
      rw [heq]
      exact hc.aestronglyMeasurable.mul hmG
    have hind : H i ab = S.indicator (H i ab) := by
      funext y
      by_cases hyS : y ∈ S
      · exact (Set.indicator_of_mem hyS _).symm
      · rw [Set.indicator_of_not_mem hyS]
        have hor : y 1 < u ∨ v < y 1 := by
          by_contra h; push_neg at h
          exact hyS ⟨lt_of_lt_of_le hu'u h.1, lt_of_le_of_lt h.2 hvv'⟩
        exact hH_zero i ab y hor
    rw [hind, aestronglyMeasurable_indicator_iff hSo.measurableSet,
      Measure.restrict_restrict hSo.measurableSet]
    exact hmS.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)

/-- Core reflected-and-shifted cutoff tail estimate:
for `supp ψ ⊆ [u, v]` with `N < u ≤ v` and `N < 2 * g - v`, and `|iteratedDeriv r ψ s| ≤ B` for
`r ≤ m`, the function `y ↦ ψ (y 1) • f (refShift g y)` has `IsFloerTail m δ N` and
`floerTailNorm m δ N ≤ (m + 1) * (2 ^ m * B) * Real.exp (2 * δ * (v - g)) * floerTailNorm m δ N f`. -/
theorem floerTailNorm_cutoff_refShift_le {n m : ℕ} {δ N g u v B : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hNu : N < u) (huv : u ≤ v) (hNv : N < 2 * g - v)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ s = 0)
    (hψB : ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ N (fun y => ψ (y 1) • f (refShift g y)) ∧
    floerTailNorm m δ N (fun y => ψ (y 1) • f (refShift g y)) ≤
      ((m + 1 : ℝ) * ((2 : ℝ) ^ m * B) * Real.exp (2 * δ * (v - g))) *
        floerTailNorm m δ N f := by
  let C : ℝ := (m + 1 : ℝ) * ((2 : ℝ) ^ m * B) * Real.exp (2 * δ * (v - g))
  refine floerTailNorm_le_of_jetPow (C := C) (by positivity) hf fun G hG => ?_
  let Gr : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    (-1 : ℝ) ^ ab.2 * G i ab (refShift g y)
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i => axisMulJet ψ (Gr i)
  have hH_zero : ∀ i ab y, y 1 < u ∨ v < y 1 → H i ab y = 0 := by
    intro i ab y hy
    unfold H axisMulJet
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [iteratedDeriv_zero_outside hψ_supp (ab.2 - j) (y 1) hy, mul_zero, zero_mul]
  have hH_jet : FloerTailJet m N (fun y => ψ (y 1) • f (refShift g y)) H :=
    cutoff_refShift_jet hNu huv hNv hψ hψ_supp hG
  refine ⟨H, hH_jet, ?_⟩
  -- Pointwise bound on `endPeriod N`
  set C0 : ℝ := ((2 : ℝ) ^ m * B) ^ 2 with hC0
  let Buv : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ u ≤ y 1 ∧ y 1 ≤ v}
  have hBuv_meas : MeasurableSet Buv :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))
  have hBuv_sub : Buv ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, le_trans hNu.le hy.2.2.1⟩
  have hBuv_ref_sub : refShift g '' Buv ⊆ endPeriod N := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy.1, hy.2.1, by simp only [refShift_one]; linarith [hy.2.2.2]⟩
  have hmp_Buv : MeasurePreserving (refShift g) (volume.restrict Buv)
      (volume.restrict (refShift g '' Buv)) := by
    have hpre : refShift g ⁻¹' (refShift g '' Buv) = Buv :=
      Set.preimage_image_eq Buv (refShiftIso g).injective
    have := (refShift_measurePreserving g).restrict_preimage_emb
      (refShift_measurableEmbedding g) (refShift g '' Buv)
    rwa [hpre] at this
  have hpt : ∀ (i : Fin n) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices m) (y : PlaneCoord),
      y ∈ Buv →
      (H i ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
        ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
          ∑ j ∈ Finset.range (ab.2 + 1),
            (G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1) := by
    intro i ab hab y hy
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    have hsq := sq_sum_le_card_mul_sum_sq' (Finset.range (ab.2 + 1))
      (fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * Gr i (ab.1, j) y)
    rw [Finset.card_range] at hsq
    have hcard : ((ab.2 + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show ab.2 + 1 ≤ m + 1 by omega)
    have hterm : ∑ j ∈ Finset.range (ab.2 + 1),
        ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * Gr i (ab.1, j) y) ^ 2 ≤
        C0 * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) (refShift g y)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch_le : (Nat.choose ab.2 j : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : Nat.choose ab.2 j ≤ 2 ^ ab.2 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj).trans_eq (Nat.sum_range_choose ab.2)
        exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcoef : ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)) ^ 2 ≤ C0 := by
        have habs : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)| ≤ (2 : ℝ) ^ m * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hch_le (hψB (ab.2 - j) (by omega) (y 1)) (abs_nonneg _) (by positivity)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hGr_sq : (Gr i (ab.1, j) y) ^ 2 = (G i (ab.1, j) (refShift g y)) ^ 2 := by
        dsimp only [Gr]
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
        norm_num
      calc ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1) * Gr i (ab.1, j) y) ^ 2
          = ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) ψ (y 1)) ^ 2 *
              (G i (ab.1, j) (refShift g y)) ^ 2 := by rw [← hGr_sq]; ring
        _ ≤ C0 * (G i (ab.1, j) (refShift g y)) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hexp_le : Real.exp (2 * δ * y 1) ≤
        Real.exp (4 * δ * (v - g)) * Real.exp (2 * δ * (refShift g y) 1) := by
      rw [← Real.exp_add, refShift_one]
      refine Real.exp_le_exp.mpr ?_
      have hv_le : y 1 ≤ v := hy.2.2.2
      nlinarith
    have hcomb : (H i ab y) ^ 2 ≤
        ((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) (refShift g y)) ^ 2 :=
      (hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hterm (by positivity))
    calc (H i ab y) ^ 2 * Real.exp (2 * δ * y 1)
        ≤ (((m + 1 : ℝ) * C0) * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) (refShift g y)) ^ 2) *
            (Real.exp (4 * δ * (v - g)) * Real.exp (2 * δ * (refShift g y) 1)) :=
          mul_le_mul hcomb hexp_le (Real.exp_pos _).le (by positivity)
      _ = ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
            ∑ j ∈ Finset.range (ab.2 + 1),
              (G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  unfold floerTailJetPow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let I : ℕ × ℕ → ℝ≥0∞ := fun cd =>
    ∫⁻ z in endPeriod N, ENNReal.ofReal ((G i cd z) ^ 2 * Real.exp (2 * δ * z 1))
  have h1 : ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
      ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
        ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j) := by
    intro ab hab
    have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
    -- Restrict integral from `endPeriod N` to `Buv` (since `H = 0` outside `Buv`)
    have hres_Buv : (∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))) =
        ∫⁻ y in Buv, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      rw [← lintegral_indicator hBuv_meas, ← lintegral_indicator (measurableSet_endPeriod N)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Buv
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hBuv_sub hy)]
      · rw [Set.indicator_of_not_mem hy]
        by_cases hyp : y ∈ endPeriod N
        · rw [Set.indicator_of_mem hyp]
          have hor : y 1 < u ∨ v < y 1 := by
            by_contra h; push_neg at h
            exact hy ⟨hyp.1, hyp.2.1, h.1, h.2⟩
          rw [hH_zero i ab y hor]; simp
        · rw [Set.indicator_of_not_mem hyp]
    rw [hres_Buv]
    have hBuv_ref_strip : refShift g '' Buv ⊆ endStrip N := by
      rintro _ ⟨y, hy, rfl⟩
      change N < 2 * g - y 1
      linarith [hy.2.2.2]
    have hm_each : ∀ j ∈ Finset.range (ab.2 + 1),
        AEMeasurable (fun y => ENNReal.ofReal
          ((G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1)))
          (volume.restrict Buv) := by
      intro j hj
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmG := ((hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2.mono_set
        hBuv_ref_strip).comp_measurePreserving hmp_Buv
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hmG.aemeasurable.pow_const 2).mul (Real.continuous_exp.comp
          (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
            (refShiftIso g).continuous))).measurable.aemeasurable)
    have hle_ae : (fun y => ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        ≤ᵐ[volume.restrict Buv]
        fun y => ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
          ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal
            ((G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1)) := by
      filter_upwards [ae_restrict_mem hBuv_meas] with y hy
      calc ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ENNReal.ofReal (((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
              ∑ j ∈ Finset.range (ab.2 + 1),
                (G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1)) :=
            ENNReal.ofReal_le_ofReal (hpt i ab hab y hy)
        _ = ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
              ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal
                ((G i (ab.1, j) (refShift g y)) ^ 2 * Real.exp (2 * δ * (refShift g y) 1)) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le]
    refine (lintegral_mono_ae hle_ae).trans ?_
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_sum _ hm_each), lintegral_finset_sum' _ hm_each]
    refine mul_le_mul_left' (Finset.sum_le_sum fun j hj => ?_) _
    rw [hmp_Buv.lintegral_comp_emb (refShift_measurableEmbedding g)
      (fun z => ENNReal.ofReal ((G i (ab.1, j) z) ^ 2 * Real.exp (2 * δ * z 1)))]
    exact lintegral_mono_set hBuv_ref_sub
  calc ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      ≤ ∑ ab ∈ chartMultiIndices m,
          ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
            ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j) := Finset.sum_le_sum h1
    _ = ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
          ∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((m + 1 : ℝ) * C0 * Real.exp (4 * δ * (v - g))) *
          (ENNReal.ofReal (m + 1 : ℝ) * ∑ cd ∈ chartMultiIndices m, I cd) := by
        refine mul_le_mul_left' ?_ _
        have hcount :
            (∑ ab ∈ chartMultiIndices m, ∑ j ∈ Finset.range (ab.2 + 1), I (ab.1, j)) ≤
            ∑ ab ∈ chartMultiIndices m, ∑ cd ∈ chartMultiIndices m,
              if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp hab
          have hsub : (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)) ⊆
              chartMultiIndices m := by
            intro cd hcd
            rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
            exact mem_multiIndices_iff'.2 (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)
          have hinj : Set.InjOn (fun j : ℕ => (ab.1, j)) (Finset.range (ab.2 + 1)) :=
            fun _ _ _ _ h => (Prod.mk.inj h).2
          rw [← Finset.sum_image (f := I) (fun _ hj1 _ hj2 h => hinj hj1 hj2 h)]
          calc ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)), I cd
              = ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)),
                  if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 := by
                refine Finset.sum_congr rfl fun cd hcd => ?_
                rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
                have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                simp only [true_and, hjb, ↓reduceIte]
            _ ≤ ∑ cd ∈ chartMultiIndices m, if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0 :=
                Finset.sum_le_sum_of_subset hsub
        refine hcount.trans ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun cd hcd => ?_
        have hcd' : cd.1 + cd.2 ≤ m := mem_multiIndices_iff'.mp hcd
        have hfilt : (∑ ab ∈ chartMultiIndices m, if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then I cd else 0) =
            (((chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2)).card : ℝ≥0∞) * I cd := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hfilt]
        refine mul_le_mul_right' ?_ _
        have hcard_le : ((chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2)).card ≤ m + 1 := by
          have hsub : (chartMultiIndices m).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2) ⊆
              (Finset.range (m + 1)).image (fun b => (cd.1, b)) := by
            intro ab hab
            rcases Finset.mem_filter.mp hab with ⟨habM, h1, _⟩
            have hab' : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.mp habM
            exact Finset.mem_image.mpr ⟨ab.2, Finset.mem_range.mpr (by omega), Prod.ext h1 rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
        exact card_le_ofReal_succ _ m hcard_le
    _ = ENNReal.ofReal (C ^ 2) * ∑ cd ∈ chartMultiIndices m, I cd := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [C, C0]
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (2 * δ * (v - g)) = 4 * δ * (v - g) := by push_cast; ring
        rw [h2]
        ring

end ReflectedCutoff

section TailTruncationDecay

/-- Tail truncation bound: if `ψ` is supported in `[u, ∞)` with `N ≤ u`, then
`floerTailNorm m δ N (fun y => ψ (y 1) • f y)` is bounded by the tail jet integral over `endPeriod u`. -/
theorem floerTailNorm_axisMul_supp_le {n m : ℕ} {δ N u B : ℝ}
    (hB : 0 ≤ B) (hNu : N ≤ u)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ s : ℝ, s < u → ψ s = 0)
    (hψB : ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) (hfin : floerTailJetPow m δ N G < ⊤) :
    IsFloerTail m δ N (fun y => ψ (y 1) • f y) ∧
    (floerTailNorm m δ N (fun y => ψ (y 1) • f y)) ^ 2 ≤
      (((m + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ m * B) ^ 2) *
        (floerTailJetPow m δ u G).toReal := by
  have h1 := axisMulJet_tail (δ := δ) (N := N) hB hψ (fun r hr s _ => hψB r hr s) hG
  have hgtail : IsFloerTail m δ N (fun y => ψ (y 1) • f y) :=
    ⟨_, h1.1, lt_of_le_of_lt h1.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
  refine ⟨hgtail, ?_⟩
  -- Restrict each integral in `floerTailJetPow m δ N (axisMulJet ψ G)` to `endPeriod u`
  have hzero : ∀ i ab y, y 1 < u → axisMulJet ψ (G i) ab y = 0 := by
    intro i ab y hy
    unfold axisMulJet
    refine Finset.sum_eq_zero fun j _ => ?_
    have hopen : IsOpen (Set.Iio u) := isOpen_Iio
    have hev : ψ =ᶠ[𝓝 (y 1)] 0 := by
      filter_upwards [hopen.mem_nhds hy] with s hs
      exact hψ_supp s hs
    rw [hev.iteratedDeriv_eq (ab.2 - j), iteratedDeriv_zero_fun, mul_zero, zero_mul]
  have hjet_u : FloerTailJet m u f G := fun i ab hab =>
    ⟨chartWeakDerivMulti_mono' (Seminorm.isOpen_endStrip' u) (Seminorm.isOpen_endStrip' N)
      (fun y hy => lt_of_le_of_lt hNu hy) ab (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_set (fun y hy => lt_of_le_of_lt hNu hy)⟩
  have hpow_eq : floerTailJetPow m δ N (fun i => axisMulJet ψ (G i)) =
      floerTailJetPow m δ u (fun i => axisMulJet ψ (G i)) := by
    unfold floerTailJetPow
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab _ => ?_
    have hsub : endPeriod u ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, le_trans hNu hy.2.2⟩
    rw [← lintegral_indicator (measurableSet_endPeriod N),
      ← lintegral_indicator (measurableSet_endPeriod u)]
    refine lintegral_congr fun y => ?_
    by_cases hyu : y ∈ endPeriod u
    · rw [Set.indicator_of_mem hyu, Set.indicator_of_mem (hsub hyu)]
    · rw [Set.indicator_of_not_mem hyu]
      by_cases hyN : y ∈ endPeriod N
      · rw [Set.indicator_of_mem hyN]
        have hlt : y 1 < u := by
          by_contra h; push_neg at h
          exact hyu ⟨hyN.1, hyN.2.1, h⟩
        dsimp only
        rw [hzero i ab y hlt]; simp
      · rw [Set.indicator_of_not_mem hyN]
  have h2 := (axisMulJet_tail (δ := δ) (N := u) hB hψ (fun r hr s _ => hψB r hr s) hjet_u).2
  have hfin_u : floerTailJetPow m δ u G < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    unfold floerTailJetPow
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
      lintegral_mono_set (fun y hy => ⟨hy.1, hy.2.1, le_trans hNu hy.2.2⟩)
  refine floerTailNorm_le_jet h1.1 (mul_nonneg (by positivity) ENNReal.toReal_nonneg) ?_
  rw [hpow_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_u.ne]
  exact h2

/-- For any fixed `G` with `floerTailJetPow m δ N G < ⊤`, `(floerTailJetPow m δ u G).toReal → 0`
as `u → ∞`. -/
theorem tendsto_floerTailJetPow_toReal_atTop {n m : ℕ} {δ N : ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hmeas : ∀ i, ∀ ab ∈ chartMultiIndices m,
      AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N)))
    (hfin : floerTailJetPow m δ N G < ⊤) :
    Tendsto (fun u : ℝ => (floerTailJetPow m δ u G).toReal) atTop (𝓝 0) := by
  have hsub_meas : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) :=
    restrict_endPeriod_le_endStrip N
  have hterm : ∀ i, ∀ ab ∈ chartMultiIndices m,
      Tendsto (fun u : ℝ =>
        (∫⁻ y in endPeriod u, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))).toReal)
        atTop (𝓝 0) := by
    intro i ab hab
    let g : PlaneCoord → ℝ := fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)
    have hg_nn : ∀ y, 0 ≤ g y := fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hg_meas : AEStronglyMeasurable g (volume.restrict (endPeriod N)) :=
      (((hmeas i ab hab).mono_measure hsub_meas).pow 2).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable
    have hg_fin : (∫⁻ y in endPeriod N, ENNReal.ofReal (g y)) < ⊤ := by
      refine lt_of_le_of_lt ?_ hfin
      unfold floerTailJetPow
      have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal (g y)) ≤
          ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) hab
      have h2 : (∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ i' : Fin n, ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact h1.trans h2
    have hg_int : IntegrableOn g (endPeriod N) volume :=
      ⟨hg_meas, by
        simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal (hg_nn _)] using hg_fin⟩
    have hdom : Tendsto (fun u : ℝ => ∫ y in endPeriod N, (endPeriod u).indicator g y) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in endPeriod N, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hg_int.norm ?_
      · exact Eventually.of_forall fun u => hg_meas.indicator (measurableSet_endPeriod u)
      · exact Eventually.of_forall fun u => Eventually.of_forall fun y => by
          by_cases hy : y ∈ endPeriod u
          · simp only [Set.indicator_of_mem hy, le_refl]
          · simp only [Set.indicator_of_not_mem hy, norm_zero, norm_nonneg]
      · refine Eventually.of_forall fun y => ?_
        refine tendsto_atTop_of_eventually_const (i₀ := y 1 + 1) fun u hu => ?_
        have hnot : y ∉ endPeriod u := fun hy => by linarith [hy.2.2]
        exact Set.indicator_of_not_mem hnot g
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop N] with u hu
    have hsub : endPeriod u ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, le_trans hu hy.2.2⟩
    rw [MeasureTheory.integral_indicator (measurableSet_endPeriod u),
      Measure.restrict_restrict (measurableSet_endPeriod u), Set.inter_eq_left.mpr hsub]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) (hg_meas.mono_set hsub)]
  have hsum : Tendsto (fun u : ℝ => ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod u, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))).toReal)
      atTop (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      tendsto_finset_sum (chartMultiIndices m) fun ab hab => hterm i ab hab
    simpa only [Finset.sum_const_zero] using h
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop N] with u hu
  have hsub : endPeriod u ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, le_trans hu hy.2.2⟩
  have hfin_each : ∀ i, ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod u, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≠ ⊤ := by
    intro i ab hab
    have hle : (∫⁻ y in endPeriod u, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        floerTailJetPow m δ N G := by
      unfold floerTailJetPow
      have h0 : (∫⁻ y in endPeriod u, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        lintegral_mono_set hsub
      have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) hab
      have h2 : (∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ i' : Fin n, ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact (h0.trans h1).trans h2
    exact (lt_of_le_of_lt hle hfin).ne
  unfold floerTailJetPow
  rw [ENNReal.toReal_sum fun i _ => (ENNReal.sum_lt_top.mpr fun ab hab => (hfin_each i ab hab).lt_top).ne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum fun ab hab => hfin_each i ab hab]

end TailTruncationDecay

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
