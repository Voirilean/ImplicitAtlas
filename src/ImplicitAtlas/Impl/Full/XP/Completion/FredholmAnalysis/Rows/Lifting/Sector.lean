import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Represent
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic

/-! Pardon, arXiv:1309.2370v6, B.4 and C.4: on a sector of the disc which reaches the unit circle,
functions of the end pulled back by a branch of the logarithm are of class `W^{k,2}`.  The chain
rule is iterated on expressions "smooth coefficient times a jet entry composed with the branch". -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

open ImplicitAtlas.Full.EL MeasureTheory Set Metric Filter
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakPullback weakMultiplier)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (exponentTwo memLp_of_lintegral_sq)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (IsWordJet jet_aesm word_x word_y)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (weak_restrict)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak extWd_comm extMem_idx extTest_fderiv)
open scoped ENNReal Topology ContDiff

variable {dir : EndDirection} {N : ℝ}

/-- Expressions of order `n`: smooth coefficients times jet entries composed with `Q`. -/
inductive Tm (Ω : Set PlaneCoord) (Q : PlaneCoord → PlaneCoord)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : ℕ → (PlaneCoord → ℝ) → Prop
  | smooth (n : ℕ) (a : PlaneCoord → ℝ) (ha : ∀ r : ℕ, ContDiffOn ℝ r a Ω) : Tm Ω Q G n a
  | term (n : ℕ) (a : PlaneCoord → ℝ) (ha : ∀ r : ℕ, ContDiffOn ℝ r a Ω) (m : ℕ × ℕ)
      (hm : m.1 + m.2 ≤ n) : Tm Ω Q G n (fun z => a z * G m (Q z))
  | add (n : ℕ) (f g : PlaneCoord → ℝ) : Tm Ω Q G n f → Tm Ω Q G n g →
      Tm Ω Q G n (fun z => f z + g z)

theorem weakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun φ hφ => ?_⟩
  have hd := extTest_fderiv hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

/-- Both partial derivatives of the jet entries. -/
theorem jet_partials {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : IsWordJet U k f G) :
    ∀ a b : ℕ, a + b + 1 ≤ k → chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) ∧
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  have hx : ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := fun a b h =>
    hG.step hU (extMem_idx.mpr (show a + b ≤ k by omega))
      (extMem_idx.mpr (show a + 1 + b ≤ k by omega)) (word_x (a, b))
  have hy : ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
    intro a
    induction a with
    | zero =>
      intro b h
      exact hG.step hU (extMem_idx.mpr (show 0 + b ≤ k by omega))
        (extMem_idx.mpr (show 0 + (b + 1) ≤ k by omega)) (word_y (0, b) rfl)
    | succ a ih =>
      intro b h
      exact extWd_comm (hx a b (by omega)) (ih b (by omega)) (hx a (b + 1) (by omega))
  exact fun a b h => ⟨hx a b h, hy a b h⟩

section Sector

variable {k : ℕ} {g : PlaneCoord → ℝ} (E : EndRep dir N k g) (b : Branch dir N)
  {S : Set PlaneCoord} (hS : IsOpen S) (hSc : IsCompact (closure S)) (hSd : closure S ⊆ b.dom)
  (hS1 : S ⊆ bubbleDisc)

include hS hSc hSd hS1

theorem sector_memLp_comp (hk : 1 ≤ k) {m : ℕ × ℕ} (hm : m ∈ chartMultiIndices k) :
    Memℒp (fun z => E.G m (b.map z)) 2 (volume.restrict S) := by
  have hSdom : S ⊆ b.dom := subset_closure.trans hSd
  have hSo := (dir.region N).isOpen_strip
  have hmap : MapsTo b.map S (dir.region N).strip := fun z hz =>
    b.mapsTo_strip (hSdom hz) (hS1 hz)
  have hP1 : Differentiable ℝ (bubbleParam dir N) :=
    (contDiff_bubbleParam dir N 1).differentiable (by norm_num)
  have hmeas := jet_aesm hSo E.jet hk hm
  set G' := hmeas.mk (E.G m) with hG'
  have hae : (fun z => E.G m (b.map z)) =ᵐ[volume.restrict S] fun z => G' (b.map z) := by
    have h := hmeas.ae_eq_mk
    rw [Filter.EventuallyEq, ae_restrict_iff' hSo.measurableSet, ae_iff] at h
    rw [Filter.EventuallyEq, ae_restrict_iff' hS.measurableSet, ae_iff]
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hP1.differentiableOn h)
    intro z hz
    rw [mem_setOf_eq, Classical.not_imp] at hz
    refine ⟨b.map z, ?_, b.right_inv z (hSdom hz.1)⟩
    rw [mem_setOf_eq, Classical.not_imp]
    exact ⟨hmap hz.1, hz.2⟩
  have haesm : AEStronglyMeasurable (fun z => E.G m (b.map z)) (volume.restrict S) := by
    refine AEStronglyMeasurable.congr ?_ hae.symm
    exact (hmeas.stronglyMeasurable_mk.measurable.comp_aemeasurable
      (((b.smooth 0).continuousOn.mono hSdom).aemeasurable hS.measurableSet)).aestronglyMeasurable
  refine memLp_of_lintegral_sq haesm ?_
  have hopen : IsOpen (b.map '' S) := (b.hasInverse hS hSdom).1
  have hinv : ∀ y ∈ b.map '' S, b.map (bubbleParam dir N y) = y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [b.right_inv z (hSdom hz)]
  have himg : bubbleParam dir N '' (b.map '' S) = S := by
    rw [image_image]
    exact (image_congr fun z hz => b.right_inv z (hSdom hz)).trans (image_id' S)
  have hinj : InjOn (bubbleParam dir N) (b.map '' S) := fun y hy y' hy' h => by
    rw [← hinv y hy, ← hinv y' hy', h]
  have hcomp : IsCompact (b.map '' closure S) :=
    hSc.image_of_continuousOn ((b.smooth 0).continuousOn.mono hSd)
  have hdet : Continuous fun y => (fderiv ℝ (bubbleParam dir N) y).det :=
    ContinuousLinearMap.continuous_det.comp
      ((contDiff_bubbleParam dir N 1).continuous_fderiv (by norm_num))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hdet.continuousOn
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hopen.measurableSet
    (fun y _ => (hP1 y).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun z => (‖E.G m (b.map z)‖₊ : ℝ≥0∞) ^ (2 : ℝ))
  rw [himg] at hcv
  rw [hcv]
  have hle : ∫⁻ y in b.map '' S, ENNReal.ofReal |(fderiv ℝ (bubbleParam dir N) y).det| *
        (‖E.G m (b.map (bubbleParam dir N y))‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      ∫⁻ y in b.map '' S, ENNReal.ofReal M * (‖E.G m y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    refine lintegral_mono_ae ((ae_restrict_iff' hopen.measurableSet).2
      (Eventually.of_forall fun y hy => ?_))
    rw [hinv y hy]
    refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
    rw [← Real.norm_eq_abs]
    exact hM y (image_subset _ subset_closure hy)
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hsub : b.map '' S ⊆ (dir.region N).strip := hmap.image_subset
  have hbox : ∀ y ∈ b.map '' S, -2 ≤ y 0 ∧ y 0 < 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have h := abs_le.1 (b.bound z (hSdom hz))
    constructor <;> linarith [h.1, h.2]
  refine lt_of_le_of_lt (lintegral_box_le (h := fun y => (‖E.G m y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
    ((E.reduce m hm).mono fun y hy => by simp only [hy]) hsub hbox) ?_
  exact ENNReal.mul_lt_top (by norm_num) (E.sq m hm)

theorem sector_memLp (hk : 1 ≤ k) {n : ℕ} {f : PlaneCoord → ℝ} (hf : Tm b.dom b.map E.G n f)
    (hn : n ≤ k) : Memℒp f 2 (volume.restrict S) := by
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hSc.measure_lt_top⟩
  induction hf with
  | smooth a ha =>
    have hac : ContinuousOn a (closure S) := (ha 0).continuousOn.mono hSd
    obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hac
    exact Memℒp.of_bound ((hac.mono subset_closure).aestronglyMeasurable hS.measurableSet) M
      ((ae_restrict_iff' hS.measurableSet).2
        (Eventually.of_forall fun z hz => hM z (subset_closure hz)))
  | term a ha m hm =>
    have hac : ContinuousOn a (closure S) := (ha 0).continuousOn.mono hSd
    obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hac
    have hG := sector_memLp_comp E b hS hSc hSd hS1 hk
      (extMem_idx.mpr (hm.trans hn) : m ∈ chartMultiIndices k)
    refine Memℒp.of_le_mul (c := M) hG
      (((hac.mono subset_closure).aestronglyMeasurable hS.measurableSet).mul
        hG.aestronglyMeasurable)
      ((ae_restrict_iff' hS.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z (subset_closure hz)) (norm_nonneg _)
  | add f g _ _ ih1 ih2 => exact ih1.add ih2

theorem sector_comp_deriv {m : ℕ × ℕ} (hm : m.1 + m.2 + 1 ≤ k) (v : PlaneCoord) :
    chartWeakDeriv S v (fun z => E.G m (b.map z)) (fun z =>
      (fderiv ℝ b.map z v) 0 * E.G (m.1 + 1, m.2) (b.map z) +
        (fderiv ℝ b.map z v) 1 * E.G (m.1, m.2 + 1) (b.map z)) := by
  have hk : 1 ≤ k := by omega
  have hSdom : S ⊆ b.dom := subset_closure.trans hSd
  have hSo := (dir.region N).isOpen_strip
  have hQs : ∀ r : ℕ, ContDiffOn ℝ r b.map S := fun r => (b.smooth r).mono hSdom
  have hmap : MapsTo b.map S (dir.region N).strip := fun z hz =>
    b.mapsTo_strip (hSdom hz) (hS1 hz)
  have hmem : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ k → Memℒp (fun z => E.G p (b.map z)) 2
      (volume.restrict S) := fun p hp =>
    sector_memLp_comp E b hS hSc hSd hS1 hk (extMem_idx.mpr hp)
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hSc.measure_lt_top⟩
  have hloc : ∀ h : PlaneCoord → ℝ, Memℒp h 2 (volume.restrict S) →
      LocallyIntegrableOn h S volume := by
    intro h hh
    have hi : IntegrableOn h S volume := hh.integrable (by norm_num)
    exact hi.locallyIntegrableOn
  have hcoef : ∀ i : Fin 2, Tm b.dom b.map E.G 0 (fun z => (fderiv ℝ b.map z v) i) := by
    intro i
    refine Tm.smooth 0 _ fun r => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (((b.smooth (r + 1)).fderiv_of_isOpen b.isOpen_dom (by exact_mod_cast le_rfl)).clm_apply
        contDiffOn_const)
  have hbd : ∀ i : Fin 2, ∀ p : ℕ × ℕ, p.1 + p.2 ≤ k →
      Memℒp (fun z => (fderiv ℝ b.map z v) i * E.G p (b.map z)) 2 (volume.restrict S) := by
    intro i p hp
    have hc : ContinuousOn (fun z => (fderiv ℝ b.map z v) i) (closure S) := by
      have h : ContDiffOn ℝ (0 : ℕ) (fun z => (fderiv ℝ b.map z v) i) b.dom :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
          (((b.smooth 1).fderiv_of_isOpen b.isOpen_dom (by norm_num)).clm_apply contDiffOn_const)
      exact h.continuousOn.mono hSd
    obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hc
    refine Memℒp.of_le_mul (c := M) (hmem p hp)
      (((hc.mono subset_closure).aestronglyMeasurable hS.measurableSet).mul
        (hmem p hp).aestronglyMeasurable)
      ((ae_restrict_iff' hS.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z (subset_closure hz)) (norm_nonneg _)
  refine ⟨hloc _ (hmem m (by omega)), hloc _ ((hbd 0 (m.1 + 1, m.2)
    (show m.1 + 1 + m.2 ≤ k by omega)).add (hbd 1 (m.1, m.2 + 1)
      (show m.1 + (m.2 + 1) ≤ k by omega))), fun φ hφ => ?_⟩
  obtain ⟨W, hW, hKW, hWS, hWc⟩ := exists_open_between_and_isCompact_closure hφ.2.1 hS hφ.2.2
  have hWsub : W ⊆ S := subset_closure.trans hWS
  set O : Set PlaneCoord := (dir.region N).strip ∩ {y | -(3 / 2) < y 0 ∧ y 0 < 3 / 2} with hO
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hOo : IsOpen O := hSo.inter
    ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const))
  have hQW : IsCompact (b.map '' closure W) :=
    hWc.image_of_continuousOn ((b.smooth 0).continuousOn.mono (hWS.trans hSdom))
  have hQO : b.map '' closure W ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have h := abs_le.1 (b.bound z (hSdom (hWS hz)))
    refine ⟨hmap (hWS hz), ?_, ?_⟩ <;> linarith [h.1, h.2]
  obtain ⟨V', hV', hQV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure hQW hOo hQO
  have hVs : V' ⊆ (dir.region N).strip := (subset_closure.trans hVO).trans inter_subset_left
  have hVbox : ∀ y ∈ V', -2 ≤ y 0 ∧ y 0 < 2 := fun y hy => by
    have h := (hVO (subset_closure hy)).2
    constructor <;> linarith [h.1, h.2]
  have hVmem : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ k → Memℒp (E.G p) 2 (volume.restrict V') := by
    intro p hp
    have hp' : p ∈ chartMultiIndices k := extMem_idx.mpr hp
    refine memLp_of_lintegral_sq ((jet_aesm hSo E.jet hk hp').mono_measure
      (Measure.restrict_mono hVs le_rfl)) (lt_of_le_of_lt
        (lintegral_box_le (h := fun y => (‖E.G p y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
          ((E.reduce p hp').mono fun y hy => by simp only [hy]) hVs hVbox)
        (ENNReal.mul_lt_top (by norm_num) (E.sq p hp')))
  have hpart := jet_partials hSo E.jet m.1 m.2 hm
  set h2 : Fin 2 → PlaneCoord → ℝ := ![E.G (m.1 + 1, m.2), E.G (m.1, m.2 + 1)] with hh2
  have res := weakPullback S (dir.region N).strip hS hSo b.map hQs hmap (b.hasInverse hS hSdom)
    W hW ⟨hWc, hWS⟩ V' hV' ⟨hVc, hVO.trans inter_subset_left⟩ (mapsTo'.2 hQV) 2 exponentTwo
    (E.G m) h2 (hVmem m (by omega)) (fun i => by
      fin_cases i
      · exact ⟨weak_restrict hSo hV' hVs hpart.1,
          hVmem (m.1 + 1, m.2) (show m.1 + 1 + m.2 ≤ k by omega)⟩
      · exact ⟨weak_restrict hSo hV' hVs hpart.2,
          hVmem (m.1, m.2 + 1) (show m.1 + (m.2 + 1) ≤ k by omega)⟩) v
  have hφW : IsChartTestFunction W φ := ⟨hφ.1, hφ.2.1, hKW⟩
  have key := res.2.2 φ hφW
  simp only [Fin.sum_univ_two, hh2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at key
  have hswap : ∀ F : PlaneCoord → ℝ, (∀ x ∉ tsupport φ, F x = 0) →
      ∫ x in S, F x = ∫ x in W, F x := by
    intro F hF
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hφ.2.2 h),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hKW h)]
  rw [hswap _ fun x hx => by
      have h1 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_nmem_tsupport fun hc => hx (tsupport_fderiv_subset ℝ hc)
      rw [h1, ContinuousLinearMap.zero_apply, mul_zero],
    hswap _ fun x hx => by rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]]
  exact key

theorem sector_deriv {n : ℕ} {f : PlaneCoord → ℝ} (hf : Tm b.dom b.map E.G n f)
    (hn : n + 1 ≤ k) (v : PlaneCoord) :
    ∃ f', Tm b.dom b.map E.G (n + 1) f' ∧ chartWeakDeriv S v f f' := by
  have hSdom : S ⊆ b.dom := subset_closure.trans hSd
  have hsm : ∀ a : PlaneCoord → ℝ, (∀ r : ℕ, ContDiffOn ℝ r a b.dom) →
      ∀ r : ℕ, ContDiffOn ℝ r (fun z => fderiv ℝ a z v) b.dom := fun a ha r =>
    ((ha (r + 1)).fderiv_of_isOpen b.isOpen_dom (by exact_mod_cast le_rfl)).clm_apply
      contDiffOn_const
  induction hf with
  | smooth a ha =>
    exact ⟨_, Tm.smooth _ _ (hsm a ha), extClassical_weak hS ((ha 1).mono hSdom)⟩
  | term a ha m hm =>
    have hc : ∀ i : Fin 2, ∀ r : ℕ, ContDiffOn ℝ r (fun z => (fderiv ℝ b.map z v) i) b.dom :=
      fun i r => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (((b.smooth (r + 1)).fderiv_of_isOpen b.isOpen_dom (by exact_mod_cast le_rfl)).clm_apply
          contDiffOn_const)
    have h := sector_comp_deriv E b hS hSc hSd hS1 (m := m) (by omega) v
    have hmul := weakMultiplier S hS v a _ _ (fun r => (ha r).mono hSdom) h
    have t0 : Tm b.dom b.map E.G (n + 1)
        (fun z => (a z * (fderiv ℝ b.map z v) 0) * E.G (m.1 + 1, m.2) (b.map z)) :=
      Tm.term _ _ (fun r => (ha r).mul (hc 0 r)) (m.1 + 1, m.2) (show m.1 + 1 + m.2 ≤ n + 1 by omega)
    have t1 : Tm b.dom b.map E.G (n + 1)
        (fun z => (a z * (fderiv ℝ b.map z v) 1) * E.G (m.1, m.2 + 1) (b.map z)) :=
      Tm.term _ _ (fun r => (ha r).mul (hc 1 r)) (m.1, m.2 + 1) (show m.1 + (m.2 + 1) ≤ n + 1 by omega)
    have t2 : Tm b.dom b.map E.G (n + 1) (fun z => fderiv ℝ a z v * E.G m (b.map z)) :=
      Tm.term _ _ (hsm a ha) m (by omega)
    refine ⟨_, Tm.add _ _ _ (Tm.add _ _ _ t0 t1) t2, ?_⟩
    have e : (fun x => a x * ((fderiv ℝ b.map x v) 0 * E.G (m.1 + 1, m.2) (b.map x) +
          (fderiv ℝ b.map x v) 1 * E.G (m.1, m.2 + 1) (b.map x)) +
          E.G m (b.map x) * (fderiv ℝ a x) v) =
        fun z => ((a z * (fderiv ℝ b.map z v) 0) * E.G (m.1 + 1, m.2) (b.map z) +
          (a z * (fderiv ℝ b.map z v) 1) * E.G (m.1, m.2 + 1) (b.map z)) +
          fderiv ℝ a z v * E.G m (b.map z) := by
      funext x
      ring
    rw [← e]
    exact hmul
  | add f g _ _ ih1 ih2 =>
    obtain ⟨f', hf', d1⟩ := ih1
    obtain ⟨g', hg', d2⟩ := ih2
    exact ⟨_, Tm.add _ _ _ hf' hg', weakDeriv_add hS d1 d2⟩

/-- Expressions of order zero are of class `W^{k,2}` on the sector. -/
theorem sector_sobolev (hk : 1 ≤ k) {f : PlaneCoord → ℝ} (hf : Tm b.dom b.map E.G 0 f) :
    IsChartSobolev S k 2 f := by
  have word : ∀ w : List PlaneCoord, w.length ≤ k →
      ∃ h, Tm b.dom b.map E.G w.length h ∧ chartWeakDerivWord S w f h := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨f, hf, EventuallyEq.refl _ _⟩
    | cons v w ih =>
      intro hl
      rw [List.length_cons] at hl
      obtain ⟨h, ht, hw⟩ := ih (by omega)
      obtain ⟨h', ht', hd⟩ := sector_deriv E b hS hSc hSd hS1 ht hl v
      exact ⟨h', ht', h, hw, hd⟩
  have hlen : ∀ ab : ℕ × ℕ, (chartDirectionWord ab).length = ab.1 + ab.2 := fun ab => by
    simp [chartDirectionWord]
  have ex : ∀ ab : ℕ × ℕ, ∃ h : PlaneCoord → ℝ, ab ∈ chartMultiIndices k →
      chartWeakDerivMulti S ab f h ∧ Memℒp h 2 (volume.restrict S) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices k
    · have hl : (chartDirectionWord ab).length ≤ k := (hlen ab).le.trans (extMem_idx.mp hab)
      obtain ⟨h, ht, hw⟩ := word _ hl
      exact ⟨h, fun _ => ⟨hw, sector_memLp E b hS hSc hSd hS1 hk ht hl⟩⟩
    · exact ⟨0, fun h => absurd h hab⟩
  choose H hH using ex
  exact ⟨H, fun ab hab => hH ab hab⟩

end Sector

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
