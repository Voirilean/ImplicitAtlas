import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover

/-!
# Contraction Estimate Helpers (`StabHom.RightInvContract`)

Auxiliary analytical lemmas for the scaled right inverse contraction:
1. Uniform axial-multiplier `W^{m,2}` bound on arbitrary open sets (`chartSobolevENorm_mul_axial_le`)
   and global derivative bounds for cutoff functions (`exists_iteratedDeriv_bound_of_const_outside`).
2. Unified weighted ball-sum contraction (`tail_ball_sum_contract`).
3. Measure-theoretic and Sobolev helper lemmas (`exists_patch_s_bound`, `dlog_tubeTransport`,
   `enorm_shift_ball`, `reflect1Equiv`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (component componentSpace targetSpace targetSpace_sub mem_targetCarrier_iff
   sourceSpace sourceSpace_sub four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   chartWeakDerivWord_comp_add_right isChartSobolev_comp_add_right)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex Dlog coord_dist)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_add enorm_add enorm_mono enorm_res enorm_real)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
  (sob_shift enorm_shift two_exp2)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_restrict word_unique)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

/-! ### 1. Uniform axial-multiplier `W^{m,2}` bound and cutoff derivative bounds -/

section AxialMult

private lemma mem_multiIndices_iff' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp [chartMultiIndices]
  omega

private lemma locallyIntegrableOn_cont_mul' {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      ((ae_restrict_mem hmeas).mono fun y hy => hy)
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private lemma weakDeriv_congr_both' {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (hf : f₁ =ᵐ[volume.restrict U] f₂) (hg : g₁ =ᵐ[volume.restrict U] g₂)
    (h : chartWeakDeriv U v f₁ g₁) :
    chartWeakDeriv U v f₂ g₂ := by
  have loc_congr : ∀ {a b : PlaneCoord → ℝ}, a =ᵐ[volume.restrict U] b →
      LocallyIntegrableOn a U volume → LocallyIntegrableOn b U volume := fun hab ha x hx => by
    obtain ⟨s, hs, hint⟩ := ha x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr_fun_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hab)⟩
  refine ⟨loc_congr hf h.1, loc_congr hg h.2.1, fun φ hφ => ?_⟩
  have h1 : (∫ y in U, f₂ y * fderiv ℝ φ y v) = ∫ y in U, f₁ y * fderiv ℝ φ y v :=
    integral_congr_ae (hf.mono fun y hy => by dsimp only; rw [hy])
  have h2 : (∫ y in U, g₂ y * φ y) = ∫ y in U, g₁ y * φ y :=
    integral_congr_ae (hg.mono fun y hy => by dsimp only; rw [hy])
  rw [h1, h2]
  exact h.2.2 φ hφ

private lemma weakDeriv_finset_sum' {ι : Type*} (s : Finset ι) {U : Set PlaneCoord} (hU : IsOpen U)
    {v : PlaneCoord} {f g : ι → PlaneCoord → ℝ}
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), fun φ _ => by simp⟩
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := Seminorm.weakDeriv_add hU ha' hs'
    refine weakDeriv_congr_both'
      (Eventually.of_forall fun y => by simp [Finset.sum_insert ha])
      (Eventually.of_forall fun y => by simp [Finset.sum_insert ha]) hadd

private lemma weakDeriv_mul_axis' {U : Set PlaneCoord} {d : Fin 2}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
    intro y
    have h1 : HasDerivAt a (deriv a (y 1)) (y 1) :=
      (ha.differentiable (by simp) (y 1)).hasDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have hc := h1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      convert hc using 1
      ext v; simp [mul_comm]
    rw [h2.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume :=
    locallyIntegrableOn_cont_mul' ha_pl.continuous hfg.1
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (locallyIntegrableOn_cont_mul' ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact locallyIntegrableOn_cont_mul' hda_c hfg.1
    · exact (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) :=
    ⟨fun m => (ha_pl.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => a (y 1)) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
      (if d = 1 then deriv a (y 1) else 0) * φ y := by
    intro y
    have hda' : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        (fderiv ℝ (fun z : PlaneCoord => a (z 1)) y) y :=
      (ha_pl.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := congrArg (fun L => L (planeDir d)) (hda'.mul hdφ').fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfd y] at hmul
    linarith
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have hint_prod : ∀ {h₀ k₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ U volume →
      Continuous k₀ → (∀ y, y ∉ tsupport φ → k₀ y = 0) →
      IntegrableOn (fun y => h₀ y * k₀ y) U volume := by
    intro h₀ k₀ hh₀ hk₀ hk0
    have hintK : IntegrableOn (fun y => h₀ y * k₀ y) (tsupport φ) volume := by
      have h1 : IntegrableOn (fun y => k₀ y * h₀ y) (tsupport φ) volume := by
        obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hk₀.continuousOn
        exact (hh₀.integrableOn_compact_subset hφ.2.2 hφ.2.1).bdd_mul' hk₀.aestronglyMeasurable
          ((ae_restrict_mem (isClosed_tsupport φ).measurableSet).mono fun y hy => hC y hy)
      exact h1.congr_fun (fun y _ => mul_comm _ _) (isClosed_tsupport φ).measurableSet
    have hind : IntegrableOn ((tsupport φ).indicator (fun y => h₀ y * k₀ y)) U volume :=
      ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2 hintK).integrableOn
    refine hind.congr_fun_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport φ
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_not_mem hy, hk0 y hy]
  have hint1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    hint_prod hloc1 hdφc hd0
  have hint2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume := by
    refine hint_prod ?_ (hφ.1 0).continuous (fun y hy => image_eq_zero_of_nmem_tsupport hy)
    split_ifs
    · exact locallyIntegrableOn_cont_mul' hda_c hfg.1
    · simp only [zero_mul]; exact (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩)
  have hint3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    hint_prod (locallyIntegrableOn_cont_mul' ha_pl.continuous hfg.2.1) (hφ.1 0).continuous
      (fun y hy => image_eq_zero_of_nmem_tsupport hy)
  have h1 : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    have hpt : (fun y => f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
        (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d) +
          ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
      funext y; rw [hfderiv y]; ring
    rw [hpt, integral_add hint1 hint2]
  have h2 : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    have hpt : (fun y => (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
        (fun y => (a (y 1) * g y) * φ y + ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
      funext y; split_ifs <;> ring
    rw [hpt, integral_add hint3 hint2]
  have h3 : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y := by
    congr 1; funext y; ring
  rw [h1, h3] at hstep
  rw [h2]
  linarith

private lemma contDiff_iteratedDeriv' {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j a) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using ha
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

private lemma iteratedDeriv_axial_cont (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => iteratedDeriv j a (y 1)) :=
  (contDiff_iteratedDeriv' ha j).comp
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private def axialJet (a : ℝ → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y

private lemma axialJet_weak {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ cd ∈ chartMultiIndices m, chartWeakDerivMulti U cd f (G cd))
    {ab : ℕ × ℕ} (hab : ab.1 + ab.2 ≤ m) :
    chartWeakDerivMulti U ab (fun y => a (y 1) * f y) (axialJet a G ab) := by
  rcases ab with ⟨p, q⟩
  induction p generalizing q with
  | zero =>
    induction q with
    | zero =>
      have h0 := hG (0, 0) (mem_multiIndices_iff'.2 (by omega))
      change (fun y => a (y 1) * f y) =ᵐ[volume.restrict U] axialJet a G (0, 0)
      filter_upwards [h0] with y hy
      simp [axialJet, iteratedDeriv_zero, hy]
    | succ q ih =>
      have hstep : ∀ j ≤ q, chartWeakDeriv U (planeDir 1) (G (0, j)) (G (0, j + 1)) := by
        intro j hj
        have h1 := hG (0, j + 1) (mem_multiIndices_iff'.2 (by omega))
        change ∃ h, chartWeakDerivMulti U (0, j) f h ∧
          chartWeakDeriv U (planeDir 1) h (G (0, j + 1)) at h1
        obtain ⟨h, hh, hd⟩ := h1
        have heq := word_unique hU _ _ _ _ hh (hG (0, j) (mem_multiIndices_iff'.2 (by omega)))
        exact weakDeriv_congr_both' heq EventuallyEq.rfl hd
      have hmul : ∀ j ∈ Finset.range (q + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (0, j) y))
            (fun y => (Nat.choose q j : ℝ) *
              (iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y +
               iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y)) := by
        intro j hj
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcd := contDiff_iteratedDeriv' ha (q - j)
        have hd := weakDeriv_mul_axis' hcd (hstep j hjq)
        have hd' : chartWeakDeriv U (planeDir 1)
            (fun y => iteratedDeriv (q - j) a (y 1) * G (0, j) y)
            (fun y => iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y +
              iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y) :=
          weakDeriv_congr_both' EventuallyEq.rfl
            (Eventually.of_forall fun y => by
              simp only [↓reduceIte, ← iteratedDeriv_succ]; ring) hd
        exact Seminorm.weakDeriv_smul _ hd'
      have hsum := weakDeriv_finset_sum' (Finset.range (q + 1)) hU hmul
      refine ⟨axialJet a G (0, q), ih (by omega), ?_⟩
      refine weakDeriv_congr_both'
        (Eventually.of_forall fun y => by
          simp only [axialJet]; exact Finset.sum_congr rfl fun _ _ => by ring)
        (Eventually.of_forall fun y => ?_) hsum
      have hsplit : (∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * (iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y +
            iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y)) =
          (∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y) +
          (∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) * iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : q + 1 - j = q - j + 1 := by omega
        rw [hp]; ring
      rw [hsplit]
      unfold axialJet
      rw [Finset.sum_range_succ' (f := fun j =>
        (Nat.choose (q + 1) j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y)]
      rw [Finset.sum_range_succ (f := fun j =>
        (Nat.choose q j : ℝ) * iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y)]
      rw [Finset.sum_range_succ' (f := fun j =>
        (Nat.choose q j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y)]
      rw [Finset.sum_range_succ (f := fun j =>
        (Nat.choose (q + 1) (j + 1) : ℝ) * iteratedDeriv (q + 1 - (j + 1)) a (y 1) * G (0, j + 1) y)]
      have hcomb : ∀ k ∈ Finset.range q,
          (Nat.choose q k : ℝ) * iteratedDeriv (q - k) a (y 1) * G (0, k + 1) y +
          (Nat.choose q (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y =
          (Nat.choose (q + 1) (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y := by
        intro k _
        have hch : (Nat.choose (q + 1) (k + 1) : ℝ) = (Nat.choose q k : ℝ) + (Nat.choose q (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ q k
        have hsub : q + 1 - (k + 1) = q - k := by omega
        rw [hsub, hch]; ring
      have hsum_eq :
          (∑ k ∈ Finset.range q,
            (Nat.choose q k : ℝ) * iteratedDeriv (q - k) a (y 1) * G (0, k + 1) y) +
          (∑ k ∈ Finset.range q,
            (Nat.choose q (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y) =
          ∑ k ∈ Finset.range q,
            (Nat.choose (q + 1) (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hcomb
      have hq0 : q + 1 - (q + 1) = 0 := by omega
      have hqq : q - q = 0 := by omega
      simp only [hq0, hqq, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
      linarith
  | succ p ih =>
    have hstep : ∀ j ≤ q, chartWeakDeriv U (planeDir 0) (G (p, j)) (G (p + 1, j)) := by
      intro j hj
      have h1 := hG (p + 1, j) (mem_multiIndices_iff'.2 (by omega))
      change ∃ h, chartWeakDerivMulti U (p, j) f h ∧
        chartWeakDeriv U (planeDir 0) h (G (p + 1, j)) at h1
      obtain ⟨h, hh, hd⟩ := h1
      have heq := word_unique hU _ _ _ _ hh (hG (p, j) (mem_multiIndices_iff'.2 (by omega)))
      exact weakDeriv_congr_both' heq EventuallyEq.rfl hd
    have hmul : ∀ j ∈ Finset.range (q + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (p, j) y))
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (p + 1, j) y)) := by
      intro j hj
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd := contDiff_iteratedDeriv' ha (q - j)
      have hd := weakDeriv_mul_axis' hcd (hstep j hjq)
      have hd' : chartWeakDeriv U (planeDir 0)
          (fun y => iteratedDeriv (q - j) a (y 1) * G (p, j) y)
          (fun y => iteratedDeriv (q - j) a (y 1) * G (p + 1, j) y) :=
        weakDeriv_congr_both' EventuallyEq.rfl
          (Eventually.of_forall fun y => by
            simp only [if_neg (by decide : (0 : Fin 2) ≠ 1), add_zero]) hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum' (Finset.range (q + 1)) hU hmul
    refine ⟨axialJet a G (p, q), ih q (by omega), ?_⟩
    refine weakDeriv_congr_both'
      (Eventually.of_forall fun y => by simp only [axialJet]; exact Finset.sum_congr rfl fun _ _ => by ring)
      (Eventually.of_forall fun y => by simp only [axialJet]; exact Finset.sum_congr rfl fun _ _ => by ring)
      hsum

/-- Uniform axial-multiplier bound on any open set `U ⊆ PlaneCoord`. -/
theorem chartSobolevENorm_mul_axial_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j a s| ≤ M)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    IsChartSobolev U m 2 (fun y => a (y 1) * f y) ∧
    chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
      ENNReal.ofReal ((m + 1 : ℝ) * (2 : ℝ) ^ m * M) * chartSobolevENorm U m 2 f := by
  set C : ℝ := (m + 1 : ℝ) * (2 : ℝ) ^ m * M
  have hC0 : 0 ≤ C := by positivity
  have hax_of : ∀ G, HasChartWeakJet U m 2 f G →
      HasChartWeakJet U m 2 (fun y => a (y 1) * f y) (axialJet a G) := by
    intro G hG ab hab
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
    refine ⟨axialJet_weak hU ha (fun cd hcd => (hG cd hcd).1) hmem, ?_⟩
    have hfn : axialJet a G ab = fun y => ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y := rfl
    rw [hfn]
    refine memℒp_finset_sum (Finset.range (ab.2 + 1)) fun j hj => ?_
    have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
    have hmeas : AEStronglyMeasurable
        (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y)
        (volume.restrict U) :=
      (aestronglyMeasurable_const.mul
        (iteratedDeriv_axial_cont a ha (ab.2 - j)).continuous.aestronglyMeasurable).mul
        (hG _ hcd).2.aestronglyMeasurable
    refine ((hG _ hcd).2.norm.const_mul ((Nat.choose ab.2 j : ℝ) * M)).mono' hmeas ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (hbd (ab.2 - j) (by omega) (y 1)) (abs_nonneg _)
  have hsob : IsChartSobolev U m 2 (fun y => a (y 1) * f y) := by
    obtain ⟨G, hG⟩ := hf
    exact ⟨axialJet a G, hax_of G hG⟩
  refine ⟨hsob, ?_⟩
  have hjet_le : ∀ G, HasChartWeakJet U m 2 f G →
      chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
        ENNReal.ofReal C * (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    intro G hG
    have hax := hax_of G hG
    have hpow_le : chartJetNormPow U m 2 (axialJet a G) ≤
        ENNReal.ofReal (C ^ 2) * chartJetNormPow U m 2 G := by
      unfold chartJetNormPow
      rw [Finset.mul_sum]
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [htwo]
      have hterm : ∀ ab ∈ chartMultiIndices m,
          ∫⁻ y in U, (‖axialJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
              ∑ j ∈ Finset.range (ab.2 + 1),
                ∫⁻ y in U, (‖G (ab.1, j) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
        intro ab hab
        have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
        rw [← lintegral_finset_sum' _ (fun j hj => by
          have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
          exact (hG _ hcd).2.aestronglyMeasurable.enorm.pow_const (2 : ℝ))]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        have hsq_eq : ∀ r : ℝ, (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
          rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg r)]
          congr 1; ext; simp [sq_abs]
        simp only [hsq_eq]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs : (axialJet a G ab y) ^ 2 ≤
            (∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2) *
            (∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) y) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsum_ch : ∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2 ≤
            (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * M) ^ 2 := by
          have h1 : ∀ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2 ≤
                ((Nat.choose ab.2 j : ℝ) * M) ^ 2 := fun j hj => by
            have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_pow, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs (iteratedDeriv (ab.2 - j) a (y 1))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd (ab.2 - j) (by omega) (y 1)) 2
          refine (Finset.sum_le_sum h1).trans ?_
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) hM
        refine hsum_ch.trans ?_
        rw [← Finset.sum_mul]
        have hbinom : (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ)) = (2 : ℝ) ^ ab.2 := by
          exact_mod_cast Nat.sum_range_choose ab.2
        rw [hbinom]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega : ab.2 ≤ m)) hM
      calc ∑ ab ∈ chartMultiIndices m, ∫⁻ y in U, (‖axialJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∑ ab ∈ chartMultiIndices m,
              ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
                ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, (‖G (ab.1, j) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ ab ∈ chartMultiIndices m,
              ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
                ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun ab hab => mul_le_mul_left' ?_ _
            have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
            have hinj : Function.Injective (fun j : ℕ => (ab.1, j)) := fun _ _ h => (Prod.mk.inj h).2
            rw [← Finset.sum_image (f := fun cd => ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
              (fun _ _ _ _ h => hinj h)]
            refine Finset.sum_le_sum_of_subset ?_
            intro cd hcd
            rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
            have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mem_multiIndices_iff'.2 (by omega)
        _ = (chartMultiIndices m).card * ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
              ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ENNReal.ofReal (C ^ 2) *
              ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            refine mul_le_mul_right' ?_ _
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard : ((chartMultiIndices m).card : ℝ) ≤ ((m + 1 : ℝ) ^ 2) := by
              have hsub : chartMultiIndices m ⊆ Finset.range (m + 1) ×ˢ Finset.range (m + 1) :=
                Finset.filter_subset _ _
              have hc : (chartMultiIndices m).card ≤ (m + 1) * (m + 1) := by
                simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card hsub
              have hc' : ((chartMultiIndices m).card : ℝ) ≤ ((m + 1 : ℝ) * (m + 1 : ℝ)) := by
                exact_mod_cast hc
              simpa [sq] using hc'
            have hCsq : C ^ 2 = (m + 1 : ℝ) ^ 2 * ((2 : ℝ) ^ m * M) ^ 2 := by
              dsimp only [C]; ring
            rw [hCsq]
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = ∑ cd ∈ chartMultiIndices m,
              ENNReal.ofReal (C ^ 2) * ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [Finset.mul_sum]
    have hinf : chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
        (chartJetNormPow U m 2 (axialJet a G)) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      unfold chartSobolevENorm chartSobolevNormPow
      exact ENNReal.rpow_le_rpow (iInf₂_le (axialJet a G) hax) (by positivity)
    refine hinf.trans ?_
    have hr := ENNReal.rpow_le_rpow hpow_le (show (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hr
    have hC_rpow : ENNReal.ofReal (C ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal C := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, sq, ENNReal.ofReal_mul hC0, ← sq,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hC_rpow] at hr
    exact hr
  by_cases hCzero : C = 0
  · obtain ⟨G, hG⟩ := hf
    have h0 := hjet_le G hG
    rw [hCzero, ENNReal.ofReal_zero, zero_mul] at h0
    exact h0.trans (zero_le _)
  · have hCpos : 0 < ENNReal.ofReal C :=
      ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hC0 (Ne.symm hCzero))
    have hCtop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpow_inf : (chartSobolevENorm U m 2 (fun y => a (y 1) * f y) / ENNReal.ofReal C) ^ (2 : ℝ) ≤
        chartSobolevNormPow U m 2 f := by
      unfold chartSobolevNormPow
      refine le_iInf₂ fun G hG => ?_
      have hdiv : chartSobolevENorm U m 2 (fun y => a (y 1) * f y) / ENNReal.ofReal C ≤
          (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hjet_le G hG)
      have h2 := ENNReal.rpow_le_rpow hdiv (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hhalf := ENNReal.rpow_le_rpow hpow_inf (show (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal by positivity)
    rw [← ENNReal.rpow_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hhalf
    have hmul := mul_le_mul_left' hhalf (ENNReal.ofReal C)
    rwa [ENNReal.mul_div_cancel hCpos.ne' hCtop] at hmul

/-- Smooth functions constant outside a compact interval `[A, B]` have uniformly bounded
`iteratedDeriv j` for all `j ≤ m` on all of `ℝ`. -/
theorem exists_iteratedDeriv_bound_of_const_outside (m : ℕ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {A B c_lo c_hi : ℝ} (hlo : ∀ s < A, a s = c_lo) (hhi : ∀ s > B, a s = c_hi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j a s| ≤ M := by
  have h_each : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ s : ℝ, |iteratedDeriv j a s| ≤ Mj := by
    intro j
    have hcont : Continuous (fun s => |iteratedDeriv j a s|) :=
      (contDiff_iteratedDeriv' ha j).continuous.abs
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := A) (b := B)).image hcont |>.bddAbove
    cases j with
    | zero =>
      refine ⟨max (max M0 0) (max |c_lo| |c_hi|),
        le_trans (le_max_right M0 0) (le_max_left _ _), fun s => ?_⟩
      rw [iteratedDeriv_zero]
      by_cases h1 : s < A
      · rw [hlo s h1]; exact (le_max_left _ _).trans (le_max_right _ _)
      · by_cases h2 : B < s
        · rw [hhi s h2]; exact (le_max_right _ _).trans (le_max_right _ _)
        · have hs : s ∈ Icc A B := ⟨le_of_not_lt h1, le_of_not_lt h2⟩
          exact ((hM0 ⟨s, hs, by simp [iteratedDeriv_zero]⟩).trans (le_max_left _ _)).trans
            (le_max_left _ _)
    | succ j =>
      have hconst_zero : ∀ (k : ℕ) (c s : ℝ), iteratedDeriv (k + 1) (fun _ : ℝ => c) s = 0 := by
        intro k c s
        induction k generalizing s with
        | zero => simp [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
        | succ k ih =>
          rw [iteratedDeriv_succ]
          have hfn : iteratedDeriv (k + 1) (fun _ : ℝ => c) = fun _ => 0 := funext ih
          rw [hfn, deriv_const]
      refine ⟨max M0 0, le_max_right _ _, fun s => ?_⟩
      by_cases h1 : s < A
      · have hev : a =ᶠ[𝓝 s] fun _ => c_lo :=
          Filter.eventually_of_mem (Iio_mem_nhds h1) (fun t ht => hlo t ht)
        have hd0 : iteratedDeriv (j + 1) a s = 0 := by
          rw [hev.iteratedDeriv_eq, hconst_zero]
        rw [hd0, abs_zero]; exact le_max_right _ _
      · by_cases h2 : B < s
        · have hev : a =ᶠ[𝓝 s] fun _ => c_hi :=
            Filter.eventually_of_mem (Ioi_mem_nhds h2) (fun t ht => hhi t ht)
          have hd0 : iteratedDeriv (j + 1) a s = 0 := by
            rw [hev.iteratedDeriv_eq, hconst_zero]
          rw [hd0, abs_zero]; exact le_max_right _ _
        · have hs : s ∈ Icc A B := ⟨le_of_not_lt h1, le_of_not_lt h2⟩
          exact (hM0 ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  choose Mj hMj0 hMj using h_each
  refine ⟨∑ j ∈ Finset.range (m + 1), Mj j,
    Finset.sum_nonneg fun j _ => hMj0 j, fun j hj s => ?_⟩
  exact (hMj j s).trans (Finset.single_le_sum (fun i _ => hMj0 i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

lemma iteratedDeriv_comp_add_const (a : ℝ → ℝ) (c : ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun t => a (t + c)) s = iteratedDeriv j a (s + c) := by
  induction j generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv j (fun t => a (t + c)) = fun t => iteratedDeriv j a (t + c) :=
      funext ih
    rw [hfn, deriv_comp_add_const]

lemma iteratedDeriv_comp_const_sub (a : ℝ → ℝ) (c : ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun t => a (c - t)) s = (-1 : ℝ) ^ j * iteratedDeriv j a (c - s) := by
  induction j generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv j (fun t => a (c - t)) =
        fun t => (-1 : ℝ) ^ j * iteratedDeriv j a (c - t) := funext ih
    rw [hfn, deriv_const_mul_field, deriv_comp_const_sub]
    ring

lemma abs_iteratedDeriv_comp_const_sub (a : ℝ → ℝ) (c : ℝ) (j : ℕ) (s : ℝ) :
    |iteratedDeriv j (fun t => a (c - t)) s| = |iteratedDeriv j a (c - s)| := by
  rw [iteratedDeriv_comp_const_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end AxialMult

/-! ### 2. Unified weighted ball-sum contraction -/

section BallSumContract

private lemma sq_sum_three_ennreal (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := sq_sum_fin_le_ennreal (![a, b, c] : Fin 3 → ℝ≥0∞)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

private lemma card_bdry_grid_le {r : ℝ → ℝ} (ac : AxialCoverData r) (L : ℝ) (hL0 : 0 ≤ L) :
    ((Finset.range (gridCount ac L)).filter (fun idx => gridCenter ac L idx ≤ L / 2 + 3)).card ≤
      Nat.ceil (2 / ac.h_step) + 2 := by
  let S := (Finset.range (gridCount ac L)).filter (fun idx => gridCenter ac L idx ≤ L / 2 + 3)
  by_cases hne : S.Nonempty
  · let lo : ℕ := S.min' hne
    have hlo_mem : lo ∈ S := Finset.min'_mem S hne
    have hlo_le : gridCenter ac L lo ≤ L / 2 + 3 := (Finset.mem_filter.1 hlo_mem).2
    have hsub : S ⊆ Finset.Icc lo (lo + (Nat.ceil (2 / ac.h_step) + 1)) := by
      intro idx hidx
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le S idx hidx, ?_⟩
      have hidx_range : idx ∈ Finset.range (gridCount ac L) := (Finset.mem_filter.1 hidx).1
      have hidx_ge : L / 2 + 1 ≤ gridCenter ac L idx := by
        have hm_le : (idx : ℝ) ≤ (L / 2) / ac.h_step := by
          have hlt : idx < Nat.floor ((L / 2) / ac.h_step) + 1 := Finset.mem_range.1 hidx_range
          have hle : idx ≤ Nat.floor ((L / 2) / ac.h_step) := Nat.lt_succ_iff.1 hlt
          exact (Nat.cast_le.2 hle).trans (Nat.floor_le (div_nonneg (by linarith) ac.h_pos.le))
        unfold gridCenter
        have hmh : (idx : ℝ) * ac.h_step ≤ L / 2 := (le_div_iff₀ ac.h_pos).1 hm_le
        linarith
      have hdiff : ((idx : ℝ) - (lo : ℝ)) * ac.h_step ≤ 2 := by
        unfold gridCenter at hlo_le hidx_ge
        linarith
      have hdiv : (idx : ℝ) - (lo : ℝ) ≤ 2 / ac.h_step := (le_div_iff₀ ac.h_pos).2 hdiff
      have hceil : (idx : ℝ) - (lo : ℝ) ≤ (Nat.ceil (2 / ac.h_step) : ℝ) :=
        hdiv.trans (Nat.le_ceil _)
      have hnat : idx ≤ lo + Nat.ceil (2 / ac.h_step) := by
        have : (idx : ℝ) ≤ ((lo + Nat.ceil (2 / ac.h_step) : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    calc S.card ≤ (Finset.Icc lo (lo + (Nat.ceil (2 / ac.h_step) + 1))).card :=
          Finset.card_le_card hsub
      _ = Nat.ceil (2 / ac.h_step) + 2 := by simp [Nat.card_Icc]; omega
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Unified weighted ball-sum contraction bound for `floerTailNorm (k - 1) δ N_f f`. -/
theorem tail_ball_sum_contract {n k : ℕ} {δ N_f N_dir N_ref L ε C_m : ℝ} {r : ℝ → ℝ}
    (ac : AxialCoverData r) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r τ ∧ r τ ≤ 1 / 4)
    (hδ : 0 < δ) (hNf : 0 ≤ N_f) (hNdir : 0 ≤ N_dir) (hNref : 0 ≤ N_ref)
    (hL : max 10 (max (2 * N_f + 8) (max (2 * N_dir + 8) (2 * N_ref + 8))) ≤ L)
    (hε : 0 ≤ ε) (hCm : 0 ≤ C_m)
    {f g_dir g_ref : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail (k - 1) δ N_f f)
    (hg_dir : IsFloerTail k δ N_dir g_dir)
    (hg_ref : IsFloerTail k δ N_ref g_ref)
    (hlo : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | N_f < w 1 ∧ w 1 < L / 2 + 1}, f w = 0)
    (hhi : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | L + 1 < w 1}, f w = 0)
    (hball : ∀ τ ∈ ac.S_τ, ∀ idx ∈ Finset.range (gridCount ac L),
      (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) (k - 1) 2
        (fun w => f w i)) ≤
      ENNReal.ofReal C_m *
        (ENNReal.ofReal ε *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
            (fun w => g_dir w i)) +
         ENNReal.ofReal ε *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
            (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) +
         (if gridCenter ac L idx ≤ L / 2 + 3 then
            (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
              (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
          else 0))) :
    let K_bdry : ℕ := Nat.ceil (2 / ac.h_step) + 2
    let C_univ : ℝ :=
      C_m * Real.sqrt (3 * (ac.S_τ.card : ℝ) *
        (Real.exp (8 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 +
         (K_bdry : ℝ) * Real.exp (16 * δ) * ((n : ℝ) ^ 2 * 3)))
    floerTailNorm (k - 1) δ N_f f ≤
      C_univ * (ε * floerTailNorm k δ N_dir g_dir +
        (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) := by
  intro K_bdry C_univ
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL
  have hLNf : max 10 (2 * N_f + 8) ≤ L :=
    max_le hL10 (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
  have hLNdir : max 10 (2 * N_dir + 8) ≤ L :=
    max_le hL10 ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL)
  have hLNref : max 10 (2 * N_ref + 8) ≤ L :=
    max_le hL10 ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL)
  have hmain := floerTailNorm_sq_le_ball_sum ac hr hδ hLNf hf hlo hhi
  -- Bound each `τ ∈ ac.S_τ` inner sum
  have hτ_bd : ∀ τ ∈ ac.S_τ,
      (∑ idx ∈ Finset.range (gridCount ac L),
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) (k - 1) 2
            (fun w => f w i)) ^ 2) ≤
      ENNReal.ofReal (C_m ^ 2) * 3 *
        (ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_dir g_dir) ^ 2) +
         ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) +
         (K_bdry : ℝ≥0∞) * ENNReal.ofReal (Real.exp (16 * δ)) *
           ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
           ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) := by
    intro τ hτ
    have hdir := (tail_weighted_ball_sum_le ac hr hδ hNdir hLNdir hg_dir hτ).2
    have href := (tail_weighted_ball_sum_refl_le ac hr hδ hNref hLNref hg_ref hτ).2
    -- Boundary term bound for `gridCenter ac L idx ≤ L / 2 + 3`
    have hbdry_sum :
        (∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (if gridCenter ac L idx ≤ L / 2 + 3 then
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
            else 0) ^ 2) ≤
        (K_bdry : ℝ≥0∞) * ENNReal.ofReal (Real.exp (16 * δ)) *
          ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
          ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 := by
      let S := (Finset.range (gridCount ac L)).filter (fun idx => gridCenter ac L idx ≤ L / 2 + 3)
      have hfilt :
          (∑ idx ∈ Finset.range (gridCount ac L),
            ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (if gridCenter ac L idx ≤ L / 2 + 3 then
                (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                  (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
              else 0) ^ 2) =
          ∑ idx ∈ S,
            ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        split_ifs <;> simp
      rw [hfilt]
      have hterm_b : ∀ idx ∈ S,
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
              (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) ^ 2 ≤
          ENNReal.ofReal (Real.exp (16 * δ)) * ((n : ℝ≥0∞) ^ 2 * 3) *
            ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
            ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 := by
        intro idx hidx
        have hidx_r : idx ∈ Finset.range (gridCount ac L) := (Finset.mem_filter.1 hidx).1
        have hidx_le : gridCenter ac L idx ≤ L / 2 + 3 := (Finset.mem_filter.1 hidx).2
        have hmem := gridCenter_mem_Icc ac (by linarith) hidx_r
        have hB_box : ball !₂[τ, 2 * L - gridCenter ac L idx] (r τ / 4) ⊆
            Tube.box (-1) 2 (3 * L / 2 - 4) (3 * L / 2) := by
          intro z hz
          have hr4 : r τ / 4 ≤ 1 / 16 := by linarith [(hr τ (ac.S_mem τ hτ)).2]
          have h0 : |z 0 - τ| < r τ / 4 := by
            simpa [Real.dist_eq] using (coord_dist z !₂[τ, 2 * L - gridCenter ac L idx] 0).trans_lt (mem_ball.1 hz)
          have h1 : |z 1 - (2 * L - gridCenter ac L idx)| < r τ / 4 := by
            simpa [Real.dist_eq] using (coord_dist z !₂[τ, 2 * L - gridCenter ac L idx] 1).trans_lt (mem_ball.1 hz)
          have hτ_Icc := ac.S_mem τ hτ
          exact ⟨⟨by linarith [(abs_lt.1 h0).1, hτ_Icc.1], by linarith [(abs_lt.1 h0).2, hτ_Icc.2]⟩,
            ⟨by linarith [(abs_lt.1 h1).1, hidx_le], by linarith [(abs_lt.1 h1).2, hmem.1]⟩⟩
        have hbox_bd := box_enorm_le_exp_tail_pub hδ.le
          (show N_ref < 3 * L / 2 - 4 by linarith [le_max_right 10 (2 * N_ref + 8)])
          (by linarith) isOpen_ball hB_box hg_ref
        have href_eq : (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
              (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) =
            ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L idx] (r τ / 4)) k 2
              (fun z => g_ref z i) :=
          Finset.sum_congr rfl fun i _ =>
            (enorm_reflect1_shift_ball τ (gridCenter ac L idx) (2 * L) (r τ / 4) (hbox_bd.1 i)).2
        rw [href_eq]
        have hwt_le : ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) ≤
            ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 4))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
        have hsq_bd : (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L idx] (r τ / 4)) k 2
              (fun z => g_ref z i)) ^ 2 ≤
            ENNReal.ofReal (Real.exp (-(2 * δ * (3 * L / 2 - 4)))) *
              ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 := by
          refine (pow_le_pow_left' hbox_bd.2 2).trans_eq ?_
          have he : ENNReal.ofReal (Real.exp (-(δ * (3 * L / 2 - 4)))) ^ 2 =
              ENNReal.ofReal (Real.exp (-(2 * δ * (3 * L / 2 - 4)))) := by
            rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
          have h3 : ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          rw [mul_pow, mul_pow, mul_pow, he, h3]; ring
        calc
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, 2 * L - gridCenter ac L idx] (r τ / 4)) k 2
                (fun z => g_ref z i)) ^ 2
              ≤ ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 4))) *
                  (ENNReal.ofReal (Real.exp (-(2 * δ * (3 * L / 2 - 4)))) *
                    ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) :=
                mul_le_mul' hwt_le hsq_bd
          _ = (ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 4))) *
                ENNReal.ofReal (Real.exp (-(2 * δ * (3 * L / 2 - 4))))) *
                ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 := by ring
          _ = ENNReal.ofReal (Real.exp (16 * δ)) * ((n : ℝ≥0∞) ^ 2 * 3) *
                ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
                ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 := by
                have hexp : ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 4))) *
                    ENNReal.ofReal (Real.exp (-(2 * δ * (3 * L / 2 - 4)))) =
                    ENNReal.ofReal (Real.exp (16 * δ)) * ENNReal.ofReal (Real.exp (-(2 * δ * L))) := by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                    ← Real.exp_add, ← Real.exp_add]
                  congr 2; ring
                rw [hexp]; ring
      calc
        (∑ idx ∈ S,
            ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) ^ 2)
            ≤ ∑ _idx ∈ S,
                ENNReal.ofReal (Real.exp (16 * δ)) * ((n : ℝ≥0∞) ^ 2 * 3) *
                  ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
                  ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2 :=
              Finset.sum_le_sum hterm_b
        _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (16 * δ)) * ((n : ℝ≥0∞) ^ 2 * 3) *
              ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
              ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_bdry : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (16 * δ)) * ((n : ℝ≥0∞) ^ 2 * 3) *
              ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
              ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) :=
              mul_le_mul_right' (Nat.cast_le.2 (card_bdry_grid_le ac L (by linarith))) _
        _ = _ := by ring
    -- Combine the 3 terms for each `idx`
    have hidx_le : ∀ idx ∈ Finset.range (gridCount ac L),
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
          (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) (k - 1) 2
            (fun w => f w i)) ^ 2 ≤
        ENNReal.ofReal (C_m ^ 2) * 3 *
          (ENNReal.ofReal (ε ^ 2) *
            (ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_dir w i)) ^ 2) +
           ENNReal.ofReal (ε ^ 2) *
            (ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) ^ 2) +
           ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (if gridCenter ac L idx ≤ L / 2 + 3 then
              (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
            else 0) ^ 2) := by
      intro idx hidx
      have h1 := pow_le_pow_left' (hball τ hτ idx hidx) 2
      rw [mul_pow, ← ENNReal.ofReal_pow hCm] at h1
      have h2 := sq_sum_three_ennreal
        (ENNReal.ofReal ε * ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
          (fun w => g_dir w i))
        (ENNReal.ofReal ε * ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
          (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
        (if gridCenter ac L idx ≤ L / 2 + 3 then
          ∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
            (fun w => g_ref !₂[w 0, 2 * L - w 1] i) else 0)
      rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow hε] at h2
      calc
        ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) (k - 1) 2
              (fun w => f w i)) ^ 2
            ≤ ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
                (ENNReal.ofReal (C_m ^ 2) * (3 * _)) :=
              mul_le_mul_left' (h1.trans (mul_le_mul_left' h2 _)) _
        _ = _ := by ring
    calc
      (∑ idx ∈ Finset.range (gridCount ac L),
          ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
            (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 8)) (k - 1) 2
              (fun w => f w i)) ^ 2)
          ≤ ∑ idx ∈ Finset.range (gridCount ac L), _ := Finset.sum_le_sum hidx_le
      _ = ENNReal.ofReal (C_m ^ 2) * 3 *
            (ENNReal.ofReal (ε ^ 2) *
              (∑ idx ∈ Finset.range (gridCount ac L),
                ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
                  (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                    (fun w => g_dir w i)) ^ 2) +
             ENNReal.ofReal (ε ^ 2) *
              (∑ idx ∈ Finset.range (gridCount ac L),
                ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
                  (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                    (fun w => g_ref !₂[w 0, 2 * L - w 1] i)) ^ 2) +
             ∑ idx ∈ Finset.range (gridCount ac L),
              ENNReal.ofReal (Real.exp (2 * δ * (gridCenter ac L idx + 1))) *
                (if gridCenter ac L idx ≤ L / 2 + 3 then
                  (∑ i : Fin n, chartSobolevENorm (ball !₂[τ, gridCenter ac L idx] (r τ / 4)) k 2
                    (fun w => g_ref !₂[w 0, 2 * L - w 1] i))
                else 0) ^ 2) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_left' (add_le_add (add_le_add (mul_le_mul_left' hdir _)
            (mul_le_mul_left' href _)) hbdry_sum) _
  -- Sum over `τ ∈ ac.S_τ` and convert to `ℝ`
  have hsum_all := hmain.trans (Finset.sum_le_sum hτ_bd)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_all
  have h48 : Real.exp (4 * δ) ≤ Real.exp (8 * δ) := Real.exp_le_exp.2 (by linarith)
  have hnn_f : 0 ≤ floerTailNorm (k - 1) δ N_f f := ENNReal.toReal_nonneg
  have hnn_dir : 0 ≤ floerTailNorm k δ N_dir g_dir := ENNReal.toReal_nonneg
  have hnn_ref : 0 ≤ floerTailNorm k δ N_ref g_ref := ENNReal.toReal_nonneg
  set A_const : ℝ := Real.exp (8 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3
  set B_const : ℝ := (K_bdry : ℝ) * Real.exp (16 * δ) * ((n : ℝ) ^ 2 * 3)
  have hA_nn : 0 ≤ A_const := by positivity
  have hB_nn : 0 ≤ B_const := by positivity
  have hrhs_sq :
      (ac.S_τ.card : ℝ≥0∞) * (ENNReal.ofReal (C_m ^ 2) * 3 *
        (ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_dir g_dir) ^ 2) +
         ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) +
         (K_bdry : ℝ≥0∞) * ENNReal.ofReal (Real.exp (16 * δ)) *
           ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
           ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2)) ≤
      ENNReal.ofReal ((C_univ * (ε * floerTailNorm k δ N_dir g_dir +
        (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref)) ^ 2) := by
    have h1 : (ac.S_τ.card : ℝ≥0∞) * (ENNReal.ofReal (C_m ^ 2) * 3 *
        (ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (4 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_dir g_dir) ^ 2) +
         ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Real.exp (8 * δ)) * (n : ℝ≥0∞) * (ac.K_ov : ℝ≥0∞) * 3 *
            ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2) +
         (K_bdry : ℝ≥0∞) * ENNReal.ofReal (Real.exp (16 * δ)) *
           ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (Real.exp (-(2 * δ * L))) *
           ENNReal.ofReal (floerTailNorm k δ N_ref g_ref) ^ 2)) =
      ENNReal.ofReal ((ac.S_τ.card : ℝ) * (C_m ^ 2 * 3 *
        (ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) +
         ε ^ 2 * (Real.exp (8 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_ref g_ref ^ 2) +
         (K_bdry : ℝ) * Real.exp (16 * δ) * ((n : ℝ) ^ 2 * 3) * Real.exp (-(2 * δ * L)) *
           floerTailNorm k δ N_ref g_ref ^ 2))) := by
      simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_pow hnn_dir, ← ENNReal.ofReal_pow hnn_ref,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) n)]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCsq : C_univ ^ 2 = C_m ^ 2 * (3 * (ac.S_τ.card : ℝ) * (A_const + B_const)) := by
      dsimp only [C_univ]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [mul_pow, hCsq]
    have hexp_sq : Real.exp (-(2 * δ * L)) = Real.exp (-(δ * L)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp_sq]
    have h48_term : Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 ≤ A_const := by
      dsimp only [A_const]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h48 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
    have hinner :
        ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) +
        ε ^ 2 * (A_const * floerTailNorm k δ N_ref g_ref ^ 2) +
        B_const * Real.exp (-(δ * L)) ^ 2 * floerTailNorm k δ N_ref g_ref ^ 2 ≤
        (A_const + B_const) *
          (ε * floerTailNorm k δ N_dir g_dir +
            (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) ^ 2 := by
      have h1' : ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) ≤
          A_const * (ε * floerTailNorm k δ N_dir g_dir) ^ 2 := by
        rw [mul_pow]
        have hmul := mul_le_mul_of_nonneg_right h48_term
          (mul_nonneg (sq_nonneg ε) (sq_nonneg (floerTailNorm k δ N_dir g_dir)))
        linarith
      have h2' : (ε * floerTailNorm k δ N_dir g_dir) ^ 2 +
          (ε * floerTailNorm k δ N_ref g_ref) ^ 2 +
          (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref) ^ 2 ≤
          (ε * floerTailNorm k δ N_dir g_dir +
            (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) ^ 2 := by
        nlinarith [mul_nonneg hε hnn_dir, mul_nonneg hε hnn_ref,
          mul_nonneg (Real.exp_pos (-(δ * L))).le hnn_ref]
      have h3' :
          ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) +
          ε ^ 2 * (A_const * floerTailNorm k δ N_ref g_ref ^ 2) +
          B_const * Real.exp (-(δ * L)) ^ 2 * floerTailNorm k δ N_ref g_ref ^ 2 ≤
          (A_const + B_const) *
            ((ε * floerTailNorm k δ N_dir g_dir) ^ 2 +
              (ε * floerTailNorm k δ N_ref g_ref) ^ 2 +
              (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref) ^ 2) := by
        have hA_nn : 0 ≤ A_const := by positivity
        have hB_nn : 0 ≤ B_const := by positivity
        have h_eq1 : ε ^ 2 * (A_const * floerTailNorm k δ N_ref g_ref ^ 2) =
            A_const * (ε * floerTailNorm k δ N_ref g_ref) ^ 2 := by ring
        have h_eq2 : B_const * Real.exp (-(δ * L)) ^ 2 * floerTailNorm k δ N_ref g_ref ^ 2 =
            B_const * (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref) ^ 2 := by ring
        rw [h_eq1, h_eq2]
        have hs1 := sq_nonneg (ε * floerTailNorm k δ N_dir g_dir)
        have hs2 := sq_nonneg (ε * floerTailNorm k δ N_ref g_ref)
        have hs3 := sq_nonneg (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref)
        have ha : A_const * (ε * floerTailNorm k δ N_dir g_dir) ^ 2 ≤
            (A_const + B_const) * (ε * floerTailNorm k δ N_dir g_dir) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB_nn) hs1
        have hb : A_const * (ε * floerTailNorm k δ N_ref g_ref) ^ 2 ≤
            (A_const + B_const) * (ε * floerTailNorm k δ N_ref g_ref) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB_nn) hs2
        have hc : B_const * (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref) ^ 2 ≤
            (A_const + B_const) * (Real.exp (-(δ * L)) * floerTailNorm k δ N_ref g_ref) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA_nn) hs3
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (h1'.trans ha) hb) hc
      have hAB_nn : 0 ≤ A_const + B_const := by positivity
      exact h3'.trans (mul_le_mul_of_nonneg_left h2' hAB_nn)
    have hcoeff_nn : 0 ≤ (ac.S_τ.card : ℝ) * C_m ^ 2 * 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner hcoeff_nn
    have hgoal_lhs :
        (ac.S_τ.card : ℝ) * (C_m ^ 2 * 3 *
          (ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) +
           ε ^ 2 * (Real.exp (8 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_ref g_ref ^ 2) +
           (K_bdry : ℝ) * Real.exp (16 * δ) * ((n : ℝ) ^ 2 * 3) * Real.exp (-(δ * L)) ^ 2 *
             floerTailNorm k δ N_ref g_ref ^ 2)) =
        (ac.S_τ.card : ℝ) * C_m ^ 2 * 3 *
          (ε ^ 2 * (Real.exp (4 * δ) * (n : ℝ) * (ac.K_ov : ℝ) * 3 * floerTailNorm k δ N_dir g_dir ^ 2) +
           ε ^ 2 * (A_const * floerTailNorm k δ N_ref g_ref ^ 2) +
           B_const * Real.exp (-(δ * L)) ^ 2 * floerTailNorm k δ N_ref g_ref ^ 2) := by
      dsimp only [A_const, B_const]; ring
    have hgoal_rhs :
        (ac.S_τ.card : ℝ) * C_m ^ 2 * 3 *
          ((A_const + B_const) *
            (ε * floerTailNorm k δ N_dir g_dir +
              (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) ^ 2) =
        C_m ^ 2 * (3 * (ac.S_τ.card : ℝ) * (A_const + B_const)) *
          (ε * floerTailNorm k δ N_dir g_dir +
            (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) ^ 2 := by ring
    rw [hgoal_lhs, ← hgoal_rhs]
    exact hmul
  have hsq_real : floerTailNorm (k - 1) δ N_f f ^ 2 ≤
      (C_univ * (ε * floerTailNorm k δ N_dir g_dir +
        (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref)) ^ 2 := by
    have hfin := hsum_all.trans hrhs_sq
    rw [← ENNReal.ofReal_pow hnn_f] at hfin
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hfin
  have hCuniv_nn : 0 ≤ C_univ := mul_nonneg hCm (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ C_univ * (ε * floerTailNorm k δ N_dir g_dir +
      (ε + Real.exp (-(δ * L))) * floerTailNorm k δ N_ref g_ref) := by
    exact mul_nonneg hCuniv_nn (add_nonneg (mul_nonneg hε hnn_dir)
      (mul_nonneg (add_nonneg hε (Real.exp_pos _).le) hnn_ref))
  nlinarith

end BallSumContract

/-! ### 3. Sobolev and geometric helper lemmas -/

section MainContractHelpers

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

lemma exists_patch_s_bound {X : FloerCylinderInput} (c : FloerNormChoice X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin c.m) (z : PlaneCoord), z ∈ (c.patch j).region → |z 1| ≤ B := by
  have hbd : ∀ j : Fin c.m, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ z ∈ (c.patch j).region, |z 1| ≤ Bj := by
    intro j
    obtain ⟨Bj, hBj⟩ := ((c.patch j).isCompact_closure.image
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs).bddAbove
    exact ⟨max Bj 0, le_max_right _ _, fun z hz =>
      (hBj ⟨z, subset_closure hz, rfl⟩).trans (le_max_left _ _)⟩
  choose Bj hBj0 hBj using hbd
  exact ⟨∑ j : Fin c.m, Bj j, Finset.sum_nonneg fun j _ => hBj0 j, fun j z hz =>
    (hBj j z hz).trans (Finset.single_le_sum (fun i _ => hBj0 i) (Finset.mem_univ j))⟩

lemma chartSobolevNorm_eq_zero_of_ae_zero {U : Set PlaneCoord} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] (fun _ => (0 : ℝ))) :
    chartSobolevNorm U m 2 f = 0 := by
  have hword : ∀ w : List PlaneCoord, chartWeakDerivWord U w f (fun _ => 0) := by
    intro w
    induction w with
    | nil => exact hf
    | cons v ws ih =>
      exact ⟨fun _ => 0, ih, (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), fun φ _ => by simp⟩
  have hjet : HasChartWeakJet U m 2 f (fun _ _ => 0) := fun ab _ => ⟨hword _, Memℒp.zero⟩
  have hpow : chartJetNormPow U m 2 (fun _ _ => 0) = 0 := by
    unfold chartJetNormPow
    simp only [nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lintegral_zero, Finset.sum_const_zero]
  have h0 : chartSobolevNormPow U m 2 f = 0 :=
    le_antisymm ((iInf₂_le (fun _ _ => 0) hjet).trans hpow.le) (zero_le _)
  unfold chartSobolevNorm chartSobolevENorm
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)]
  exact ENNReal.zero_toReal

lemma floerTailNorm_eq_zero_of_ae_zero {n m : ℕ} {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : f =ᵐ[volume.restrict (endStrip N)] (fun _ => 0)) :
    floerTailNorm m δ N f = 0 := by
  have hword : ∀ i : Fin n, ∀ w : List PlaneCoord,
      chartWeakDerivWord (endStrip N) w (fun y => f y i) (fun _ => 0) := by
    intro i w
    induction w with
    | nil => exact hf.mono fun y hy => congrFun hy i
    | cons v ws ih =>
      exact ⟨fun _ => 0, ih, (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), fun φ _ => by simp⟩
  let G0 : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun _ _ _ => 0
  have hjet : FloerTailJet m N f G0 := fun i ab _ =>
    ⟨hword i _, fun _ => rfl, aestronglyMeasurable_const⟩
  have hpow : floerTailJetPow m δ N G0 = 0 := by
    unfold floerTailJetPow
    simp only [G0, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero, lintegral_zero,
      Finset.sum_const_zero]
  have h0 : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
      floerTailJetPow m δ N G) = 0 :=
    le_antisymm ((iInf₂_le G0 hjet).trans hpow.le) (zero_le _)
  unfold floerTailNorm
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ENNReal.zero_toReal

lemma chartSobolevENorm_congr_ae {U : Set PlaneCoord} {m : ℕ}
    {f g : PlaneCoord → ℝ} (hfg : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U m 2 f = chartSobolevENorm U m 2 g := by
  have hjet : ∀ G, HasChartWeakJet U m 2 f G ↔ HasChartWeakJet U m 2 g G := fun G => by
    constructor <;> intro h ab hab
    · exact ⟨(chartWeakDerivWord_congr U _ hfg _).1 (h ab hab).1, (h ab hab).2⟩
    · exact ⟨(chartWeakDerivWord_congr U _ hfg.symm _).1 (h ab hab).1, (h ab hab).2⟩
  unfold chartSobolevENorm chartSobolevNormPow
  congr 1
  exact iInf_congr fun G => iInf_congr_Prop (hjet G) fun _ => rfl

lemma chartSobolevENorm_zero_of_ae {U : Set PlaneCoord} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] (fun _ => (0 : ℝ))) :
    chartSobolevENorm U m 2 f = 0 := by
  have hword : ∀ w : List PlaneCoord, chartWeakDerivWord U w f (fun _ => 0) := by
    intro w
    induction w with
    | nil => exact hf
    | cons v ws ih =>
      exact ⟨fun _ => 0, ih, (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), (fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩), fun φ _ => by simp⟩
  have hjet : HasChartWeakJet U m 2 f (fun _ _ => 0) := fun ab _ => ⟨hword _, Memℒp.zero⟩
  have hpow : chartJetNormPow U m 2 (fun _ _ => 0) = 0 := by
    unfold chartJetNormPow
    simp only [nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lintegral_zero, Finset.sum_const_zero]
  have h0 : chartSobolevNormPow U m 2 f = 0 :=
    le_antisymm ((iInf₂_le (fun _ _ => 0) hjet).trans hpow.le) (zero_le _)
  unfold chartSobolevENorm
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)]

lemma dlog_tubeTransport (A : FloerTube q) (t : FloerTime) {x y : T.M}
    (hx : x ∈ A.image t) (hy : y ∈ A.image t) (v : TangentSpace T.I x) :
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) y (tubeTransport A t x y v) =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x v := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  unfold tubeTransport
  have hlog : ContMDiffAt T.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log (t₀ : FloerTime)) y :=
    (A.smoothLog.contMDiffAt (A.openImage.mem_nhds (show ((t₀, y) : ℝ × T.M) ∈
      {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} from hy))).comp y
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hexp : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) T.I ∞ (A.exp (t₀ : FloerTime))
      (A.log (t₀ : FloerTime) y) :=
    (A.smoothExp.contMDiffAt (A.openDom.mem_nhds
      (show ((t₀, A.log (t₀ : FloerTime) y) : ℝ × (Fin A.n → ℝ)) ∈
        {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} from
          (A.exp_log (t₀ : FloerTime) y hy).1))).comp _
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hlog' : ContMDiffAt T.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log (t₀ : FloerTime))
      (A.exp (t₀ : FloerTime) (A.log (t₀ : FloerTime) y)) := by
    rwa [(A.exp_log (t₀ : FloerTime) y hy).2]
  have hcomp := mfderiv_comp (A.log (t₀ : FloerTime) y)
    (hlog'.mdifferentiableAt (by exact_mod_cast le_top))
    (hexp.mdifferentiableAt (by exact_mod_cast le_top))
  have h1 : (A.log (t₀ : FloerTime) ∘ A.exp (t₀ : FloerTime)) =ᶠ[𝓝 (A.log (t₀ : FloerTime) y)] id := by
    have hopen : IsOpen (A.dom (t₀ : FloerTime)) :=
      A.openDom.preimage (continuous_const.prod_mk continuous_id)
    filter_upwards [hopen.mem_nhds (A.exp_log (t₀ : FloerTime) y hy).1] with w hw
    exact (A.log_exp (t₀ : FloerTime) w hw).2
  have h2 : mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin A.n → ℝ)
      (A.log (t₀ : FloerTime) ∘ A.exp (t₀ : FloerTime)) (A.log (t₀ : FloerTime) y) =
      ContinuousLinearMap.id ℝ (Fin A.n → ℝ) := by
    rw [h1.mfderiv_eq, mfderiv_id]; rfl
  rw [(A.exp_log (t₀ : FloerTime) y hy).2] at hcomp
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc, ← hcomp, h2]
  rfl

lemma isChartSobolev_of_enorm_lt_top {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    (h : chartSobolevENorm U m 2 f < ⊤) : IsChartSobolev U m 2 f := by
  by_contra hnot
  have hpow : chartSobolevNormPow U m 2 f = ⊤ := by
    unfold chartSobolevNormPow
    rw [iInf_eq_top]
    intro G
    rw [iInf_eq_top]
    intro hG
    exact (hnot ⟨G, hG⟩).elim
  unfold chartSobolevENorm at h
  rw [hpow, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)] at h
  exact lt_irrefl ⊤ h

lemma enorm_shift_ball {m : ℕ} (τ w₀ c r : ℝ) {g : PlaneCoord → ℝ}
    (hg : IsChartSobolev (ball !₂[τ, w₀ + c] r) m 2 g) :
    IsChartSobolev (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, w 1 + c]) ∧
    chartSobolevENorm (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, w 1 + c]) =
      chartSobolevENorm (ball !₂[τ, w₀ + c] r) m 2 g := by
  have hpre : (fun w : PlaneCoord => w + !₂[0, c]) ⁻¹' ball !₂[τ, w₀ + c] r =
      ball !₂[τ, w₀] r := by
    ext w; simp only [mem_preimage, mem_ball, dist_eq_norm]
    have hsub : w + !₂[0, c] - !₂[τ, w₀ + c] = w - !₂[τ, w₀] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hsub]
  have hpt : (fun w : PlaneCoord => g (w + !₂[0, c])) = fun w => g !₂[w 0, w 1 + c] := by
    funext w; congr 1; ext i; fin_cases i <;> simp
  have hsob : IsChartSobolev (ball !₂[τ, w₀] r) m 2 (fun w => g !₂[w 0, w 1 + c]) := by
    have h := sob_shift (m := m) isOpen_ball !₂[0, c] hg
    rwa [hpre, hpt] at h
  refine ⟨hsob, le_antisymm ?_ ?_⟩
  · have h := enorm_shift (O := ball !₂[τ, w₀ + c] r) isOpen_ball !₂[0, c] m g
    rwa [hpre, hpt] at h
  · have hpre_back : (fun y : PlaneCoord => y + -!₂[0, c]) ⁻¹' ball !₂[τ, w₀] r =
        ball !₂[τ, w₀ + c] r := by
      ext y; simp only [mem_preimage, mem_ball, dist_eq_norm]
      have hsub : y + -!₂[0, c] - !₂[τ, w₀] = y - !₂[τ, w₀ + c] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hsub]
    have hfun_back : (fun y : PlaneCoord => g !₂[(y + -!₂[0, c]) 0, (y + -!₂[0, c]) 1 + c]) = g := by
      funext y; congr 1; ext i; fin_cases i <;> simp
    have h := enorm_shift (O := ball !₂[τ, w₀] r) isOpen_ball (-!₂[0, c]) m
      (fun w => g !₂[w 0, w 1 + c])
    rwa [hpre_back, hfun_back] at h

def reflect1Equiv : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord where
  toFun := reflectAt false
  invFun := reflectAt false
  left_inv w := by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  right_inv w := by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  norm_map' w := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : reflectAt false w 0 = w 0 := by simp [reflectAt, planeDir]
    have h1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
    change √(reflectAt false w 0 ^ 2 + reflectAt false w 1 ^ 2) = √(w 0 ^ 2 + w 1 ^ 2)
    rw [h0, h1, neg_sq]

lemma reflectAt_true (w : PlaneCoord) : reflectAt true w = w := rfl

end MainContractHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
