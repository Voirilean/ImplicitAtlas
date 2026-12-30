import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Rellich
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Axial cutoffs, compact zero-order multipliers, commutator law, and smooth reduction

Provides the analytic building blocks for the two-sided parametrix proof of Fredholmness of the
mixed-weight linearized Floer operator:
1. `exists_floerNormChoice_ge`: a `FloerNormChoice` with `cut ≥ M`.
2. `exists_cutAlong_clm` / `exists_cutForms_clm`: boundedness of smooth axial cutoff multipliers
   constant outside `[-M, M]`.
3. `exists_compactMul_clm`: boundedness and compactness (`IsCompactOperator`) of compactly
   supported smooth axial zero-order operators `ξ ↦ α(y 1) • antiForm x (jField x.raw ξ) y`
   on a smooth Floer cylinder `x`.
4. `comm_cut_floer`: exact commutator identity `D_c ∘ M_φ - M_φ ∘ D_c = M_{-(1/2) * deriv φ}`.
5. `fredholmCondition_mixed_reduce_to_smooth`: reduction of `fredholmCondition (D_c + B_half)`
   from general `x` to smooth end-constant `U` via complex-linear pullback transport `τ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open scoped Manifold ContDiff ENNReal

/-! ### 1. `FloerNormChoice` with arbitrary lower bound on `cut` -/

/-- Every `FloerCylinderInput` admits a `FloerNormChoice` with `M ≤ c.cut`. -/
theorem exists_floerNormChoice_ge (X : FloerCylinderInput) (M : ℝ) :
    ∃ c : FloerNormChoice X, M ≤ c.cut := by
  classical
  have hA : ∀ b : Bool, Nonempty (FloerTube (floerOrbitAt X.p X.q b)) := fun b =>
    FloerEndMap.floerTubeAnalysis.1 X.target _
  let A := fun b => Classical.choice (hA b)
  obtain ⟨N, hin, hN⟩ := ((eventually_all.2 fun b =>
    FloerEndMap.eventually_inTube X.map b (A b)).and (eventually_ge_atTop (max M 0))).exists
  have hN0 : 0 ≤ N := (le_max_right M 0).trans hN
  have hMN : M ≤ N := (le_max_left M 0).trans hN
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (Norm.continuous_liftMap X)).mem_nhds (mem_extChartAt_source (I := X.target.I) _))
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (Norm.isCompact_core N hN0).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  letI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  let b := Module.finBasis ℝ X.target.E
  haveI : T2Space X.target.E := ⟨fun {x y} hxy => by
    have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hd, Metric.mem_ball_self hd,
      Set.disjoint_left.2 fun z hx hy => by
        have htri := dist_triangle_right x y z
        rw [Metric.mem_ball, dist_comm] at hx
        rw [Metric.mem_ball, dist_comm] at hy
        linarith⟩⟩
  let e : X.target.E ≃L[ℝ] (Fin (Module.finrank ℝ X.target.E) → ℝ) :=
    { b.equivFun with
      continuous_toFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := by
        change Continuous (fun v : Fin (Module.finrank ℝ X.target.E) → ℝ => b.equivFun.symm v)
        have h : (fun v : Fin (Module.finrank ℝ X.target.E) → ℝ => b.equivFun.symm v) =
            fun v => ∑ i, v i • b i := by
          funext v; exact b.equivFun_symm_apply v
        rw [h]
        exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const }
  let list : List PlaneCoord := t.toList
  refine ⟨{
    cut := N
    zero_le_cut := hN0
    tube := A
    inTube := hin
    m := list.length
    patch := fun i =>
      let y := list.get i
      { base := X.liftMap y
        dim := Module.finrank ℝ X.target.E
        frame := e
        region := Metric.ball y (r y)
        isOpen_region := Metric.isOpen_ball
        isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall
        inPatch := Metric.closure_ball_subset_closedBall.trans (hrs y) }
    covers := fun z hz => by
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (ht hz)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hy)
      exact Set.mem_iUnion.2 ⟨i, hzy⟩ }, hMN⟩

/-! ### 2. Smooth axial cutoff multipliers on `W` and `Y` -/

private theorem word_unique_cm {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    FloerThickening.Bridge.weak_unique hU
      (FloerThickening.Bridge.weak_congr hU hd₁ (word_unique_cm hU w hm₁ hm₂) EventuallyEq.rfl) hd₂

private theorem word_congr_left_cm {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) {g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨m, hm, hd⟩ => ⟨m, word_congr_left_cm hf w hm, hd⟩

private theorem word_zero_cm (U : Set PlaneCoord) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w (0 : PlaneCoord → ℝ) 0
  | [] => EventuallyEq.rfl
  | _ :: w => ⟨0, word_zero_cm U w, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private theorem word_smul_cm {U : Set PlaneCoord} (c : ℝ) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w (fun y => c * f y) (fun y => c * g y)
  | [], _, _, h => h.mono fun y hy => by dsimp only; rw [hy]
  | v :: w, _, g, ⟨m, hm, hd⟩ =>
    ⟨fun y => c * m y, word_smul_cm c w hm,
     fun x hx => let ⟨s, hs, hint⟩ := hd.1 x hx; ⟨s, hs, hint.const_mul c⟩,
     fun x hx => let ⟨s, hs, hint⟩ := hd.2.1 x hx; ⟨s, hs, hint.const_mul c⟩,
     fun φ hφ => by
      have h1 := hd.2.2 φ hφ
      have hl : (∫ x in U, (c * m x) * fderiv ℝ φ x v) = c * ∫ x in U, m x * fderiv ℝ φ x v := by
        rw [← integral_mul_left]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      have hr : (∫ x in U, (c * g x) * φ x) = c * ∫ x in U, g x * φ x := by
        rw [← integral_mul_left]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hl, hr, h1]; ring⟩

private theorem word_restrict_cm {V U : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | v :: w, _, g, ⟨m, hm, hd⟩ =>
    ⟨m, word_restrict_cm hV hU hVU w hm,
      hd.1.mono_set hVU, hd.2.1.mono_set hVU,
      fun φ hφ => by
        have hU_eq := hd.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
        have hφ0 : ∀ x ∈ U \ V, φ x = 0 := fun x hx =>
          image_eq_zero_of_nmem_tsupport fun hmem => hx.2 (hφ.2.2 hmem)
        have hdφ0 : ∀ x ∈ U \ V, fderiv ℝ φ x v = 0 := fun x hx => by
          have hnot : x ∉ tsupport φ := fun hmem => hx.2 (hφ.2.2 hmem)
          have hmem : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
          have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem hmem fun y hy => image_eq_zero_of_nmem_tsupport hy
          rw [hev.fderiv_eq, fderiv_const]; rfl
        have hl : ∫ x in V, m x * fderiv ℝ φ x v = ∫ x in U, m x * fderiv ℝ φ x v :=
          (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU
            (Filter.Eventually.of_forall fun x hx => by simp [hdφ0 x hx])).symm
        have hr : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x :=
          (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU
            (Filter.Eventually.of_forall fun x hx => by simp [hφ0 x hx])).symm
        rw [hl, hr]; exact hU_eq⟩

private theorem floerTail_const_smul {n m : ℕ} {δ N : ℝ} (c : ℝ)
    {f g : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f)
    (hae : ∀ᵐ y ∂volume.restrict (endStrip N), g y = c • f y) :
    IsFloerTail m δ N g ∧ floerTailNorm m δ N g ≤ |c| * floerTailNorm m δ N f := by
  have hjet : ∀ G : Fin n → ℕ × ℕ → PlaneCoord → ℝ,
      FloerTailJet m N f G →
      FloerTailJet m N g (fun i ab y => c * G i ab y) := by
    intro G hG i ab hab
    obtain ⟨hw, hper, hmeas⟩ := hG i ab hab
    refine ⟨word_congr_left_cm (hae.mono fun y hy => (congrFun hy i).symm) _ (word_smul_cm c _ hw),
      fun y => by dsimp only; rw [hper y], hmeas.const_mul c⟩
  have hpow : ∀ G : Fin n → ℕ × ℕ → PlaneCoord → ℝ,
      floerTailJetPow m δ N (fun i ab y => c * G i ab y) =
        ENNReal.ofReal (c ^ 2) * floerTailJetPow m δ N G := by
    intro G
    simp only [floerTailJetPow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1; ring
  have hinf : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N g G),
      floerTailJetPow m δ N G) ≤
      ENNReal.ofReal (c ^ 2) *
        (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
          floerTailJetPow m δ N G) := by
    by_cases hc : c = 0
    · subst hc
      obtain ⟨G, hG, _⟩ := (isFloerTail_iff_bound _ _ _ _).mp hf
      have h0 := iInf₂_le (f := fun G (_ : FloerTailJet m N g G) => floerTailJetPow m δ N G)
        (fun i ab y => (0 : ℝ) * G i ab y) (hjet G hG)
      rw [hpow G] at h0
      have hzero : ENNReal.ofReal ((0 : ℝ) ^ 2) * floerTailJetPow m δ N G = 0 := by simp
      rw [hzero] at h0
      exact h0.trans (zero_le _)
    · have hne0 : ENNReal.ofReal (c ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; push_neg; positivity
      have hinv : (ENNReal.ofReal (c ^ 2))⁻¹ *
          (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N g G),
            floerTailJetPow m δ N G) ≤
          ⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
            floerTailJetPow m δ N G := by
        refine le_iInf₂ fun G hG => ?_
        rw [← ENNReal.mul_le_mul_left hne0 ENNReal.ofReal_ne_top, ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul, ← hpow G]
        exact iInf₂_le (fun i ab y => c * G i ab y) (hjet G hG)
      have hmul := mul_le_mul_left' hinv (ENNReal.ofReal (c ^ 2))
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul] at hmul
  have hfin : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G),
      floerTailJetPow m δ N G) ≠ ⊤ := by
    obtain ⟨G, hG, hlt⟩ := (isFloerTail_iff_bound _ _ _ _).mp hf
    exact ne_top_of_le_ne_top hlt.ne (iInf₂_le G hG)
  have hfin_g : IsFloerTail m δ N g := by
    obtain ⟨G, hG, hlt⟩ := (isFloerTail_iff_bound _ _ _ _).mp hf
    refine (isFloerTail_iff_bound _ _ _ _).mpr ⟨fun i ab y => c * G i ab y, hjet G hG, ?_⟩
    change floerTailJetPow m δ N (fun i ab y => c * G i ab y) < ⊤
    rw [hpow G]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
  refine ⟨hfin_g, ?_⟩
  unfold floerTailNorm
  have hrpow := ENNReal.rpow_le_rpow hinf (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hrpow
  have hc_rpow : (ENNReal.ofReal (c ^ 2)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal |c| := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
  rw [hc_rpow] at hrpow
  have htop_r : ENNReal.ofReal |c| * (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet m N f G), floerTailJetPow m δ N G) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
  have htr := ENNReal.toReal_mono htop_r hrpow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)] at htr
  exact htr

private theorem contDiff_axial_fn {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => φ (y 1)) :=
  hφ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

/-- Smooth axial cutoff multiplication on `W` (for any `φ` constant outside `[-M, M]`). -/
theorem exists_cutAlong_clm {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ms : FloerSourceModel x W)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) {M c_pos c_neg : ℝ}
    (hpos : ∀ s, M ≤ s → φ s = c_pos) (hneg : ∀ s, s ≤ -M → φ s = c_neg) :
    ∃ T : W →L[ℝ] W, ∀ w ξ, ms.rel w ξ → ms.rel (T w) (fun y => φ (y 1) • ξ y) := by
  obtain ⟨c, hMc⟩ := exists_floerNormChoice_ge x.raw M
  obtain ⟨W_c, _, _, _, ms_c, hms_c⟩ := FloerModels.proved.1 x c
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 x W W_c ms ms_c
  obtain ⟨eW_inv, heW_inv, _⟩ := FloerModels.proved.2.2.1 x W_c W ms_c ms
  have hpatch : ∀ j : Fin c.m, ∃ Cj : ℝ, 0 < Cj ∧
      ∀ ξ : FloerAlong x.raw, IsChartSobolevVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) →
        IsChartSobolevVec (c.patch j).region x.raw.k 2 ((c.patch j).expr (fun y => φ (y 1) • ξ y)) ∧
        chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr (fun y => φ (y 1) • ξ y)) ≤
          Cj * chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) := by
    intro j
    let P := c.patch j
    let Mφ : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ := fun y => φ (y 1) • (1 : Matrix _ _ ℝ)
    have hMφ_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y a b => Mφ y a b) univ := fun r =>
      contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => by
        by_cases hab : a = b
        · subst hab
          exact ((contDiff_axial_fn hφ).of_le (by exact_mod_cast le_top)).contDiffOn.congr
            fun y _ => by simp [Mφ]
        · exact (contDiffOn_const (c := (0 : ℝ))).congr fun y _ => by
            simp [Mφ, Matrix.one_apply_ne hab]
    obtain ⟨Cj, hCj0, hCj⟩ :=
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
        (Fin P.dim) univ isOpen_univ Mφ hMφ_sm x.raw.k 2 ⟨by norm_num, by norm_num⟩
        P.region P.isOpen_region ⟨P.isCompact_closure, subset_univ _⟩
    refine ⟨max Cj 1, by positivity, fun ξ hξ => ?_⟩
    have hres := hCj (P.expr ξ) hξ
    have heq : P.expr (fun y => φ (y 1) • ξ y) = fun y => (Mφ y).mulVec (P.expr ξ y) := by
      funext y i
      simp [FloerPatch.expr, Mφ, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    rw [heq]
    exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (normVec_nonneg _ _ _))⟩
  choose Cj hCj0 hCj using hpatch
  let C_tot : ℝ := max (∑ j : Fin c.m, Cj j) (max |c_pos| |c_neg|)
  have hC_tot0 : 0 ≤ C_tot := le_trans (le_max_of_le_right (le_max_of_le_left (abs_nonneg _))) le_rfl
  have hmem_bd : ∀ ξ ∈ c.sourceCarrier,
      (fun y => φ (y 1) • ξ y) ∈ c.sourceCarrier ∧
      c.sourceNorm (fun y => φ (y 1) • ξ y) ≤ C_tot * c.sourceNorm ξ := by
    intro ξ hξ
    have hper : IsPeriodicAE (fun y => φ (y 1) • ξ y) := by
      filter_upwards [hξ.1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [h1, hy]
    have hloc : x.raw.IsLocalSobolev x.raw.k (fun y => φ (y 1) • ξ y) := by
      intro P
      have hsob := hξ.2.1 P
      have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => φ (y 1)) := contDiff_axial_fn hφ
      have heq : P.expr (fun y => φ (y 1) • ξ y) = fun y => φ (y 1) • P.expr ξ y := by
        funext y; simp [FloerPatch.expr]
      rw [heq]
      exact HoferGluing.Preglue.isChartSobolevVec_smul_smooth P.isOpen_region P.isCompact_closure hsm hsob
    have htail : ∀ b : Bool,
        IsFloerTail x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (fun y => φ (y 1) • ξ y)) ∧
        floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (fun y => φ (y 1) • ξ y)) ≤
          max |c_pos| |c_neg| * floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) := by
      intro b
      cases b with
      | true =>
        have hae : ∀ᵐ y ∂volume.restrict (endStrip c.cut),
            x.raw.tubeExpr true (c.tube true) (fun y => φ (y 1) • ξ y) y =
              c_pos • x.raw.tubeExpr true (c.tube true) ξ y := by
          filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with y hy
          have h1 : M ≤ y 1 := hMc.trans (le_of_lt hy)
          simp [FloerCylinderInput.tubeExpr, reflectAt, hpos (y 1) h1]
        obtain ⟨ht, hbd⟩ := floerTail_const_smul c_pos (hξ.2.2 true) hae
        exact ⟨ht, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)⟩
      | false =>
        have hae : ∀ᵐ y ∂volume.restrict (endStrip c.cut),
            x.raw.tubeExpr false (c.tube false) (fun y => φ (y 1) • ξ y) y =
              c_neg • x.raw.tubeExpr false (c.tube false) ξ y := by
          filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with y hy
          have hr1 : reflectAt false y 1 = -(y 1) := by
            simp [reflectAt, planeDir, EuclideanSpace.single_apply]; ring
          have h1 : reflectAt false y 1 ≤ -M := by rw [hr1]; linarith [hMc, show c.cut < y 1 from hy]
          simp [FloerCylinderInput.tubeExpr, hneg _ h1]
        obtain ⟨ht, hbd⟩ := floerTail_const_smul c_neg (hξ.2.2 false) hae
        exact ⟨ht, hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩
    refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    have hsum1 : ∑ j : Fin c.m,
        chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr (fun y => φ (y 1) • ξ y)) ≤
        C_tot * ∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := (hCj j ξ (hξ.2.1 (c.patch j))).2
      have hCj_le : Cj j ≤ C_tot :=
        (Finset.single_le_sum (fun i _ => (hCj0 i).le) (Finset.mem_univ j)).trans (le_max_left _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right hCj_le (normVec_nonneg _ _ _))
    have hsum2 : ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut
          (x.raw.tubeExpr b (c.tube b) (fun y => φ (y 1) • ξ y)) ≤
        C_tot * ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      exact (htail b).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
    linarith
  have fwd : ∀ w : W_c, ∃ v : W_c, ∀ ξ, ms_c.rel w ξ → ms_c.rel v (fun y => φ (y 1) • ξ y) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := ms_c.isRealization.exists_rep w
    have hm₀ : ξ₀ ∈ c.sourceCarrier := hms_c ▸ ms_c.isRealization.rep_mem w ξ₀ hξ₀
    obtain ⟨v, hv⟩ := ms_c.isRealization.surj _ (hms_c ▸ (hmem_bd ξ₀ hm₀).1)
    refine ⟨v, fun ξ hξ => ?_⟩
    have hsub := ms_c.isRealization.rel_add _ _ _ _ hξ₀ (ms_c.isRealization.rel_smul (-1) _ _ hξ)
    have h0 : c.sourceNorm (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      have := ms_c.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hms_c] at this
      exact this.symm
    have h0' : c.sourceNorm (fun y => φ (y 1) • (ξ₀ + (-1 : ℝ) • ξ) y) = 0 := by
      have hbd := (hmem_bd _ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hsub)).2
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd (FloerModels.alongNorm_nonneg _)
    obtain ⟨v', hv'⟩ := ms_c.isRealization.surj _ (hms_c ▸ (hmem_bd ξ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hξ)).1)
    have hvsub := ms_c.isRealization.rel_add _ _ _ _ hv (ms_c.isRealization.rel_smul (-1) _ _ hv')
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, ms_c.isRealization.norm_rep _ _ hvsub, hms_c]
      have heq : ((fun y => φ (y 1) • ξ₀ y) + (-1 : ℝ) • (fun y => φ (y 1) • ξ y)) =
          fun y => φ (y 1) • (ξ₀ + (-1 : ℝ) • ξ) y := by
        funext y; simp [smul_add, smul_smul]
      rw [heq]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  choose f hf using fwd
  let Lf : W_c →ₗ[ℝ] W_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        obtain ⟨ζ, hζ⟩ := ms_c.isRealization.exists_rep v
        have h1 := hf _ _ (ms_c.isRealization.rel_add _ _ _ _ hξ hζ)
        have heq : (fun y => φ (y 1) • (ξ + ζ) y) = (fun y => φ (y 1) • ξ y) + (fun y => φ (y 1) • ζ y) := by
          funext y; simp [smul_add]
        rw [heq] at h1
        exact ms_c.isRealization.unique _ _ _ h1
          (ms_c.isRealization.rel_add _ _ _ _ (hf _ _ hξ) (hf _ _ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        have h1 := hf _ _ (ms_c.isRealization.rel_smul r _ _ hξ)
        have heq : (fun y => φ (y 1) • (r • ξ) y) = r • (fun y => φ (y 1) • ξ y) := by
          funext y; exact smul_comm (φ (y 1)) r (ξ y)
        rw [heq] at h1
        exact ms_c.isRealization.unique _ _ _ h1
          (ms_c.isRealization.rel_smul r _ _ (hf _ _ hξ)) }
  let Tc : W_c →L[ℝ] W_c := Lf.mkContinuous C_tot fun u => by
    obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
    change ‖f u‖ ≤ C_tot * ‖u‖
    rw [ms_c.isRealization.norm_rep _ _ hξ, ms_c.isRealization.norm_rep _ _ (hf _ _ hξ), hms_c]
    exact (hmem_bd ξ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hξ)).2
  let T : W →L[ℝ] W := (eW_inv : W_c →L[ℝ] W).comp (Tc.comp (eW : W →L[ℝ] W_c))
  refine ⟨T, fun w ξ hw => ?_⟩
  exact heW_inv _ _ (hf (eW w) ξ (heW w ξ hw))

/-- Smooth axial cutoff multiplication on `Y` (for any `φ` constant outside `[-M, M]`). -/
theorem exists_cutForms_clm {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (mt : FloerTargetModel x Y)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) {M c_pos c_neg : ℝ}
    (hpos : ∀ s, M ≤ s → φ s = c_pos) (hneg : ∀ s, s ≤ -M → φ s = c_neg) :
    ∃ T : Y →L[ℝ] Y, ∀ y η, mt.rel y η → mt.rel (T y) (fun z => φ (z 1) • η z) := by
  obtain ⟨c, hMc⟩ := exists_floerNormChoice_ge x.raw M
  obtain ⟨Y_c, _, _, _, mt_c, hmt_c⟩ := FloerModels.proved.2.1 x c
  obtain ⟨eY, heY, _⟩ := FloerModels.proved.2.2.2 x Y Y_c mt mt_c
  obtain ⟨eY_inv, heY_inv, _⟩ := FloerModels.proved.2.2.2 x Y_c Y mt_c mt
  have hpatch : ∀ j : Fin c.m, ∃ Cj : ℝ, 0 < Cj ∧
      ∀ ξ : FloerAlong x.raw, IsChartSobolevVec (c.patch j).region (x.raw.k - 1) 2 ((c.patch j).expr ξ) →
        IsChartSobolevVec (c.patch j).region (x.raw.k - 1) 2 ((c.patch j).expr (fun y => φ (y 1) • ξ y)) ∧
        chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2 ((c.patch j).expr (fun y => φ (y 1) • ξ y)) ≤
          Cj * chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2 ((c.patch j).expr ξ) := by
    intro j
    let P := c.patch j
    let Mφ : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ := fun y => φ (y 1) • (1 : Matrix _ _ ℝ)
    have hMφ_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y a b => Mφ y a b) univ := fun r =>
      contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => by
        by_cases hab : a = b
        · subst hab
          exact ((contDiff_axial_fn hφ).of_le (by exact_mod_cast le_top)).contDiffOn.congr
            fun y _ => by simp [Mφ]
        · exact (contDiffOn_const (c := (0 : ℝ))).congr fun y _ => by
            simp [Mφ, Matrix.one_apply_ne hab]
    obtain ⟨Cj, hCj0, hCj⟩ :=
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
        (Fin P.dim) univ isOpen_univ Mφ hMφ_sm (x.raw.k - 1) 2 ⟨by norm_num, by norm_num⟩
        P.region P.isOpen_region ⟨P.isCompact_closure, subset_univ _⟩
    refine ⟨max Cj 1, by positivity, fun ξ hξ => ?_⟩
    have hres := hCj (P.expr ξ) hξ
    have heq : P.expr (fun y => φ (y 1) • ξ y) = fun y => (Mφ y).mulVec (P.expr ξ y) := by
      funext y i
      simp [FloerPatch.expr, Mφ, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    rw [heq]
    exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (normVec_nonneg _ _ _))⟩
  choose Cj hCj0 hCj using hpatch
  let C_tot : ℝ := max (∑ j : Fin c.m, Cj j) (max |c_pos| |c_neg|)
  have hmem_bd : ∀ η ∈ c.targetCarrier,
      (fun z => φ (z 1) • η z) ∈ c.targetCarrier ∧
      c.targetNorm (fun z => φ (z 1) • η z) ≤ C_tot * c.targetNorm η := by
    intro η hη
    have hper : IsPeriodicAE (fun z => φ (z 1) • η z) := by
      filter_upwards [hη.1] with z hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [h1, hz]
    have hanti : AntiLinearForm x.raw (fun z => φ (z 1) • η z) := by
      filter_upwards [hη.2.1] with z hz v
      simp only [ContinuousLinearMap.smul_apply, hz v, _root_.map_smul, smul_neg]
    have hcomp : ∀ d : Fin 2,
        x.raw.IsLocalSobolev (x.raw.k - 1) (component x d (fun z => φ (z 1) • η z)) ∧
        (∀ b : Bool, IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
          (x.raw.tubeExpr b (c.tube b) (component x d (fun z => φ (z 1) • η z)))) ∧
        c.alongNorm (x.raw.k - 1) x.raw.δ (component x d (fun z => φ (z 1) • η z)) ≤
          C_tot * c.alongNorm (x.raw.k - 1) x.raw.δ (component x d η) := by
      intro d
      have hceq : component x d (fun z => φ (z 1) • η z) =
          fun z => φ (z 1) • component x d η z := funext fun z => rfl
      rw [hceq]
      have hloc : x.raw.IsLocalSobolev (x.raw.k - 1) (fun z => φ (z 1) • component x d η z) := by
        intro P
        have heq : P.expr (fun z => φ (z 1) • component x d η z) =
            fun z => φ (z 1) • P.expr (component x d η) z := by
          funext z; simp [FloerPatch.expr]
        rw [heq]
        exact HoferGluing.Preglue.isChartSobolevVec_smul_smooth P.isOpen_region P.isCompact_closure
          (contDiff_axial_fn hφ) ((hη.2.2 d).1 P)
      have htail : ∀ b : Bool,
          IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (fun z => φ (z 1) • component x d η z)) ∧
          floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (fun z => φ (z 1) • component x d η z)) ≤
            max |c_pos| |c_neg| *
              floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
                (x.raw.tubeExpr b (c.tube b) (component x d η)) := by
        intro b
        cases b with
        | true =>
          have hae : ∀ᵐ y ∂volume.restrict (endStrip c.cut),
              x.raw.tubeExpr true (c.tube true) (fun z => φ (z 1) • component x d η z) y =
                c_pos • x.raw.tubeExpr true (c.tube true) (component x d η) y := by
            filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with y hy
            simp [FloerCylinderInput.tubeExpr, reflectAt, hpos (y 1) (hMc.trans (le_of_lt hy))]
          obtain ⟨ht, hbd⟩ := floerTail_const_smul c_pos ((hη.2.2 d).2 true) hae
          exact ⟨ht, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)⟩
        | false =>
          have hae : ∀ᵐ y ∂volume.restrict (endStrip c.cut),
              x.raw.tubeExpr false (c.tube false) (fun z => φ (z 1) • component x d η z) y =
                c_neg • x.raw.tubeExpr false (c.tube false) (component x d η) y := by
            filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with y hy
            have hr1 : reflectAt false y 1 = -(y 1) := by
              simp [reflectAt, planeDir, EuclideanSpace.single_apply]; ring
            have h1 : reflectAt false y 1 ≤ -M := by rw [hr1]; linarith [hMc, show c.cut < y 1 from hy]
            simp [FloerCylinderInput.tubeExpr, hneg _ h1]
          obtain ⟨ht, hbd⟩ := floerTail_const_smul c_neg ((hη.2.2 d).2 false) hae
          exact ⟨ht, hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩
      refine ⟨hloc, fun b => (htail b).1, ?_⟩
      unfold FloerNormChoice.alongNorm
      have hsum1 : ∑ j : Fin c.m,
          chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2
            ((c.patch j).expr (fun z => φ (z 1) • component x d η z)) ≤
          C_tot * ∑ j : Fin c.m,
            chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2 ((c.patch j).expr (component x d η)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := (hCj j (component x d η) ((hη.2.2 d).1 (c.patch j))).2
        have hCj_le : Cj j ≤ C_tot :=
          (Finset.single_le_sum (fun i _ => (hCj0 i).le) (Finset.mem_univ j)).trans (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right hCj_le (normVec_nonneg _ _ _))
      have hsum2 : ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (fun z => φ (z 1) • component x d η z)) ≤
          C_tot * ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (component x d η)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        exact (htail b).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
      linarith
    refine ⟨⟨hper, hanti, fun d => ⟨(hcomp d).1, (hcomp d).2.1⟩⟩, ?_⟩
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => (hcomp d).2.2
  have fwd : ∀ y : Y_c, ∃ v : Y_c, ∀ η, mt_c.rel y η → mt_c.rel v (fun z => φ (z 1) • η z) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := mt_c.isRealization.exists_rep y
    have hm₀ : η₀ ∈ c.targetCarrier := hmt_c ▸ mt_c.isRealization.rep_mem y η₀ hη₀
    obtain ⟨v, hv⟩ := mt_c.isRealization.surj _ (hmt_c ▸ (hmem_bd η₀ hm₀).1)
    refine ⟨v, fun η hη => ?_⟩
    have hsub := mt_c.isRealization.rel_add _ _ _ _ hη₀ (mt_c.isRealization.rel_smul (-1) _ _ hη)
    have h0 : c.targetNorm (η₀ + (-1 : ℝ) • η) = 0 := by
      have := mt_c.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hmt_c] at this
      exact this.symm
    have h0' : c.targetNorm (fun z => φ (z 1) • (η₀ + (-1 : ℝ) • η) z) = 0 := by
      have hbd := (hmem_bd _ (hmt_c ▸ mt_c.isRealization.rep_mem _ _ hsub)).2
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd (Finset.sum_nonneg fun _ _ => FloerModels.alongNorm_nonneg _)
    obtain ⟨v', hv'⟩ := mt_c.isRealization.surj _ (hmt_c ▸ (hmem_bd η (hmt_c ▸ mt_c.isRealization.rep_mem _ _ hη)).1)
    have hvsub := mt_c.isRealization.rel_add _ _ _ _ hv (mt_c.isRealization.rel_smul (-1) _ _ hv')
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, mt_c.isRealization.norm_rep _ _ hvsub, hmt_c]
      have heq : ((fun z => φ (z 1) • η₀ z) + (-1 : ℝ) • (fun z => φ (z 1) • η z)) =
          fun z => φ (z 1) • (η₀ + (-1 : ℝ) • η) z := by
        funext z; ext u; simp [smul_add, smul_smul]
      rw [heq]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  choose f hf using fwd
  let Lf : Y_c →ₗ[ℝ] Y_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
        obtain ⟨θ, hθ⟩ := mt_c.isRealization.exists_rep v
        have h1 := hf _ _ (mt_c.isRealization.rel_add _ _ _ _ hη hθ)
        have heq : (fun z => φ (z 1) • (η + θ) z) = (fun z => φ (z 1) • η z) + (fun z => φ (z 1) • θ z) := by
          funext z; ext w; simp [smul_add]
        rw [heq] at h1
        exact mt_c.isRealization.unique _ _ _ h1
          (mt_c.isRealization.rel_add _ _ _ _ (hf _ _ hη) (hf _ _ hθ))
      map_smul' := fun r u => by
        obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
        have h1 := hf _ _ (mt_c.isRealization.rel_smul r _ _ hη)
        have heq : (fun z => φ (z 1) • (r • η) z) = r • (fun z => φ (z 1) • η z) := by
          funext z; ext w; exact smul_comm (φ (z 1)) r (η z w)
        rw [heq] at h1
        exact mt_c.isRealization.unique _ _ _ h1
          (mt_c.isRealization.rel_smul r _ _ (hf _ _ hη)) }
  let Tc : Y_c →L[ℝ] Y_c := Lf.mkContinuous C_tot fun u => by
    obtain ⟨η, hη⟩ := mt_c.isRealization.exists_rep u
    change ‖f u‖ ≤ C_tot * ‖u‖
    rw [mt_c.isRealization.norm_rep _ _ hη, mt_c.isRealization.norm_rep _ _ (hf _ _ hη), hmt_c]
    exact (hmem_bd η (hmt_c ▸ mt_c.isRealization.rep_mem _ _ hη)).2
  let T : Y →L[ℝ] Y := (eY_inv : Y_c →L[ℝ] Y).comp (Tc.comp (eY : Y →L[ℝ] Y_c))
  refine ⟨T, fun y η hy => ?_⟩
  exact heY_inv _ _ (hf (eY y) η (heY y η hy))

/-! ### 3. Compactness of compactly supported smooth axial zero-order multipliers -/

/-- The zero-order `(0,1)`-form multiplier `ξ ↦ α(y 1) • antiForm x (jField x.raw ξ) y`. -/
def axialMulForm (x : FloerOperatorDatum) (α : ℝ → ℝ) (ξ : FloerAlong x.raw) :
    FloerForms x.raw :=
  fun y => α (y 1) • antiForm x (jField x.raw ξ) y

private theorem chartSobolevNorm_eq_jet_cm {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U m 2 f G) :
    chartSobolevNorm U m 2 f = (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal := by
  have hpow : chartSobolevNormPow U m 2 f = chartJetNormPow U m 2 G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun H hH => ?_)
    refine Finset.sum_le_sum fun ab hab => le_of_eq ?_
    refine lintegral_congr_ae ?_
    filter_upwards [word_unique_cm hU _ (hG ab hab).1 (hH ab hab).1] with y hy
    rw [hy]
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow]; norm_num

private theorem lintegral_finset_biUnion_le_cm {α : Type} (s : Finset α)
    (V : α → Set PlaneCoord) (g : PlaneCoord → ℝ≥0∞) :
    (∫⁻ y in ⋃ a ∈ s, V a, g y) ≤ ∑ a ∈ s, ∫⁻ y in V a, g y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have hunion : (⋃ x ∈ Finset.cons a s' ha, V x) = V a ∪ ⋃ x ∈ s', V x := by ext y; simp
    rw [hunion, Finset.sum_cons]
    exact (lintegral_union_le g (V a) (⋃ x ∈ s', V x)).trans (add_le_add_left ih _)

private theorem ennreal_sum_rpow_half_le_cm {α : Type} (s : Finset α) (g : α → ℝ≥0∞) :
    (∑ a ∈ s, g a) ^ (1 / (2 : ℝ)) ≤ ∑ a ∈ s, (g a) ^ (1 / (2 : ℝ)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (ENNReal.rpow_add_le_add_rpow (g a) (∑ x ∈ s', g x) (by norm_num) (by norm_num)).trans
      (add_le_add_left ih _)

private theorem chartSobolevNormVec_le_finset_sum_cm {ι : Type} [Fintype ι] {α : Type}
    (s : Finset α) (U W₀ : Set PlaneCoord) (hU : IsOpen U) (hW₀ : IsOpen W₀) (hW₀U : W₀ ⊆ U)
    (V : α → Set PlaneCoord) (hV : ∀ a ∈ s, IsOpen (V a)) (hVU : ∀ a ∈ s, V a ⊆ U)
    (hcov : U ⊆ (⋃ a ∈ s, V a) ∪ W₀)
    {m : ℕ} {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U m 2 f)
    (hzero : f =ᵐ[volume.restrict W₀] 0) :
    chartSobolevNormVec U m 2 f ≤ ∑ a ∈ s, chartSobolevNormVec (V a) m 2 f := by
  classical
  have h1 : ∀ i : ι, chartSobolevNorm U m 2 (fun y => f y i) ≤
      ∑ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) := by
    intro i
    obtain ⟨G, hG⟩ := hf i
    have hW₀_zero : ∀ ab ∈ chartMultiIndices m, G ab =ᵐ[volume.restrict W₀] 0 := by
      intro ab hab
      have h1' := word_restrict_cm hW₀ hU hW₀U _ (hG ab hab).1
      have hzi : (0 : PlaneCoord → ℝ) =ᵐ[volume.restrict W₀] fun y => f y i :=
        hzero.mono fun y hy => (congrFun hy i).symm
      exact word_unique_cm hW₀ _ h1' (word_congr_left_cm hzi _ (word_zero_cm W₀ _))
    have hV_jet : ∀ a ∈ s, HasChartWeakJet (V a) m 2 (fun y => f y i) G := fun a ha ab hab =>
      ⟨word_restrict_cm (hV a ha) hU (hVU a ha) _ (hG ab hab).1,
       (hG ab hab).2.mono_measure (Measure.restrict_mono (hVU a ha) le_rfl)⟩
    have hU_eq : chartSobolevNorm U m 2 (fun y => f y i) =
        (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal := chartSobolevNorm_eq_jet_cm hU hG
    have hV_eq : ∀ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) =
        (chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ))).toReal := fun a ha =>
      chartSobolevNorm_eq_jet_cm (hV a ha) (hV_jet a ha)
    have hpow_le : chartJetNormPow U m 2 G ≤ ∑ a ∈ s, chartJetNormPow (V a) m 2 G := by
      unfold chartJetNormPow
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hmono := lintegral_mono_set (μ := volume)
        (f := fun y => ‖G ab y‖ₑ ^ (2 : ℝ)) hcov
      have hun := lintegral_union_le (μ := volume) (fun y => ‖G ab y‖ₑ ^ (2 : ℝ)) (⋃ a ∈ s, V a) W₀
      have hW0_int : ∫⁻ y in W₀, ‖G ab y‖ₑ ^ (2 : ℝ) = 0 := by
        calc ∫⁻ y in W₀, ‖G ab y‖ₑ ^ (2 : ℝ)
            = ∫⁻ _ in W₀, (0 : ENNReal) := lintegral_congr_ae (by
                filter_upwards [hW₀_zero ab hab] with y hy
                rw [hy]; simp)
          _ = 0 := lintegral_zero
      rw [hW0_int, add_zero] at hun
      exact hmono.trans (hun.trans (lintegral_finset_biUnion_le_cm s V _))
    have hfin_a : ∀ a ∈ s, chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ)) ≠ ⊤ := by
      intro a ha
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
      have hlt := (hV_jet a ha ab hab).2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt ⊢
      by_contra htop
      push_neg at htop
      change ⊤ ≤ ∫⁻ (x : PlaneCoord) in V a, ‖G ab x‖ₑ ^ (2 : ℝ) at htop
      rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    have hrpow : chartJetNormPow U m 2 G ^ (1 / (2 : ℝ)) ≤
        ∑ a ∈ s, chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ)) :=
      (ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans (ennreal_sum_rpow_half_le_cm s _)
    rw [hU_eq]
    calc (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal
        ≤ (∑ a ∈ s, chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin_a) hrpow
      _ = ∑ a ∈ s, (chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ))).toReal :=
          ENNReal.toReal_sum hfin_a
      _ = ∑ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) :=
          Finset.sum_congr rfl fun a ha => (hV_eq a ha).symm
  unfold chartSobolevNormVec
  calc ∑ i : ι, chartSobolevNorm U m 2 (fun y => f y i)
      ≤ ∑ i : ι, ∑ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ a ∈ s, ∑ i : ι, chartSobolevNorm (V a) m 2 (fun y => f y i) := Finset.sum_comm

private theorem exists_subseq_finset_tendsto_cm {α : Type}
    (F : α → ℕ → ℕ → ℝ)
    (hstep : ∀ (a : α) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun p : ℕ × ℕ => F a (φ (ψ p.1)) (φ (ψ p.2))) atTop (𝓝 0))
    (S : Finset α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a ∈ S,
      Tendsto (fun p : ℕ × ℕ => F a (φ p.1) (φ p.2)) atTop (𝓝 0) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨id, strictMono_id, fun _ h => absurd h (Finset.not_mem_empty _)⟩
  | cons a S' ha ih =>
    obtain ⟨φ₁, hφ₁, hS'⟩ := ih
    obtain ⟨ψ, hψ, ha_lim⟩ := hstep a φ₁ hφ₁
    refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun a' ha' => ?_⟩
    rcases Finset.mem_cons.1 ha' with rfl | haS'
    · exact ha_lim
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hS' a' haS') ε hε
      exact ⟨N, fun p hp => hN (ψ p.1, ψ p.2)
        ⟨hp.1.trans (hψ.id_le p.1), hp.2.trans (hψ.id_le p.2)⟩⟩

private theorem rellich_one_ball_cm {n k : ℕ} (hk : 1 ≤ k)
    (T U : Set PlaneCoord) (hT : IsOpen T) (hTc : IsCompact (closure T))
    (hU : IsOpen U) (hTU : closure T ⊆ U)
    (g : ℕ → PlaneCoord → Fin n → ℝ) (C : ℝ)
    (hg : ∀ j, IsChartSobolevVec U k 2 (g j))
    (hC : ∀ j, chartSobolevNormVec U k 2 (g j) ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec T (k - 1) 2 (g (ψ p.1) - g (ψ p.2)))
        atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hlim⟩ := region_rellich (τ := Unit) (ι := Fin n) hk
    (fun _ => T) (fun _ => U) (fun _ => hT) (fun _ => hTc) (fun _ => hU) (fun _ => hTU)
    (fun _ => g) C (fun _ => hg) (fun _ => hC)
  exact ⟨ψ, hψ, hlim ()⟩

set_option maxHeartbeats 800000 in
/-- Existence, boundedness, and compactness of the compactly supported smooth axial zero-order
multiplier `ξ ↦ α(y 1) • antiForm x (jField x.raw ξ) y` on a smooth Floer cylinder `x`. -/
theorem exists_compactMul_clm {x : FloerOperatorDatum}
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap)
    {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) {M : ℝ} (hM0 : 0 ≤ M)
    (hα_supp : ∀ s, M ≤ |s| → α s = 0) :
    ∃ T : W →L[ℝ] Y,
      (∀ w ξ, ms.rel w ξ → mt.rel (T w) (axialMulForm x α ξ)) ∧
      IsCompactOperator T := by
  classical
  letI := x.raw.target.σ.manifold
  letI := x.raw.target.σ.finite
  obtain ⟨c, hMc⟩ := exists_floerNormChoice_ge x.raw (M + 2)
  obtain ⟨W_c, _, _, _, ms_c, hms_c⟩ := FloerModels.proved.1 x c
  obtain ⟨Y_c, _, _, _, mt_c, hmt_c⟩ := FloerModels.proved.2.1 x c
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 x W W_c ms ms_c
  obtain ⟨eY_inv, heY_inv, _⟩ := FloerModels.proved.2.2.2 x Y_c Y mt_c mt
  have hk1 : 1 ≤ x.raw.k := by have := x.raw.small.1; omega
  have h4k : 4 ≤ x.raw.k := by have := x.raw.small.1; omega
  have hp : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  -- For any patch P of x.raw, the matrix of `ξ ↦ α(y 1) • (antiForm x (jField x.raw ξ) y (planeDir d))`
  -- is smooth on an open neighbourhood `U_P` of `closure P.region` because `x.raw.liftMap` is smooth.
  have hmat_patch : ∀ (P : FloerPatch x.raw) (d : Fin 2),
      ∃ (U_P : Set PlaneCoord) (_hU_P : IsOpen U_P) (_hcl : closure P.region ⊆ U_P)
        (Mat : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ),
        (∀ r : ℕ, ContDiffOn ℝ r (fun y a b => Mat y a b) U_P) ∧
        (∀ ξ : FloerAlong x.raw, ∀ y ∈ P.region,
          P.expr (component x d (axialMulForm x α ξ)) y = (Mat y).mulVec (P.expr ξ y)) := by
    intro P d
    let U₀ := x.raw.liftMap ⁻¹' (extChartAt x.raw.target.I P.base).source
    have hU₀ : IsOpen U₀ :=
      (isOpen_extChartAt_source (I := x.raw.target.I) P.base).preimage (Norm.continuous_liftMap x.raw)
    have hclU₀ : closure P.region ⊆ U₀ := P.inPatch
    have huC : ContDiffOn ℝ ∞ (fun y => extChartAt x.raw.target.I P.base (x.raw.liftMap y)) U₀ := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, x.raw.target.E) ∞
          (extChartAt x.raw.target.I P.base ∘ x.raw.liftMap) U₀ :=
        (contMDiffOn_extChartAt (I := x.raw.target.I) (x := P.base)).comp hsm.contMDiffOn
          (fun _ hy => (extChartAt_source (I := x.raw.target.I) P.base) ▸ hy)
      exact contMDiffOn_iff_contDiffOn.1 h1
    have hJclm : ContDiffOn ℝ ∞
        (fun y : PlaneCoord =>
          P.frame.toContinuousLinearMap.comp
            ((FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
              (extChartAt x.raw.target.I P.base (x.raw.liftMap y))).comp
              P.frame.symm.toContinuousLinearMap)) U₀ := by
      have hpair : ContDiffOn ℝ ∞
          (fun y : PlaneCoord => (y 1, extChartAt x.raw.target.I P.base (x.raw.liftMap y))) U₀ :=
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn.prod huC
      have hJm := FloerBridge.contDiffOn_jChartCLM x.raw.path.J x.raw.path.smoothJ P.base
      have hcomp : ContDiffOn ℝ ∞
          (fun y : PlaneCoord =>
            FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
              (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) U₀ :=
        hJm.comp hpair fun y hy => ⟨mem_univ _, (extChartAt x.raw.target.I P.base).map_source hy⟩
      have hcomp1 : ContDiffOn ℝ ∞
          (fun y : PlaneCoord =>
            (FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
              (extChartAt x.raw.target.I P.base (x.raw.liftMap y))).comp
              P.frame.symm.toContinuousLinearMap) U₀ :=
        ((ContinuousLinearMap.compL ℝ (Fin P.dim → ℝ) x.raw.target.E x.raw.target.E).flip
          P.frame.symm.toContinuousLinearMap).contDiff.comp_contDiffOn hcomp
      exact (ContinuousLinearMap.compL ℝ (Fin P.dim → ℝ) x.raw.target.E (Fin P.dim → ℝ)
        P.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hcomp1
    fin_cases d
    · let Mat : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ := fun y a b =>
        α (y 1) * (P.frame (FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
          (extChartAt x.raw.target.I P.base (x.raw.liftMap y))
          (P.frame.symm (Pi.single b 1))) a)
      have hMat_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => Mat y a b) U₀ := fun a b => by
        refine (contDiff_axial_fn hα).contDiffOn.mul ?_
        have hev : ContDiff ℝ ∞
            (fun L : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) => L (Pi.single b 1) a) := by
          let f1 : ((Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) →L[ℝ] (Fin P.dim → ℝ) :=
            ContinuousLinearMap.apply ℝ (Fin P.dim → ℝ) (Pi.single b (1 : ℝ))
          let f2 : (Fin P.dim → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
          exact (f2.comp f1).contDiff
        exact hev.comp_contDiffOn hJclm
      refine ⟨U₀, hU₀, hclU₀, Mat, fun r => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
        (hMat_sm a b).of_le (by exact_mod_cast le_top), fun ξ y hy => ?_⟩
      have hyU : y ∈ U₀ := hclU₀ (subset_closure hy)
      have hcomp0 : component x 0 (axialMulForm x α ξ) y =
          α (y 1) • (x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ξ y) := by
        simp [component, axialMulForm, antiForm_zero, jField]
      have hJeq : x.raw.toCoords P.base (x.raw.liftMap y)
          ((x.raw.path.J (y 1)).endo (x.raw.liftMap y) (ξ y)) =
          FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
            (extChartAt x.raw.target.I P.base (x.raw.liftMap y))
            (x.raw.toCoords P.base (x.raw.liftMap y) (ξ y)) := by
        exact (FloerBridge.jChartCLM_apply x.raw.path.J P.base hyU (y 1) (ξ y)).symm
      ext a
      change P.frame (x.raw.toCoords P.base (x.raw.liftMap y)
          (component x 0 (axialMulForm x α ξ) y)) a =
        (Mat y).mulVec (P.expr ξ y) a
      simp only [hcomp0, _root_.map_smul, hJeq, Matrix.mulVec, dotProduct, Mat,
        Pi.smul_apply, smul_eq_mul]
      set L : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
        P.frame.toContinuousLinearMap.comp
          ((FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
            (extChartAt x.raw.target.I P.base (x.raw.liftMap y))).comp
            P.frame.symm.toContinuousLinearMap)
      have hv : P.expr ξ y =
          ∑ b : Fin P.dim, P.expr ξ y b • (Pi.single b (1 : ℝ) : Fin P.dim → ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hLv : P.frame (FloerBridge.jChartCLM x.raw.path.J P.base (y 1)
          (extChartAt x.raw.target.I P.base (x.raw.liftMap y))
          (x.raw.toCoords P.base (x.raw.liftMap y) (ξ y))) a = L (P.expr ξ y) a := by
        simp only [L, FloerPatch.expr, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
        rfl
      rw [hLv]
      conv_lhs => rw [hv]
      rw [map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      ring
    · let Mat : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ := fun y =>
        (-α (y 1)) • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)
      have hMat_sm : ∀ (r : ℕ) (a b : Fin P.dim), ContDiffOn ℝ r (fun y => Mat y a b) univ :=
        fun r a b => by
          by_cases h : a = b
          · subst h
            exact ((contDiff_axial_fn hα).neg.of_le (by exact_mod_cast le_top)).contDiffOn.congr
              fun y _ => by simp [Mat]
          · exact (contDiffOn_const (c := (0 : ℝ))).congr fun y _ => by
              simp [Mat, Matrix.one_apply_ne h]
      refine ⟨univ, isOpen_univ, subset_univ _, Mat,
        fun r => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hMat_sm r a b,
        fun ξ y _ => ?_⟩
      have hcomp1 : component x 1 (axialMulForm x α ξ) y = (-α (y 1)) • ξ y := by
        change (α (y 1) • antiForm x (jField x.raw ξ) y) (planeDir 1) = (-α (y 1)) • ξ y
        rw [ContinuousLinearMap.smul_apply, antiForm_one]
        simp only [jField, (x.raw.path.J (y 1)).sq, smul_neg, neg_smul]
      ext a
      change P.frame (x.raw.toCoords P.base (x.raw.liftMap y)
          (component x 1 (axialMulForm x α ξ) y)) a =
        (Mat y).mulVec (P.expr ξ y) a
      simp only [FloerPatch.expr, hcomp1, Mat, neg_smul, Matrix.neg_mulVec,
        Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, _root_.map_smul, map_neg]
      rfl
  -- Tails of `axialMulForm x α ξ` vanish identically on `endStrip c.cut` because `M + 2 ≤ c.cut`.
  have htail_zero : ∀ (ξ : FloerAlong x.raw) (d : Fin 2) (b : Bool),
      IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
        (x.raw.tubeExpr b (c.tube b) (component x d (axialMulForm x α ξ))) ∧
      floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
        (x.raw.tubeExpr b (c.tube b) (component x d (axialMulForm x α ξ))) = 0 := by
    intro ξ d b
    set f_tube := x.raw.tubeExpr b (c.tube b) (component x d (axialMulForm x α ξ))
    have hae : ∀ᵐ y ∂volume.restrict (endStrip c.cut), f_tube y = 0 := by
      filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with y hy
      have habs : M ≤ |reflectAt b y 1| := by
        cases b with
        | true =>
          change M ≤ |y 1|
          rw [abs_of_pos (by linarith [hMc, hM0, show c.cut < y 1 from hy])]
          linarith [hMc, show c.cut < y 1 from hy]
        | false =>
          have hr1 : reflectAt false y 1 = -(y 1) := by
            simp [reflectAt, planeDir, EuclideanSpace.single_apply]; ring
          rw [hr1, abs_neg, abs_of_pos (by linarith [hMc, hM0, show c.cut < y 1 from hy])]
          linarith [hMc, show c.cut < y 1 from hy]
      have h0 : component x d (axialMulForm x α ξ) (reflectAt b y) = 0 := by
        change (α (reflectAt b y 1) • antiForm x (jField x.raw ξ) (reflectAt b y)) (planeDir d) = 0
        rw [hα_supp _ habs, zero_smul]; rfl
      simp [f_tube, FloerCylinderInput.tubeExpr, h0]
    have hjet0 : FloerTailJet (x.raw.k - 1) c.cut f_tube (fun _ _ _ => 0) :=
      fun i ab _ => ⟨word_congr_left_cm (hae.mono fun y hy => (congrFun hy i).symm) _ (word_zero_cm _ _),
        fun _ => rfl, aestronglyMeasurable_zero⟩
    have hpow0 : floerTailJetPow (n := (c.tube b).n) (x.raw.k - 1) x.raw.δ c.cut
        (fun _ _ _ => (0 : ℝ)) = 0 := by
      unfold floerTailJetPow
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have h0f : ∀ y : PlaneCoord,
          ENNReal.ofReal ((0 : ℝ) ^ 2 * Real.exp (2 * x.raw.δ * y 1)) = 0 := fun y => by simp
      exact (lintegral_congr h0f).trans lintegral_zero
    refine ⟨(isFloerTail_iff_bound _ _ _ _).mpr ⟨fun _ _ _ => 0, hjet0, by
      change floerTailJetPow (n := (c.tube b).n) (x.raw.k - 1) x.raw.δ c.cut (fun _ _ _ => 0) < ⊤
      rw [hpow0]; exact ENNReal.zero_lt_top⟩, ?_⟩
    unfold floerTailNorm
    have hle0 : (⨅ (G : Fin (c.tube b).n → ℕ × ℕ → PlaneCoord → ℝ)
        (_ : FloerTailJet (x.raw.k - 1) c.cut f_tube G),
        floerTailJetPow (x.raw.k - 1) x.raw.δ c.cut G) ≤ 0 :=
      (iInf₂_le (f := fun G (_ : FloerTailJet (x.raw.k - 1) c.cut f_tube G) =>
        floerTailJetPow (x.raw.k - 1) x.raw.δ c.cut G) (fun _ _ _ => (0 : ℝ)) hjet0).trans hpow0.le
    rw [le_zero_iff.1 hle0, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]
  -- Patch bounds for `axialMulForm x α` (in `W^{k-1,2}` in terms of `W^{k-1,2}` of `ξ`)
  have hpatch_bd : ∀ (P : FloerPatch x.raw) (d : Fin 2), ∃ C_P : ℝ, 0 < C_P ∧
      ∀ ξ : FloerAlong x.raw, IsChartSobolevVec P.region (x.raw.k - 1) 2 (P.expr ξ) →
        IsChartSobolevVec P.region (x.raw.k - 1) 2 (P.expr (component x d (axialMulForm x α ξ))) ∧
        chartSobolevNormVec P.region (x.raw.k - 1) 2 (P.expr (component x d (axialMulForm x α ξ))) ≤
          C_P * chartSobolevNormVec P.region (x.raw.k - 1) 2 (P.expr ξ) := by
    intro P d
    obtain ⟨U_P, hU_P, hcl_P, Mat, hMsm, hMeq⟩ := hmat_patch P d
    obtain ⟨C_P, hCP0, hCP⟩ :=
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
        (Fin P.dim) U_P hU_P Mat hMsm (x.raw.k - 1) 2 hp P.region P.isOpen_region
        ⟨P.isCompact_closure, hcl_P⟩
    refine ⟨max C_P 1, by positivity, fun ξ hξ => ?_⟩
    have hres := hCP (P.expr ξ) hξ
    have hae : ∀ i : Fin P.dim,
        (fun y => P.expr (component x d (axialMulForm x α ξ)) y i) =ᵐ[volume.restrict P.region]
          fun y => (Mat y).mulVec (P.expr ξ y) i := fun i => by
      filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
      exact congrFun (hMeq ξ y hy) i
    have hsob : IsChartSobolevVec P.region (x.raw.k - 1) 2
        (P.expr (component x d (axialMulForm x α ξ))) := fun i =>
      (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
        (x.raw.k - 1) 2 hp _ _ (hae i).symm (hres.1 i)).1
    have hnorm : chartSobolevNormVec P.region (x.raw.k - 1) 2
        (P.expr (component x d (axialMulForm x α ξ))) =
        chartSobolevNormVec P.region (x.raw.k - 1) 2 (fun y => (Mat y).mulVec (P.expr ξ y)) :=
      Finset.sum_congr rfl fun i _ =>
        ((ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
          (x.raw.k - 1) 2 hp _ _ (hae i).symm (hres.1 i)).2.2).symm
    rw [hnorm]
    exact ⟨hsob, hres.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (normVec_nonneg _ _ _))⟩
  -- Build bounded `Tc : W_c →L[ℝ] Y_c`
  choose Cp hCp0 hCp using fun (j : Fin c.m) (d : Fin 2) => hpatch_bd (c.patch j) d
  let C_op : ℝ := ∑ d : Fin 2, ∑ j : Fin c.m, Cp j d
  have hsob_down : ∀ (U : Set PlaneCoord) (ι : Type) [Fintype ι] (f : PlaneCoord → ι → ℝ),
      IsChartSobolevVec U x.raw.k 2 f →
      IsChartSobolevVec U (x.raw.k - 1) 2 f ∧
      chartSobolevNormVec U (x.raw.k - 1) 2 f ≤ chartSobolevNormVec U x.raw.k 2 f := by
    intro U ι _ f hf
    refine ⟨fun i => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · obtain ⟨G, hG⟩ := hf i
      refine ⟨G, fun ab hab => hG ab ?_⟩
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      omega
    · unfold chartSobolevNorm chartSobolevENorm
      have hsub : chartSobolevNormPow U (x.raw.k - 1) 2 (fun y => f y i) ≤
          chartSobolevNormPow U x.raw.k 2 (fun y => f y i) := by
        refine le_iInf₂ fun G hG => ?_
        have hG' : HasChartWeakJet U (x.raw.k - 1) 2 (fun y => f y i) G := fun ab hab =>
          hG ab (by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
            omega)
        refine (iInf₂_le G hG').trans ?_
        refine Finset.sum_le_sum_of_subset fun ab hab => ?_
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega
      have hfin : chartSobolevNormPow U x.raw.k 2 (fun y => f y i) ≠ ⊤ := by
        obtain ⟨G, hG⟩ := hf i
        refine ne_top_of_le_ne_top (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne (iInf₂_le G hG)
        have hlt := (hG ab hab).2.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt ⊢
        by_contra htop
        push_neg at htop
        change ⊤ ≤ ∫⁻ x in U, ‖G ab x‖ₑ ^ (2 : ℝ) at htop
        rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
        exact lt_irrefl ⊤ hlt
      exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
        (ENNReal.rpow_le_rpow hsub (by norm_num))
  have hmem_bd : ∀ ξ ∈ c.sourceCarrier,
      axialMulForm x α ξ ∈ c.targetCarrier ∧
      c.targetNorm (axialMulForm x α ξ) ≤ C_op * c.sourceNorm ξ := by
    intro ξ hξ
    have hper : IsPeriodicAE (axialMulForm x α ξ) := by
      filter_upwards [hξ.1] with y hy
      have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      have hlift : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y := by
        show x.raw.map.u ((y + planeDir 0) 0, (y + planeDir 0) 1) = x.raw.map.u (y 0, y 1)
        rw [h0, h1, AddCircle.coe_add_period]
      ext v
      simp only [axialMulForm, ContinuousLinearMap.smul_apply, h1, antiForm_apply, jField, hy]
      rw [hlift]
    have hanti : AntiLinearForm x.raw (axialMulForm x α ξ) := by
      filter_upwards [antiForm_antilinear (jField x.raw ξ)] with y hy v
      simp only [axialMulForm, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
    have hloc : ∀ d : Fin 2, x.raw.IsLocalSobolev (x.raw.k - 1) (component x d (axialMulForm x α ξ)) := by
      intro d P
      obtain ⟨_, _, hP⟩ := hpatch_bd P d
      exact (hP ξ (hsob_down P.region _ _ (hξ.2.1 P)).1).1
    refine ⟨⟨hper, hanti, fun d => ⟨hloc d, fun b => (htail_zero ξ d b).1⟩⟩, ?_⟩
    unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm FloerNormChoice.sourceNorm
    have hle : ∑ d : Fin 2,
        ((∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2
          ((c.patch j).expr (component x d (axialMulForm x α ξ)))) +
          ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (component x d (axialMulForm x α ξ)))) ≤
        C_op * ((∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ)) +
          ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) := by
      have ht0 : ∀ d : Fin 2, ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
            (x.raw.tubeExpr b (c.tube b) (component x d (axialMulForm x α ξ))) = 0 :=
        fun d => Finset.sum_eq_zero fun b _ => (htail_zero ξ d b).2
      simp_rw [ht0, add_zero]
      have hsrc_nn : ∀ j : Fin c.m,
          chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) ≤
            (∑ i : Fin c.m, chartSobolevNormVec (c.patch i).region x.raw.k 2 ((c.patch i).expr ξ)) +
              ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) :=
        fun j => (Finset.single_le_sum
            (f := fun i => chartSobolevNormVec (c.patch i).region x.raw.k 2 ((c.patch i).expr ξ))
            (fun i _ => normVec_nonneg _ _ _) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
      calc ∑ d : Fin 2, ∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region (x.raw.k - 1) 2
              ((c.patch j).expr (component x d (axialMulForm x α ξ)))
          ≤ ∑ d : Fin 2, ∑ j : Fin c.m,
              Cp j d * chartSobolevNormVec (c.patch j).region x.raw.k 2 ((c.patch j).expr ξ) :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun j _ =>
              (hCp j d ξ (hsob_down _ _ _ (hξ.2.1 (c.patch j))).1).2.trans
                (mul_le_mul_of_nonneg_left (hsob_down _ _ _ (hξ.2.1 (c.patch j))).2 (hCp0 j d).le)
        _ ≤ ∑ d : Fin 2, ∑ j : Fin c.m,
              Cp j d * ((∑ i : Fin c.m, chartSobolevNormVec (c.patch i).region x.raw.k 2 ((c.patch i).expr ξ)) +
                ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hsrc_nn j) (hCp0 j d).le
        _ = C_op * _ := by simp only [C_op, Finset.sum_mul]
    exact hle
  have fwd : ∀ w : W_c, ∃ v : Y_c, ∀ ξ, ms_c.rel w ξ → mt_c.rel v (axialMulForm x α ξ) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := ms_c.isRealization.exists_rep w
    obtain ⟨v, hv⟩ := mt_c.isRealization.surj _
      (hmt_c ▸ (hmem_bd ξ₀ (hms_c ▸ ms_c.isRealization.rep_mem w ξ₀ hξ₀)).1)
    refine ⟨v, fun ξ hξ => ?_⟩
    have hsub := ms_c.isRealization.rel_add _ _ _ _ hξ₀ (ms_c.isRealization.rel_smul (-1) _ _ hξ)
    have h0 : c.sourceNorm (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      have := ms_c.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hms_c] at this
      exact this.symm
    have h0' : c.targetNorm (axialMulForm x α (ξ₀ + (-1 : ℝ) • ξ)) = 0 := by
      have hbd := (hmem_bd _ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hsub)).2
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd (Finset.sum_nonneg fun _ _ => FloerModels.alongNorm_nonneg _)
    obtain ⟨v', hv'⟩ := mt_c.isRealization.surj _
      (hmt_c ▸ (hmem_bd ξ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hξ)).1)
    have hvsub := mt_c.isRealization.rel_add _ _ _ _ hv (mt_c.isRealization.rel_smul (-1) _ _ hv')
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, mt_c.isRealization.norm_rep _ _ hvsub, hmt_c]
      have heq : axialMulForm x α ξ₀ + (-1 : ℝ) • axialMulForm x α ξ =
          axialMulForm x α (ξ₀ + (-1 : ℝ) • ξ) := by
        funext y; ext u
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, axialMulForm, antiForm_apply, jField, map_add,
          _root_.map_smul, neg_one_smul, Pi.neg_apply, ContinuousLinearMap.neg_apply,
          map_neg, smul_add, smul_neg, neg_add]
        abel
      rw [heq]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  choose f hf using fwd
  let Lf : W_c →ₗ[ℝ] Y_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        obtain ⟨ζ, hζ⟩ := ms_c.isRealization.exists_rep v
        have h1 := hf _ _ (ms_c.isRealization.rel_add _ _ _ _ hξ hζ)
        have heq : axialMulForm x α (ξ + ζ) = axialMulForm x α ξ + axialMulForm x α ζ := by
          funext y; ext w
          simp only [Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            axialMulForm, antiForm_apply, jField, map_add, smul_add]
          abel
        rw [heq] at h1
        exact mt_c.isRealization.unique _ _ _ h1
          (mt_c.isRealization.rel_add _ _ _ _ (hf _ _ hξ) (hf _ _ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
        have h1 := hf _ _ (ms_c.isRealization.rel_smul r _ _ hξ)
        have heq : axialMulForm x α (r • ξ) = r • axialMulForm x α ξ := by
          funext y; ext w
          simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, axialMulForm, antiForm_apply,
            jField, _root_.map_smul]
          module
        rw [heq] at h1
        exact mt_c.isRealization.unique _ _ _ h1
          (mt_c.isRealization.rel_smul r _ _ (hf _ _ hξ)) }
  let Tc : W_c →L[ℝ] Y_c := Lf.mkContinuous C_op fun u => by
    obtain ⟨ξ, hξ⟩ := ms_c.isRealization.exists_rep u
    change ‖f u‖ ≤ C_op * ‖u‖
    rw [ms_c.isRealization.norm_rep _ _ hξ, mt_c.isRealization.norm_rep _ _ (hf _ _ hξ), hms_c, hmt_c]
    exact (hmem_bd ξ (hms_c ▸ ms_c.isRealization.rep_mem _ _ hξ)).2
  -- Prove compactness of `Tc` via `region_rellich` on finite balls covering `closure (c.patch j) ∩ {|y 1| ≤ M + 1/2}`.
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hcov_ball : ∀ j : Fin c.m,
      ∃ (s : Finset PlaneCoord) (r : PlaneCoord → ℝ),
        (∀ z ∈ s, 0 < r z ∧
          closedBall z (2 * r z) ⊆ x.raw.liftMap ⁻¹' (extChartAt x.raw.target.I (c.patch j).base).source) ∧
        (c.patch j).region ⊆
          (⋃ z ∈ s, ball z (r z) ∩ (c.patch j).region) ∪
          ((c.patch j).region ∩ {y : PlaneCoord | M < |y 1|}) := by
    intro j
    let P := c.patch j
    let K : Set PlaneCoord := closure P.region ∩ {y : PlaneCoord | |y 1| ≤ M + 1 / 2}
    have hKc : IsCompact K := P.isCompact_closure.inter_right (isClosed_le h1c.abs continuous_const)
    have hO : IsOpen (x.raw.liftMap ⁻¹' (extChartAt x.raw.target.I P.base).source) :=
      (isOpen_extChartAt_source (I := x.raw.target.I) P.base).preimage (Norm.continuous_liftMap x.raw)
    have hball_ex : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆
        x.raw.liftMap ⁻¹' (extChartAt x.raw.target.I P.base).source := by
      intro z hz
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO z (P.inPatch hz.1)
      exact ⟨ρ / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
    choose r_fn hr_fn using fun z : K => hball_ex z.1 z.2
    let r : PlaneCoord → ℝ := fun z => if hz : z ∈ K then r_fn ⟨z, hz⟩ else 1
    obtain ⟨s, hsK, hcovK⟩ := hKc.elim_nhds_subcover (fun z => ball z (r z)) fun z hz =>
      Metric.ball_mem_nhds z (by simp only [r, dif_pos hz]; exact (hr_fn ⟨z, hz⟩).1)
    refine ⟨s, r, fun z hz => by simpa only [r, dif_pos (hsK z hz)] using hr_fn ⟨z, hsK z hz⟩,
      fun y hy => ?_⟩
    by_cases hy1 : M < |y 1|
    · exact Or.inr ⟨hy, hy1⟩
    · have hyK : y ∈ K := ⟨subset_closure hy, (not_lt.1 hy1).trans (by linarith)⟩
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcovK hyK)
      exact Or.inl (mem_iUnion₂.2 ⟨z, hz, hyz, hy⟩)
  choose s_p r_p hs_p hcov_p using hcov_ball
  let τ := Σ j : Fin c.m, {z : PlaneCoord // z ∈ s_p j}
  let idx : Finset τ := Finset.univ.sigma fun j => (s_p j).attach
  let P_big : τ → FloerPatch x.raw := fun t =>
    let P := c.patch t.1
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := ball t.2.1 (2 * r_p t.1 t.2.1)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
      inPatch := closure_ball_subset_closedBall.trans (hs_p t.1 t.2.1 t.2.2).2 }
  let P_sm : τ → FloerPatch x.raw := fun t =>
    let P := c.patch t.1
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := ball t.2.1 (r_p t.1 t.2.1)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
      inPatch := closure_ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith [(hs_p t.1 t.2.1 t.2.2).1])).trans
          (hs_p t.1 t.2.1 t.2.2).2) }
  have hPbig_bd : ∀ t : τ, ∃ C_t : ℝ, 0 ≤ C_t ∧
      ∀ ξ ∈ c.sourceCarrier,
        chartSobolevNormVec (P_big t).region x.raw.k 2 ((P_big t).expr ξ) ≤ C_t * c.sourceNorm ξ := by
    intro t
    obtain ⟨C_t, hC0, hC⟩ := Bound.patchBound x c x.raw.k h4k le_rfl (P_big t)
    exact ⟨C_t, hC0, fun ξ hξ => hC ξ hξ.1 hξ.2.1 hξ.2.2⟩
  choose C_big hC_big0 hC_big using hPbig_bd
  choose M_sm hM_sm0 hM_sm using fun (t : τ) (d : Fin 2) => hpatch_bd (P_sm t) d
  have hTc_comp : IsCompactOperator Tc := by
    refine compact_of_seq Tc fun w hw => ?_
    choose ξ hξ using fun n => ms_c.isRealization.exists_rep (w n)
    have hξ_mem : ∀ n, ξ n ∈ c.sourceCarrier := fun n => hms_c ▸ ms_c.isRealization.rep_mem _ _ (hξ n)
    have hξ_norm : ∀ n, c.sourceNorm (ξ n) ≤ 1 := fun n => by
      rw [← hms_c, ← ms_c.isRealization.norm_rep _ _ (hξ n)]; exact hw n
    obtain ⟨φ, hφ, hφ_lim⟩ := exists_subseq_finset_tendsto_cm
      (fun (t : τ) (n m : ℕ) =>
        chartSobolevNormVec (P_sm t).region (x.raw.k - 1) 2
          ((P_sm t).expr (ξ n) - (P_sm t).expr (ξ m)))
      (fun t φ₁ _ =>
        rellich_one_ball_cm hk1 (P_sm t).region (P_big t).region
          isOpen_ball (P_sm t).isCompact_closure isOpen_ball
          (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (by linarith [(hs_p t.1 t.2.1 t.2.2).1])))
          (fun n => (P_big t).expr (ξ (φ₁ n))) (C_big t)
          (fun n => (hξ_mem (φ₁ n)).2.1 (P_big t))
          (fun n => (hC_big t _ (hξ_mem (φ₁ n))).trans (by nlinarith [hC_big0 t, hξ_norm (φ₁ n)])))
      idx
    refine ⟨φ, hφ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
    have hnorm_le : ∀ n m : ℕ, ‖Tc (w (φ n)) - Tc (w (φ m))‖ ≤
        ∑ d : Fin 2, ∑ t ∈ idx,
          M_sm t d * chartSobolevNormVec (P_sm t).region (x.raw.k - 1) 2
            ((P_sm t).expr (ξ (φ n)) - (P_sm t).expr (ξ (φ m))) := by
      intro n m
      have hsub_src : ms_c.rel (w (φ n) - w (φ m)) (ξ (φ n) - ξ (φ m)) := by
        have h1 := ms_c.isRealization.rel_add _ _ _ _ (hξ (φ n))
          (ms_c.isRealization.rel_smul (-1) _ _ (hξ (φ m)))
        simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
      have hsub_tgt : mt_c.rel (Tc (w (φ n)) - Tc (w (φ m)))
          (axialMulForm x α (ξ (φ n) - ξ (φ m))) := by
        rw [← map_sub]
        exact hf _ _ hsub_src
      rw [mt_c.isRealization.norm_rep _ _ hsub_tgt, hmt_c]
      unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
      refine Finset.sum_le_sum fun d _ => ?_
      have htz : ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ c.cut
          (x.raw.tubeExpr b (c.tube b) (fun y => (axialMulForm x α (ξ (φ n) - ξ (φ m)) y) (planeDir d))) = 0 :=
        Finset.sum_eq_zero fun b _ => (htail_zero _ d b).2
      rw [htz, add_zero]
      rw [show ∑ t ∈ idx, M_sm t d * chartSobolevNormVec (P_sm t).region (x.raw.k - 1) 2
            ((P_sm t).expr (ξ (φ n)) - (P_sm t).expr (ξ (φ m))) =
          ∑ j : Fin c.m, ∑ z ∈ (s_p j).attach,
            M_sm ⟨j, z⟩ d * chartSobolevNormVec (P_sm ⟨j, z⟩).region (x.raw.k - 1) 2
              ((P_sm ⟨j, z⟩).expr (ξ (φ n)) - (P_sm ⟨j, z⟩).expr (ξ (φ m))) from
        Finset.sum_sigma _ _ _]
      refine Finset.sum_le_sum fun j _ => ?_
      let P := c.patch j
      let W₀ := P.region ∩ {y : PlaneCoord | M < |y 1|}
      have hW₀ : IsOpen W₀ := P.isOpen_region.inter (isOpen_lt continuous_const h1c.abs)
      have hzero_W₀ : P.expr (component x d (axialMulForm x α (ξ (φ n) - ξ (φ m)))) =ᵐ[volume.restrict W₀] 0 := by
        filter_upwards [ae_restrict_mem hW₀.measurableSet] with y hy
        have h0 : component x d (axialMulForm x α (ξ (φ n) - ξ (φ m))) y = 0 := by
          change (α (y 1) • antiForm x (jField x.raw (ξ (φ n) - ξ (φ m))) y) (planeDir d) = 0
          rw [hα_supp _ (le_of_lt hy.2), zero_smul]; rfl
        simp [FloerPatch.expr, h0]
      have hsob_P : IsChartSobolevVec P.region (x.raw.k - 1) 2
          (P.expr (component x d (axialMulForm x α (ξ (φ n) - ξ (φ m))))) :=
        ((hmt_c ▸ mt_c.isRealization.rep_mem _ _ hsub_tgt).2.2 d).1 P
      have hsub := chartSobolevNormVec_le_finset_sum_cm (s_p j).attach P.region W₀
        P.isOpen_region hW₀ inter_subset_left
        (fun z => ball z.1 (r_p j z.1) ∩ P.region)
        (fun z _ => isOpen_ball.inter P.isOpen_region) (fun _ _ => inter_subset_right)
        (fun y hy => by
          rcases hcov_p j hy with h1 | h2
          · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h1
            exact Or.inl (mem_iUnion₂.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hyz⟩)
          · exact Or.inr h2)
        hsob_P hzero_W₀
      refine hsub.trans (Finset.sum_le_sum fun z _ => ?_)
      have hsob_sm : IsChartSobolevVec (P_sm ⟨j, z⟩).region (x.raw.k - 1) 2
          ((P_sm ⟨j, z⟩).expr (ξ (φ n) - ξ (φ m))) :=
        (hsob_down _ _ _ ((hms_c ▸ ms_c.isRealization.rep_mem _ _ hsub_src).2.1 (P_sm ⟨j, z⟩))).1
      have hbd := hM_sm ⟨j, z⟩ d (ξ (φ n) - ξ (φ m)) hsob_sm
      have hrest := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNormVec_restrict
        (P_sm ⟨j, z⟩).region (ball z.1 (r_p j z.1) ∩ P.region)
        (isOpen_ball.inter P.isOpen_region) inter_subset_left (x.raw.k - 1) 2 hbd.1
      have hexpr_sub : (P_sm ⟨j, z⟩).expr (ξ (φ n) - ξ (φ m)) =
          (P_sm ⟨j, z⟩).expr (ξ (φ n)) - (P_sm ⟨j, z⟩).expr (ξ (φ m)) := by
        funext y; simp [FloerPatch.expr, map_sub]
      rw [hexpr_sub] at hbd
      exact hrest.trans hbd.2
    have hsum_lim : Tendsto (fun p : ℕ × ℕ =>
        ∑ d : Fin 2, ∑ t ∈ idx,
          M_sm t d * chartSobolevNormVec (P_sm t).region (x.raw.k - 1) 2
            ((P_sm t).expr (ξ (φ p.1)) - (P_sm t).expr (ξ (φ p.2))))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _d : Fin 2, ∑ _t ∈ idx, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finset_sum Finset.univ fun d _ => tendsto_finset_sum idx fun t ht => by
        have h := (hφ_lim t ht).const_mul (M_sm t d)
        rwa [mul_zero] at h
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsum_lim) ε hε
    refine ⟨max N.1 N.2, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hnm := hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (hM_sm0 _ _).le (normVec_nonneg _ _ _))] at hnm
    exact (hnorm_le n m).trans_lt hnm
  let T : W →L[ℝ] Y := (eY_inv : Y_c →L[ℝ] Y).comp (Tc.comp (eW : W →L[ℝ] W_c))
  refine ⟨T, fun w ξ hw => heY_inv _ _ (hf (eW w) ξ (heW w ξ hw)), ?_⟩
  have h1 : IsCompactOperator (Tc.comp (eW : W →L[ℝ] W_c)) :=
    hTc_comp.comp_clm (eW : W →L[ℝ] W_c)
  exact h1.clm_comp (eY_inv : Y_c →L[ℝ] Y)

/-! ### 4. Exact commutator identity `[D_c, M_φ] = M_{-(1/2) * deriv φ}` -/

private theorem projDs_toCoords_cm {x : FloerOperatorDatum}
    (P : FloerPatch x.raw) {y : PlaneCoord} (hyP : y ∈ P.region) (ξ : FloerAlong x.raw)
    (v : PlaneCoord) :
    x.raw.toCoords P.base (x.raw.liftMap y)
        ((-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v) =
      cylinderProject (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.vCoord ξ y)) (floerTS v) := by
  letI := x.raw.target.σ.manifold
  have hm : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
    P.inPatch (subset_closure hyP)
  have h1 : (x.raw.localChart P.base).symm (x.raw.localMap P.base (floerTS y)) = x.raw.liftMap y :=
    (extChartAt x.raw.target.I P.base).left_inv hm
  have hfc : x.raw.fromCoords P.base (x.raw.localMap P.base (floerTS y)) (P.vCoord ξ y) = ξ y :=
    Connection.fromCoords_toCoords x.raw P.base hm.1 (ξ y)
  have hcx : x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y))
      (P.vCoord ξ y) =
      x.raw.toCoords P.base (x.raw.liftMap y) (jField x.raw ξ y) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1]
    exact congrArg (x.raw.toCoords P.base (x.raw.liftMap y)) (congrArg _ hfc)
  have hanti : (-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v =
      (1 / 2 : ℝ) • (v 1 • ξ y - v 0 • jField x.raw ξ y) := by
    rw [antiForm_apply]
    have hjj : jField x.raw (jField x.raw ξ) y = -(ξ y) :=
      (x.raw.path.J (y 1)).sq (x.raw.liftMap y) (ξ y)
    rw [hjj, smul_neg, ← sub_eq_add_neg, neg_smul, ← smul_neg, neg_sub]
  rw [hanti, _root_.map_smul, map_sub, _root_.map_smul, _root_.map_smul]
  unfold cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    cylinderRotation, floerTS]
  dsimp only [floerTS] at hcx
  rw [neg_smul, map_neg, _root_.map_smul, hcx, sub_eq_add_neg]
  rfl

private theorem principalValue_smul_add_cm {x : FloerOperatorDatum}
    (C : FloerConnectionData x.raw) (a : x.raw.target.M) (z : ℝ × ℝ) (c : ℝ)
    (ξ : x.raw.target.E) (D dD L : (ℝ × ℝ) →L[ℝ] x.raw.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (x.raw.complexAt z.2 a (x.raw.localMap a z)) L v := by
  have h0 : c • ξ = c • ξ + 0 := (add_zero _).symm
  rw [h0, FloerOperatorBound.principalValue_add, FloerOperatorBound.principalValue_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  congr 1
  unfold floerPrincipalValue
  dsimp only
  have hpt : floerPrincipalTensor C .trajectory a z (x.raw.localMap a z) 0 D L = L := by
    apply ContinuousLinearMap.ext; intro w; rw [floerPrincipalTensor_apply]; simp
  rw [hpt]

/-- Exact commutator identity for a smooth axial cutoff `φ`:
`D_c (φ • w) - φ • (D_c w) = K w` where `K` multiplies by `(-(1/2) * deriv φ (y 1)) • antiForm x (jField ξ)`. -/
theorem comm_cut_floer {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (D_c : W →L[ℝ] Y) (hD_c : RealizesFloerDerivativeOn ms mt D_c)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (M_φW : W →L[ℝ] W) (hMW : ∀ w ξ, ms.rel w ξ → ms.rel (M_φW w) (fun y => φ (y 1) • ξ y))
    (M_φY : Y →L[ℝ] Y) (hMY : ∀ y η, mt.rel y η → mt.rel (M_φY y) (fun z => φ (z 1) • η z))
    (K : W →L[ℝ] Y)
    (hK : ∀ w ξ, ms.rel w ξ → mt.rel (K w) (axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ)) :
    D_c.comp M_φW - M_φY.comp D_c = K := by
  ext w
  obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
  obtain ⟨η₀, hη₀⟩ := mt.isRealization.exists_rep (D_c w)
  obtain ⟨η₁, hη₁⟩ := mt.isRealization.exists_rep (D_c (M_φW w))
  obtain ⟨C⟩ := hD_c.1
  have hweq0 : FloerWeakEquation C .trajectory ξ η₀ :=
    (hD_c.2 C w ξ hξ η₀ (mt.isRealization.rep_mem _ _ hη₀)).1 hη₀
  have hweq1 : FloerWeakEquation C .trajectory (fun y => φ (y 1) • ξ y) η₁ :=
    (hD_c.2 C (M_φW w) _ (hMW w ξ hξ) η₁ (mt.isRealization.rep_mem _ _ hη₁)).1 hη₁
  -- Pointwise a.e. equality `η₁ - φ • η₀ = axialMulForm x (-(1/2) * deriv φ) ξ`
  have key : ∀ P : FloerPatch x.raw, ∀ᵐ y : PlaneCoord, y ∈ P.region →
      η₁ y - φ (y 1) • η₀ y = axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ y := by
    intro P
    obtain ⟨U, V, hj0⟩ := (hweq0 P).1
    have hVmul : P.IsFirstJet (fun y => φ (y 1) • ξ y) U
        (fun d y => φ (y 1) • V d y +
          (if d = 1 then deriv φ (y 1) • P.vCoord ξ y else 0)) := by
      refine ⟨hj0.1, fun d => ?_⟩
      have hd0 := hj0.2 d
      have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => φ (z 1)) y (planeDir d) =
          if d = 1 then deriv φ (y 1) else 0 := by
        intro y
        have h1 := ((hφ.differentiable (by simp) (y 1)).hasDerivAt.comp_hasFDerivAt y
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).fderiv
        change fderiv ℝ (φ ∘ ⇑(EuclideanSpace.proj (1 : Fin 2))) y (planeDir d) = _
        rw [h1]
        fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
      have hsm_φ : ContDiff ℝ ∞ (fun z : PlaneCoord => φ (z 1)) := contDiff_axial_fn hφ
      intro i
      have hprod := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier
        P.region P.isOpen_region (planeDir d) (fun z => φ (z 1))
        (fun y => P.frame (P.vCoord ξ y) i) (fun y => P.frame (V d y) i)
        (fun r => (hsm_φ.of_le (by exact_mod_cast le_top)).contDiffOn) (hd0 i)
      have hfun : (fun y => P.frame (P.vCoord (fun z => φ (z 1) • ξ z) y) i) =
          fun y => φ (y 1) * P.frame (P.vCoord ξ y) i := by
        funext y; simp [FloerPatch.vCoord, _root_.map_smul, smul_eq_mul]
      have hder : (fun y => P.frame (φ (y 1) • V d y +
          (if d = 1 then deriv φ (y 1) • P.vCoord ξ y else 0)) i) =
          fun y => φ (y 1) * P.frame (V d y) i +
            P.frame (P.vCoord ξ y) i * fderiv ℝ (fun z => φ (z 1)) y (planeDir d) := by
        funext y
        rw [hfd y]
        split_ifs <;> simp [_root_.map_smul, map_add, smul_eq_mul, mul_comm]
      rw [hfun, hder]
      exact hprod
    obtain ⟨U₁, V₁, hj1⟩ := (hweq1 P).1
    have hVeq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region,
        V₁ d y = φ (y 1) • V d y + (if d = 1 then deriv φ (y 1) • P.vCoord ξ y else 0) := by
      intro d
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (V₁ d y) i = P.frame (φ (y 1) • V d y +
            (if d = 1 then deriv φ (y 1) • P.vCoord ξ y else 0)) i := fun i =>
        FloerThickening.Bridge.weak_unique P.isOpen_region (hj1.2 d i) (hVmul.2 d i)
      filter_upwards [ae_all_iff.2 hcomp] with y hy
      exact P.frame.injective (funext hy)
    have hUeq : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U₁ d y = U d y := by
      intro d
      have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict P.region,
          P.frame (U₁ d y) i = P.frame (U d y) i := fun i =>
        FloerThickening.Bridge.weak_unique P.isOpen_region (hj1.1 d i) (hj0.1 d i)
      filter_upwards [ae_all_iff.2 hcomp] with y hy
      exact P.frame.injective (funext hy)
    have h0 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 ((hweq0 P).2 U V hj0)
    have h1 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 ((hweq1 P).2 U₁ V₁ hj1)
    have hU0 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 (hUeq 0)
    have hU1 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 (hUeq 1)
    have hV0 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 (hVeq 0)
    have hV1 := (ae_restrict_iff' P.isOpen_region.measurableSet).1 (hVeq 1)
    filter_upwards [h0, h1, hU0, hU1, hV0, hV1] with y hy0 hy1 hu0 hu1 hv0 hv1 hyP
    have hU_clm : FloerColumns.atPoint (F := x.raw) U₁ y = FloerColumns.atPoint (F := x.raw) U y := by
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', hu0 hyP, hu1 hyP]
    let S0 : (ℝ × ℝ) →L[ℝ] x.raw.target.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.vCoord ξ y)
    have hV_clm : FloerColumns.atPoint (F := x.raw) V₁ y =
        φ (y 1) • FloerColumns.atPoint (F := x.raw) V y + deriv φ (y 1) • S0 := by
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, S0, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hv0 hyP, hv1 hyP, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero]
      module
    have hξ_c : P.vCoord (fun z => φ (z 1) • ξ z) y = φ (y 1) • P.vCoord ξ y := by
      simp [FloerPatch.vCoord]
    letI := x.raw.target.σ.manifold
    have hm : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
      P.inPatch (subset_closure hyP)
    have inj : ∀ u : x.raw.target.E,
        x.raw.fromCoords P.base (extChartAt x.raw.target.I P.base (x.raw.liftMap y))
          (x.raw.toCoords P.base (x.raw.liftMap y) u) = u :=
      Connection.fromCoords_toCoords x.raw P.base hm.1
    apply ContinuousLinearMap.ext; intro v
    have hη1 : x.raw.toCoords P.base (x.raw.liftMap y) (η₁ y v) =
        φ (y 1) • x.raw.toCoords P.base (x.raw.liftMap y) (η₀ y v) +
        deriv φ (y 1) • cylinderProject
          (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
          S0 (floerTS v) := by
      rw [hy1 hyP v, hξ_c, hU_clm, hV_clm, principalValue_smul_add_cm, hy0 hyP v]
      congr 1
      simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
      module
    have hcomm : x.raw.toCoords P.base (x.raw.liftMap y)
        (axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ y v) =
        deriv φ (y 1) • cylinderProject
          (x.raw.complexAt (floerTS y).2 P.base (x.raw.localMap P.base (floerTS y)))
          S0 (floerTS v) := by
      have heq : axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ y v =
          deriv φ (y 1) • ((-(1 / 2 : ℝ)) • antiForm x (jField x.raw ξ) y v) := by
        simp only [axialMulForm, ContinuousLinearMap.smul_apply, smul_smul]; congr 1; ring
      rw [heq, _root_.map_smul, projDs_toCoords_cm P hyP ξ v]
    have hto : x.raw.toCoords P.base (x.raw.liftMap y) ((η₁ y - φ (y 1) • η₀ y) v) =
        x.raw.toCoords P.base (x.raw.liftMap y)
          (axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ y v) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_sub,
        _root_.map_smul]
      rw [hη1, hcomm]; abel
    have e2 := congrArg (x.raw.fromCoords P.base (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) hto
    exact (inj _).symm.trans (e2.trans (inj _))
  choose Q hQ _ using FloerBridge.exists_patch x.raw
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have hae : AEEqOnPlane (η₁ + (-1 : ℝ) • (fun z => φ (z 1) • η₀ z))
      (axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ) := by
    have h2' : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region →
        η₁ z - φ (z 1) • η₀ z = axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ z :=
      (ae_ball_iff ht).2 fun y _ => key (Q y)
    filter_upwards [h2'] with z hz
    have hm : z ∈ ⋃ y ∈ t, (Q y).region := by rw [htu]; exact mem_iUnion.2 ⟨z, hQ z⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
    change η₁ z + (-1 : ℝ) • (φ (z 1) • η₀ z) =
      axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ z
    rw [neg_one_smul, ← sub_eq_add_neg]
    exact hz y hy hzy
  have hrel_lhs : mt.rel ((D_c.comp M_φW - M_φY.comp D_c) w)
      (η₁ + (-1 : ℝ) • (fun z => φ (z 1) • η₀ z)) := by
    have h1 := mt.isRealization.rel_add _ _ _ _ hη₁
      (mt.isRealization.rel_smul (-1) _ _ (hMY (D_c w) η₀ hη₀))
    simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
  have hrel_rhs : mt.rel (K w) (axialMulForm x (fun s => -(1 / 2 : ℝ) * deriv φ s) ξ) :=
    hK w ξ hξ
  exact mt.isRealization.unique _ _ _
    (mt.ae_rep _ _ _ hrel_lhs hae (mt.isRealization.rep_mem _ _ hrel_rhs)) hrel_rhs

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
