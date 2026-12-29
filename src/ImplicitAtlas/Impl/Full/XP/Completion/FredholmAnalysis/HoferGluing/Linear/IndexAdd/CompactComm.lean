import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.CommFormula
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Rellich
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.RotationSign
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
# Compactness of the `SO(2)` rotation commutator ([FH93, Prop. 9])
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
  (isCompactOperator_comp_clm_left isCompactOperator_comp_clm_right)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### 1. Local Sobolev weak-derivative and subadditivity helpers -/

private theorem word_unique_cc {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    FloerThickening.Bridge.weak_unique hU
      (FloerThickening.Bridge.weak_congr hU hd₁ (word_unique_cc hU w hm₁ hm₂) EventuallyEq.rfl) hd₂

private theorem word_congr_left_cc {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) {g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨m, hm, hd⟩ => ⟨m, word_congr_left_cc hf w hm, hd⟩

private theorem word_zero_cc (U : Set PlaneCoord) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w (0 : PlaneCoord → ℝ) 0
  | [] => EventuallyEq.rfl
  | _ :: w => ⟨0, word_zero_cc U w, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private theorem word_restrict_cc {V U : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | v :: w, _, g, ⟨m, hm, hd⟩ =>
    ⟨m, word_restrict_cc hV hU hVU w hm,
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

private theorem chartSobolevNorm_eq_jet_cc {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U m 2 f G) :
    chartSobolevNorm U m 2 f = (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal := by
  have hpow : chartSobolevNormPow U m 2 f = chartJetNormPow U m 2 G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun H hH => ?_)
    refine Finset.sum_le_sum fun ab hab => le_of_eq ?_
    refine lintegral_congr_ae ?_
    filter_upwards [word_unique_cc hU _ (hG ab hab).1 (hH ab hab).1] with y hy
    rw [hy]
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow]; norm_num

private theorem lintegral_sq_lt_top_of_memℒp {W : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (hg : Memℒp g 2 (volume.restrict W)) :
    (∫⁻ y in W, ‖g y‖ₑ ^ (2 : ℝ)) < ⊤ := by
  have hlt := hg.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlt
  simp only [ENNReal.toReal_ofNat] at hlt
  by_contra htop
  push_neg at htop
  rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
  exact lt_irrefl ⊤ hlt

private theorem lintegral_finset_biUnion_le_cc {α : Type} (s : Finset α)
    (V : α → Set PlaneCoord) (g : PlaneCoord → ℝ≥0∞) :
    (∫⁻ y in ⋃ a ∈ s, V a, g y) ≤ ∑ a ∈ s, ∫⁻ y in V a, g y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have hunion : (⋃ x ∈ Finset.cons a s' ha, V x) = V a ∪ ⋃ x ∈ s', V x := by
      ext y; simp
    rw [hunion, Finset.sum_cons]
    exact (lintegral_union_le g (V a) (⋃ x ∈ s', V x)).trans (add_le_add_left ih _)

private theorem ennreal_sum_rpow_half_le {α : Type} (s : Finset α) (g : α → ℝ≥0∞) :
    (∑ a ∈ s, g a) ^ (1 / (2 : ℝ)) ≤ ∑ a ∈ s, (g a) ^ (1 / (2 : ℝ)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hadd := ENNReal.rpow_add_le_add_rpow (g a) (∑ x ∈ s', g x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact hadd.trans (add_le_add_left ih _)

/-- Subadditivity of `chartSobolevNormVec` when an open set `U` is covered by finitely many open
sets `V a` (`a ∈ s`) together with an open set `W₀` on which `f` vanishes a.e. -/
private theorem chartSobolevNormVec_le_finset_sum {ι : Type} [Fintype ι] {α : Type}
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
      have h1' := word_restrict_cc hW₀ hU hW₀U _ (hG ab hab).1
      have hzi : (0 : PlaneCoord → ℝ) =ᵐ[volume.restrict W₀] fun y => f y i :=
        hzero.mono fun y hy => (congrFun hy i).symm
      have h2' : chartWeakDerivWord W₀ (chartDirectionWord ab) (fun y => f y i) 0 :=
        word_congr_left_cc hzi _ (word_zero_cc W₀ _)
      exact word_unique_cc hW₀ _ h1' h2'
    have hV_jet : ∀ a ∈ s, HasChartWeakJet (V a) m 2 (fun y => f y i) G := fun a ha ab hab =>
      ⟨word_restrict_cc (hV a ha) hU (hVU a ha) _ (hG ab hab).1,
       (hG ab hab).2.mono_measure (Measure.restrict_mono (hVU a ha) le_rfl)⟩
    have hU_eq : chartSobolevNorm U m 2 (fun y => f y i) =
        (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal :=
      chartSobolevNorm_eq_jet_cc hU hG
    have hV_eq : ∀ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) =
        (chartJetNormPow (V a) m 2 G ^ (1 / (2 : ℝ))).toReal := fun a ha =>
      chartSobolevNorm_eq_jet_cc (hV a ha) (hV_jet a ha)
    have hpow_le : chartJetNormPow U m 2 G ≤ ∑ a ∈ s, chartJetNormPow (V a) m 2 G := by
      unfold chartJetNormPow
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hW_int : ∫⁻ y in W₀, ‖G ab y‖ₑ ^ (2 : ℝ) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hW₀_zero ab hab] with y hy
        simp [hy]
      calc ∫⁻ y in U, ‖G ab y‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ y in (⋃ a ∈ s, V a) ∪ W₀, ‖G ab y‖ₑ ^ (2 : ℝ) := lintegral_mono_set hcov
        _ ≤ (∫⁻ y in ⋃ a ∈ s, V a, ‖G ab y‖ₑ ^ (2 : ℝ)) + ∫⁻ y in W₀, ‖G ab y‖ₑ ^ (2 : ℝ) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ y in ⋃ a ∈ s, V a, ‖G ab y‖ₑ ^ (2 : ℝ) := by rw [hW_int, add_zero]
        _ ≤ ∑ a ∈ s, ∫⁻ y in V a, ‖G ab y‖ₑ ^ (2 : ℝ) := lintegral_finset_biUnion_le_cc s V _
    have hfin : ∀ a ∈ s, chartJetNormPow (V a) m 2 G ≠ ⊤ := fun a ha =>
      (ENNReal.sum_lt_top.2 fun ab hab => lintegral_sq_lt_top_of_memℒp (hV_jet a ha ab hab).2).ne
    have hrpow : (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ)) ≤
        ∑ a ∈ s, (chartJetNormPow (V a) m 2 G) ^ (1 / (2 : ℝ)) :=
      (ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans
        (ennreal_sum_rpow_half_le s fun a => chartJetNormPow (V a) m 2 G)
    rw [hU_eq]
    have htoReal : ((∑ a ∈ s, (chartJetNormPow (V a) m 2 G) ^ (1 / (2 : ℝ)))).toReal =
        ∑ a ∈ s, ((chartJetNormPow (V a) m 2 G) ^ (1 / (2 : ℝ))).toReal :=
      ENNReal.toReal_sum fun a ha => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin a ha)
    calc (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ))).toReal
        ≤ (∑ a ∈ s, (chartJetNormPow (V a) m 2 G) ^ (1 / (2 : ℝ))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun a ha =>
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin a ha)).lt_top).ne hrpow
      _ = ∑ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) := by
          rw [htoReal]; exact Finset.sum_congr rfl fun a ha => (hV_eq a ha).symm
  calc chartSobolevNormVec U m 2 f
      = ∑ i : ι, chartSobolevNorm U m 2 (fun y => f y i) := rfl
    _ ≤ ∑ i : ι, ∑ a ∈ s, chartSobolevNorm (V a) m 2 (fun y => f y i) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ a ∈ s, ∑ i : ι, chartSobolevNorm (V a) m 2 (fun y => f y i) := Finset.sum_comm
    _ = ∑ a ∈ s, chartSobolevNormVec (V a) m 2 f := rfl

/-! ### 2. Smoothness of `Jq` in chart coordinates and single-ball multiplier bound -/

private theorem neckMul_J_chart_smooth
    (X : FloerCylinderInput)
    (q : FloerEnd X.target) (Jq : AlmostComplexStructure X.target.I X.target.M)
    (hJ_sm : letI := X.target.σ.manifold; ContMDiff (𝓘(ℝ, ℝ).prod X.target.I.tangent) X.target.I.tangent ∞
      (fun z : ℝ × TangentBundle X.target.I X.target.M =>
        (⟨z.2.1, Jq.endo z.2.1 z.2.2⟩ : TangentBundle X.target.I X.target.M)))
    (P : FloerPatch X) (O : Set PlaneCoord)
    (hO_src : ∀ y ∈ O, q.loop (y 0 : FloerTime) ∈ (extChartAt X.target.I P.base).source)
    (i j : Fin P.dim) :
    ContDiffOn ℝ ∞ (fun y : PlaneCoord =>
      P.frame (X.toCoords P.base (q.loop (y 0 : FloerTime))
        (Jq.endo (q.loop (y 0 : FloerTime))
          (X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime)))
            (P.frame.symm (Pi.single j (1 : ℝ)))))) i) O := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hq_sm : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ (fun y : PlaneCoord => q.loop (y 0 : FloerTime)) :=
    q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  set v₀ : X.target.E := P.frame.symm (Pi.single j (1 : ℝ))
  have hq_O : ContMDiffOn 𝓘(ℝ, PlaneCoord) X.target.I ∞ (fun y : PlaneCoord => q.loop (y 0 : FloerTime)) O :=
    hq_sm.contMDiffOn
  have hloc_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, X.target.E) ∞
      (fun y : PlaneCoord => extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) O :=
    contMDiffOn_extChartAt.comp hq_O fun y hy => by simpa [extChartAt_source] using hO_src y hy
  have hloc_cd : ContDiffOn ℝ ∞ (fun y : PlaneCoord => extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) O := by
    have h := (contMDiffOn_iff.1 hloc_sm).2 0 0
    simpa [extChartAt_model_space_eq_id] using h
  have hsec_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) X.target.I.tangent ∞
      (fun y : PlaneCoord =>
        (⟨q.loop (y 0 : FloerTime),
          X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) v₀⟩ :
          TangentBundle X.target.I X.target.M)) O := by
    intro y hy
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hq_O y hy, ?_⟩
    have htriv_eq : ∀ᶠ w in 𝓝[O] y,
        ((trivializationAt X.target.E (TangentSpace X.target.I) (q.loop (y 0 : FloerTime))
          ⟨q.loop (w 0 : FloerTime),
            X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) v₀⟩).2 : X.target.E) =
        fderiv ℝ (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm)
          (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) v₀ := by
      have hnbhd : {w : PlaneCoord | q.loop (w 0 : FloerTime) ∈ (extChartAt X.target.I (q.loop (y 0 : FloerTime))).source} ∈ 𝓝 y :=
        ((isOpen_extChartAt_source (I := X.target.I) (q.loop (y 0 : FloerTime))).preimage hq_sm.continuous).mem_nhds
          (mem_extChartAt_source (I := X.target.I) _)
      filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with w hw1 hwO
      have hw_src : q.loop (w 0 : FloerTime) ∈ (extChartAt X.target.I P.base).source := hO_src w hwO
      have hw_tgt : extChartAt X.target.I P.base (q.loop (w 0 : FloerTime)) ∈ (extChartAt X.target.I P.base).target :=
        (extChartAt X.target.I P.base).map_source hw_src
      rw [ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.triv_snd
        (I := X.target.I) (q.loop (y 0 : FloerTime)) hw1]
      have hcomp : mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I (q.loop (y 0 : FloerTime))) (q.loop (w 0 : FloerTime))
          (X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) v₀) =
          mfderiv 𝓘(ℝ, X.target.E) 𝓘(ℝ, X.target.E)
            (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm)
            (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) v₀ := by
        unfold FloerCylinderInput.fromCoords
        have hleft : (extChartAt X.target.I P.base).symm (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) =
            q.loop (w 0 : FloerTime) := (extChartAt X.target.I P.base).left_inv hw_src
        have hd1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I (q.loop (y 0 : FloerTime)))
            ((extChartAt X.target.I P.base).symm (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime)))) := by
          rw [hleft]
          exact mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hw1)
        have hd2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I P.base).symm
            (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) :=
          ((contMDiffOn_extChartAt_symm (I := X.target.I) (x := P.base)).mdifferentiableOn
            (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
            _ hw_tgt).mdifferentiableAt
            ((isOpen_extChartAt_target P.base).mem_nhds hw_tgt)
        have hch := mfderiv_comp (extChartAt X.target.I P.base (q.loop (w 0 : FloerTime))) hd1 hd2
        rw [hleft] at hch
        exact (congrArg (fun L => L v₀) hch).symm
      rw [hcomp, mfderiv_eq_fderiv]; rfl
    have hch_cd : ContDiffAt ℝ ∞
        (fun x : X.target.E => fderiv ℝ (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm) x v₀)
        (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) := by
      let U : Set X.target.E :=
        (extChartAt X.target.I P.base).symm ⁻¹' (extChartAt X.target.I (q.loop (y 0 : FloerTime))).source ∩
          (extChartAt X.target.I P.base).target
      have hopen : IsOpen U := by
        have h1 := (continuousOn_extChartAt_symm (I := X.target.I) P.base).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := X.target.I) P.base)
          (isOpen_extChartAt_source (I := X.target.I) (q.loop (y 0 : FloerTime)))
        rwa [inter_comm] at h1
      have hmem : extChartAt X.target.I P.base (q.loop (y 0 : FloerTime)) ∈ U := by
        refine ⟨?_, (extChartAt X.target.I P.base).map_source (hO_src y hy)⟩
        change (extChartAt X.target.I P.base).symm (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) ∈
          (extChartAt X.target.I (q.loop (y 0 : FloerTime))).source
        rw [(extChartAt X.target.I P.base).left_inv (hO_src y hy)]
        exact mem_extChartAt_source _
      have hmd : ContMDiffOn 𝓘(ℝ, X.target.E) 𝓘(ℝ, X.target.E) ∞
          (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm) U :=
        (contMDiffOn_extChartAt (I := X.target.I) (x := q.loop (y 0 : FloerTime))).comp
          ((contMDiffOn_extChartAt_symm (I := X.target.I) (x := P.base)).mono inter_subset_right)
          fun x hx => by simpa [extChartAt_source] using hx.1
      have hcd : ContDiffOn ℝ ∞
          (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm) U := by
        have h := (contMDiffOn_iff.1 hmd).2 0 0
        simpa [extChartAt_model_space_eq_id] using h
      exact ((hcd.contDiffAt (hopen.mem_nhds hmem)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h1_cd : ContDiffWithinAt ℝ ∞
        (fun x : X.target.E => fderiv ℝ (extChartAt X.target.I (q.loop (y 0 : FloerTime)) ∘ (extChartAt X.target.I P.base).symm) x v₀)
        univ (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) :=
      hch_cd.contDiffWithinAt
    have hcomp_cd := h1_cd.comp y (hloc_cd y hy) (mapsTo_univ _ _)
    exact hcomp_cd.contMDiffWithinAt.congr_of_eventuallyEq htriv_eq (htriv_eq.self_of_nhdsWithin hy)
  have hJsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) X.target.I.tangent ∞
      (fun y : PlaneCoord =>
        (⟨q.loop (y 0 : FloerTime),
          Jq.endo (q.loop (y 0 : FloerTime))
            (X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) v₀)⟩ :
          TangentBundle X.target.I X.target.M)) O :=
    hJ_sm.comp_contMDiffOn ((contMDiffOn_const (c := (0 : ℝ))).prod_mk hsec_sm)
  have hres_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, X.target.E) ∞
      (fun y : PlaneCoord =>
        X.toCoords P.base (q.loop (y 0 : FloerTime))
          (Jq.endo (q.loop (y 0 : FloerTime))
            (X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) v₀))) O := by
    have hopen_src : IsOpen (chartAt X.target.B P.base).source := (chartAt X.target.B P.base).open_source
    have htan := (contMDiffOn_extChartAt (I := X.target.I) (n := ∞) (x := P.base)).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) hopen_src.uniqueMDiffOn
    have hcomp := htan.comp hJsec fun y hy => by
      show q.loop (y 0 : FloerTime) ∈ (chartAt X.target.B P.base).source
      simpa [extChartAt_source] using hO_src y hy
    have hproj : ContMDiff 𝓘(ℝ, X.target.E).tangent 𝓘(ℝ, X.target.E) ∞
        (fun z : TangentBundle 𝓘(ℝ, X.target.E) X.target.E => (z.2 : X.target.E)) := by
      have hm : ContMDiff 𝓘(ℝ, X.target.E).tangent (𝓘(ℝ, X.target.E).prod 𝓘(ℝ, X.target.E)) ∞
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, X.target.E)) :=
        contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, X.target.E)) (n := (⊤ : ℕ∞))
      have hs : ContMDiff (𝓘(ℝ, X.target.E).prod 𝓘(ℝ, X.target.E)) 𝓘(ℝ, X.target.E) ∞
          (Prod.snd : X.target.E × X.target.E → X.target.E) := contMDiff_snd
      rw [chartedSpaceSelf_prod (H := X.target.E) (H' := X.target.E)] at hs
      exact hs.comp (M' := ModelProd X.target.E X.target.E) hm
    refine (hproj.comp_contMDiffOn hcomp).congr fun y hy => ?_
    change mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I P.base) (q.loop (y 0 : FloerTime)) _ =
      mfderivWithin X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I P.base)
        (chartAt X.target.B P.base).source (q.loop (y 0 : FloerTime)) _
    rw [mfderivWithin_eq_mfderiv (hopen_src.uniqueMDiffWithinAt
      (by simpa [extChartAt_source] using hO_src y hy))
      (mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hO_src y hy))]
  have hres_cd : ContDiffOn ℝ ∞
      (fun y : PlaneCoord =>
        X.toCoords P.base (q.loop (y 0 : FloerTime))
          (Jq.endo (q.loop (y 0 : FloerTime))
            (X.fromCoords P.base (extChartAt X.target.I P.base (q.loop (y 0 : FloerTime))) v₀))) O := by
    have h := (contMDiffOn_iff.1 hres_md).2 0 0
    simpa [extChartAt_model_space_eq_id] using h
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.dim => ℝ) i).comp
    P.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hres_cd

private theorem contDiff_deriv_rotTheta_axis :
    ContDiff ℝ ∞ (fun y : PlaneCoord => deriv rotTheta (y 1)) := by
  have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ rotTheta s 1) :=
    (contDiff_rotTheta.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have heq : (fun s : ℝ => deriv rotTheta s) = (fun s : ℝ => fderiv ℝ rotTheta s 1) := by
    funext s
    have h1 : HasDerivAt rotTheta (deriv rotTheta s) s :=
      (contDiff_rotTheta.differentiable (by simp) s).hasDerivAt
    have h2 := congrArg (fun L => L (1 : ℝ)) h1.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
    exact h2.symm
  rw [← heq] at hfd
  exact hfd.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private theorem neckMul_ball_bound
    {T : FloerTarget} {p_s q_s p_d q_d : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_s : FloerCylinderPath T p_s q_s} {hP_s : P_s.admissible k δ}
    {u_s : FloerCylinderMap T p_s q_s}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ}
    {u_d : FloerCylinderMap T p_d q_d}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (hJ_sm : letI := T.σ.manifold; ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
      (fun z : ℝ × TangentBundle T.I T.M => (⟨z.2.1, Jq.endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    (hs_neck : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_s.outward true y = q.loop (y 0 : FloerTime))
    (hd_neck : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_d.outward true y = q.loop (y 0 : FloerTime))
    (P : FloerPatch ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩)
    (z : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (hball : closedBall z (2 * r) ⊆ {y : PlaneCoord | |y 1| < 2} ∩
      (FloerCylinderInput.liftMap ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩ ⁻¹'
        (extChartAt T.I P.base).source))
    (c₀ : ℝ) (dir : Fin 2) :
    ∃ M_c : ℝ, 0 < M_c ∧
      ∀ (ξ : PlaneCoord → T.E) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (∀ᵐ y : PlaneCoord, η y = (c₀ * deriv rotTheta (y 1)) • projDs q Jq y (ξ y)) →
        IsChartSobolevVec (ball z r) (k - 1) 2
          (fun y => P.frame (FloerCylinderInput.toCoords ⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩
            P.base (u_s.outward true y) (ξ y))) →
        chartSobolevNormVec (ball z r ∩ P.region) (k - 1) 2
          (P.expr (fun y => η y (planeDir dir))) ≤
          M_c * chartSobolevNormVec (ball z r) (k - 1) 2
            (fun y => P.frame (FloerCylinderInput.toCoords ⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩
              P.base (u_s.outward true y) (ξ y))) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X_d : FloerCylinderInput := ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
  let X_s : FloerCylinderInput := ⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩
  let O := ball z (2 * r)
  let W := ball z r
  have hO : IsOpen O := isOpen_ball
  have hW : IsOpen W := isOpen_ball
  have hWO : IsChartRelCompact W O :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hO_src : ∀ y ∈ O, q.loop (y 0 : FloerTime) ∈ (extChartAt T.I P.base).source := by
    intro y hy
    have h1 := hball (ball_subset_closedBall hy)
    have hy2 := abs_lt.1 (show |y 1| < 2 from h1.1)
    rw [← hd_neck y (by linarith) (by linarith)]
    exact h1.2
  let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ := fun y =>
    (c₀ * deriv rotTheta (y 1) * (1 / 2 : ℝ)) •
      (if dir = 1 then (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)
       else -(Matrix.of fun i j =>
         P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime))
           (Jq.endo (q.loop (y 0 : FloerTime))
             (X_d.fromCoords P.base (extChartAt T.I P.base (q.loop (y 0 : FloerTime)))
               (P.frame.symm (Pi.single j (1 : ℝ)))))) i))
  have hM_sm : ∀ m : ℕ, ContDiffOn ℝ m (fun y i j => M y i j) O := fun m => by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    have hm_le : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hsc : ContDiffOn ℝ m (fun y : PlaneCoord => c₀ * deriv rotTheta (y 1) * (1 / 2 : ℝ)) O :=
      (((contDiff_const.mul contDiff_deriv_rotTheta_axis).mul contDiff_const).of_le hm_le).contDiffOn
    by_cases hd : dir = 1
    · simp only [M, hd, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      exact hsc.mul contDiffOn_const
    · simp only [M, hd, ↓reduceIte, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul]
      exact hsc.mul ((neckMul_J_chart_smooth X_d q Jq hJ_sm P O hO_src i j).of_le hm_le).neg
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin P.dim) O hO M hM_sm (k - 1) 2 hp W hW hWO
  refine ⟨C, hC0, fun ξ η hη hξ_sob => ?_⟩
  let f_s : PlaneCoord → Fin P.dim → ℝ := fun y => P.frame (X_s.toCoords P.base (u_s.outward true y) (ξ y))
  have hres := hmul f_s hξ_sob
  have hae_W : (fun y => (M y).mulVec (f_s y)) =ᵐ[volume.restrict W]
      P.expr (fun y => η y (planeDir dir)) := by
    filter_upwards [ae_restrict_of_ae hη, ae_restrict_mem hW.measurableSet] with y hy hyW
    have hyO : y ∈ O := ball_subset_ball (by linarith) hyW
    have h1 := hball (ball_subset_closedBall hyO)
    have hy2 := abs_lt.1 (show |y 1| < 2 from h1.1)
    have hu_s_eq : u_s.outward true y = q.loop (y 0 : FloerTime) := hs_neck y (by linarith) (by linarith)
    have hu_d_eq : X_d.liftMap y = q.loop (y 0 : FloerTime) := hd_neck y (by linarith) (by linarith)
    have hysrc : q.loop (y 0 : FloerTime) ∈ (extChartAt T.I P.base).source := hO_src y hyO
    have hkey : ∀ (m₁ m₂ : T.M) (hm : m₁ = m₂) (w : T.E),
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I P.base) m₁ w : T.E) =
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I P.base) m₂ w : T.E) := by rintro m _ rfl _; rfl
    have hexpr_eq : f_s y = P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime)) (ξ y)) := by
      simp only [f_s]; congr 1; exact hkey _ _ hu_s_eq _
    simp only [FloerPatch.expr, hexpr_eq, hy]
    funext i
    simp only [ContinuousLinearMap.smul_apply, projDs_apply,
      _root_.map_smul, map_sub, Pi.smul_apply, smul_eq_mul]
    rw [hkey _ _ hu_d_eq, hkey _ _ hu_d_eq]
    fin_cases dir
    · simp only [Fin.zero_eta, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, planeDir, EuclideanSpace.single_apply, one_smul, zero_smul, zero_sub,
        Pi.sub_apply, Pi.neg_apply, M, Matrix.smul_mulVec_assoc, Matrix.neg_mulVec,
        Pi.smul_apply, smul_eq_mul]
      have hlin : (Matrix.of fun a b =>
          P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime))
            (Jq.endo (q.loop (y 0 : FloerTime))
              (X_d.fromCoords P.base (extChartAt T.I P.base (q.loop (y 0 : FloerTime)))
                (P.frame.symm (Pi.single b (1 : ℝ)))))) a).mulVec
          (P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime)) (ξ y))) i =
          P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime))
            (Jq.endo (q.loop (y 0 : FloerTime)) (ξ y))) i := by
        have hlin_gen : ∀ (L : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) (u : Fin P.dim → ℝ),
            (Matrix.of fun a b => L (Pi.single b (1 : ℝ)) a).mulVec u i = L u i := by
          intro L u
          have hdecomp : u = ∑ b : Fin P.dim, u b • (Pi.single b (1 : ℝ) : Fin P.dim → ℝ) := by
            ext a; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hdecomp, map_sum, Finset.sum_apply]
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ContinuousLinearMap.map_smul,
            Pi.smul_apply, smul_eq_mul, mul_comm]
        let L : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
          P.frame.toContinuousLinearMap.comp
            ((X_d.toCoords P.base (q.loop (y 0 : FloerTime))).comp
              ((Jq.endo (q.loop (y 0 : FloerTime))).comp
                ((X_d.fromCoords P.base (extChartAt T.I P.base (q.loop (y 0 : FloerTime)))).comp
                  P.frame.symm.toContinuousLinearMap)))
        set u_vec := P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime)) (ξ y))
        have hfc : X_d.fromCoords P.base (extChartAt T.I P.base (q.loop (y 0 : FloerTime)))
            (P.frame.symm u_vec) = ξ y := by
          simp only [u_vec, ContinuousLinearEquiv.symm_apply_apply]
          exact FloerConnectionSection.Connection.fromCoords_toCoords X_d P.base hysrc.1 (ξ y)
        change (Matrix.of fun a b => L (Pi.single b (1 : ℝ)) a).mulVec u_vec i = _
        rw [hlin_gen L u_vec]
        change P.frame (X_d.toCoords P.base (q.loop (y 0 : FloerTime))
          (Jq.endo (q.loop (y 0 : FloerTime))
            (X_d.fromCoords P.base (extChartAt T.I P.base (q.loop (y 0 : FloerTime)))
              (P.frame.symm u_vec)))) i = _
        rw [hfc]
      rw [hlin]
      simp only [FloerCylinderInput.toCoords, FloerCylinderInput.localChart, Pi.zero_apply]
      dsimp only [X_d]; ring_nf; rfl
    · simp only [Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, planeDir,
        EuclideanSpace.single_apply, one_smul, zero_smul, sub_zero, Pi.sub_apply,
        M, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        FloerCylinderInput.toCoords, FloerCylinderInput.localChart, Pi.zero_apply]
      dsimp only [X_d]; ring_nf; rfl
  have hnorm_W : chartSobolevNormVec W (k - 1) 2 (P.expr (fun y => η y (planeDir dir))) =
      chartSobolevNormVec W (k - 1) 2 (fun y => (M y).mulVec (f_s y)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant W hW (k - 1) 2 hp _ _
      (hae_W.mono fun y hy => congrFun hy i) (hres.1 i)).2.2).symm
  have hsob_W : IsChartSobolevVec W (k - 1) 2 (P.expr (fun y => η y (planeDir dir))) := fun i =>
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant W hW (k - 1) 2 hp _ _
      (hae_W.mono fun y hy => congrFun hy i) (hres.1 i)).1
  calc chartSobolevNormVec (W ∩ P.region) (k - 1) 2 (P.expr (fun y => η y (planeDir dir)))
      ≤ chartSobolevNormVec W (k - 1) 2 (P.expr (fun y => η y (planeDir dir))) :=
        ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNormVec_restrict
          W (W ∩ P.region) (hW.inter P.isOpen_region) inter_subset_left (k - 1) 2 hsob_W
    _ = chartSobolevNormVec W (k - 1) 2 (fun y => (M y).mulVec (f_s y)) := hnorm_W
    _ ≤ C * chartSobolevNormVec W (k - 1) 2 f_s := hres.2

private theorem neckMul_tails_zero
    (X_d : FloerCylinderInput)
    (q : FloerEnd X_d.target) (Jq : AlmostComplexStructure X_d.target.I X_d.target.M)
    (ch : FloerNormChoice X_d) (hcut : 4 ≤ ch.cut)
    (c₀ : ℝ) (dir : Fin 2)
    (ξ : PlaneCoord → X_d.target.E) (η : PlaneCoord → (PlaneCoord →L[ℝ] X_d.target.E))
    (hη : ∀ᵐ y : PlaneCoord, η y = (c₀ * deriv rotTheta (y 1)) • projDs q Jq y (ξ y)) :
    ∑ b : Bool, floerTailNorm (X_d.k - 1) X_d.δ ch.cut
      (X_d.tubeExpr b (ch.tube b) (fun y => η y (planeDir dir))) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  have hae_zero : ∀ᵐ y ∂volume.restrict (endStrip ch.cut),
      X_d.tubeExpr b (ch.tube b) (fun y => η y (planeDir dir)) y = 0 := by
    have href_ae : ∀ᵐ y : PlaneCoord,
        η (reflectAt b y) =
          (c₀ * deriv rotTheta (reflectAt b y 1)) • projDs q Jq (reflectAt b y) (ξ (reflectAt b y)) := by
      cases b with
      | true => exact hη
      | false =>
        have href : ∀ y : PlaneCoord, reflectAt false y = FloerEndMap.Tube.refl1 y := by
          intro y; ext i; fin_cases i
          · simp [reflectAt, planeDir, FloerEndMap.Tube.refl1_zero]
          · simp [reflectAt, planeDir, FloerEndMap.Tube.refl1_one]; ring
        simpa only [href] using
          (FloerEndMap.Tube.refl1.measurePreserving.quasiMeasurePreserving.ae hη)
    filter_upwards [ae_restrict_of_ae href_ae,
      ae_restrict_mem (FloerEndMap.isOpen_endStrip ch.cut).measurableSet] with y hy hyS
    have habs : 1 ≤ |reflectAt b y 1| := by
      have hy1 : ch.cut < y 1 := hyS
      cases b with
      | true =>
        change 1 ≤ |y 1|
        rw [abs_of_pos (by linarith)]; linarith
      | false =>
        have hr1 : reflectAt false y 1 = -(y 1) := by
          simp [reflectAt, planeDir, EuclideanSpace.single_apply]; ring
        rw [hr1, abs_neg, abs_of_pos (by linarith)]; linarith
    have h0 : η (reflectAt b y) (planeDir dir) = 0 := by
      rw [hy, deriv_rotTheta_of_one_le_abs habs, mul_zero, zero_smul]; rfl
    simp only [FloerCylinderInput.tubeExpr, h0, map_zero]
  have hjet0 : FloerTailJet (X_d.k - 1) ch.cut
      (X_d.tubeExpr b (ch.tube b) (fun y => η y (planeDir dir)))
      (fun _ _ _ => 0) := fun i ab _ =>
    ⟨word_congr_left_cc (hae_zero.mono fun y hy => (congrFun hy i).symm) _ (word_zero_cc _ _),
     fun _ => rfl, aestronglyMeasurable_const⟩
  have hpow0 : floerTailJetPow (n := (ch.tube b).n) (X_d.k - 1) X_d.δ ch.cut (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp only [floerTailJetPow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]
  unfold floerTailNorm
  have hle0 : (⨅ (G : Fin (ch.tube b).n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet (X_d.k - 1) ch.cut _ G),
      floerTailJetPow (X_d.k - 1) X_d.δ ch.cut G) ≤ 0 :=
    (iInf₂_le (fun _ _ _ => (0 : ℝ)) hjet0).trans hpow0.le
  rw [le_zero_iff.1 hle0, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]

private theorem neckMul_patch_cover (X_d : FloerCylinderInput) (P : FloerPatch X_d) :
    ∃ (s : Finset PlaneCoord) (r : PlaneCoord → ℝ),
      (∀ z ∈ s, 0 < r z ∧
        closedBall z (2 * r z) ⊆ {y : PlaneCoord | |y 1| < 2} ∩
          (X_d.liftMap ⁻¹' (extChartAt X_d.target.I P.base).source)) ∧
      P.region ⊆
        (⋃ z ∈ s, ball z (r z) ∩ P.region) ∪
        (P.region ∩ {y : PlaneCoord | 1 < |y 1|}) := by
  classical
  letI := X_d.target.σ.manifold
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let K : Set PlaneCoord := closure P.region ∩ {y : PlaneCoord | |y 1| ≤ 3 / 2}
  have hKc : IsCompact K := P.isCompact_closure.inter_right (isClosed_le h1c.abs continuous_const)
  have hball_ex : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆
      {y : PlaneCoord | |y 1| < 2} ∩ (X_d.liftMap ⁻¹' (extChartAt X_d.target.I P.base).source) := by
    intro z hz
    have hO : IsOpen ({y : PlaneCoord | |y 1| < 2} ∩
        (X_d.liftMap ⁻¹' (extChartAt X_d.target.I P.base).source)) :=
      (isOpen_lt h1c.abs continuous_const).inter
        ((isOpen_extChartAt_source (I := X_d.target.I) P.base).preimage (Norm.continuous_liftMap X_d))
    have hzO : z ∈ {y : PlaneCoord | |y 1| < 2} ∩
        (X_d.liftMap ⁻¹' (extChartAt X_d.target.I P.base).source) :=
      ⟨show |z 1| < 2 by linarith [show |z 1| ≤ 3 / 2 from hz.2], P.inPatch hz.1⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO z hzO
    exact ⟨ρ / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r_fn hr_fn using fun z : K => hball_ex z.1 z.2
  let r : PlaneCoord → ℝ := fun z => if hz : z ∈ K then r_fn ⟨z, hz⟩ else 1
  obtain ⟨s, hsK, hcovK⟩ := hKc.elim_nhds_subcover (fun z => ball z (r z)) fun z hz => by
    have : 0 < r z := by simp only [r, dif_pos hz]; exact (hr_fn ⟨z, hz⟩).1
    exact Metric.ball_mem_nhds z this
  refine ⟨s, r, fun z hz => ?_, fun y hy => ?_⟩
  · have hzK : z ∈ K := hsK z hz
    simpa only [r, dif_pos hzK] using hr_fn ⟨z, hzK⟩
  · by_cases hy1 : 1 < |y 1|
    · exact Or.inr ⟨hy, hy1⟩
    · have hyK : y ∈ K := ⟨subset_closure hy, show |y 1| ≤ 3 / 2 by linarith [not_lt.1 hy1]⟩
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcovK hyK)
      exact Or.inl (mem_iUnion₂.2 ⟨z, hz, hyz, hy⟩)

private theorem exists_subseq_finset_tendsto {α : Type}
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
    · have hcomp : Tendsto (fun p : ℕ × ℕ => (ψ p.1, ψ p.2)) atTop atTop :=
        Filter.tendsto_atTop_atTop.2 fun ⟨m, n⟩ =>
          ⟨(m, n), fun ⟨i, j⟩ ⟨hi, hj⟩ => ⟨hi.trans (hψ.id_le i), hj.trans (hψ.id_le j)⟩⟩
      exact (hS' a' haS').comp hcomp

/-! ### 3. Compactness of a single off-diagonal neck multiplier and `conjComm` -/

/-- Compactness of a single off-diagonal neck multiplier operator `T_op : W_src →L[ℝ] Y_dst`
acting by `(c₀ * deriv rotTheta (y 1)) • projDs q Jq y (ξ y)`. -/
private theorem isCompactOperator_neckMul
    {T : FloerTarget} {p_s q_s p_d q_d : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P_s : FloerCylinderPath T p_s q_s} {hP_s : P_s.admissible k δ}
    {u_s : FloerCylinderMap T p_s q_s} {hu_s : u_s.weighted k δ}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ}
    {u_d : FloerCylinderMap T p_d q_d} {hu_d : u_d.weighted k δ}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (hJ_sm : letI := T.σ.manifold; ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
      (fun z : ℝ × TangentBundle T.I T.M => (⟨z.2.1, Jq.endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    (hs_neck : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_s.outward true y = q.loop (y 0 : FloerTime))
    (hd_neck : ∀ y : PlaneCoord, -2 ≤ y 1 → y 1 ≤ 2 → u_d.outward true y = q.loop (y 0 : FloerTime))
    {W_s Y_d : Type}
    [NormedAddCommGroup W_s] [NormedSpace ℝ W_s] [CompleteSpace W_s]
    [NormedAddCommGroup Y_d] [NormedSpace ℝ Y_d] [CompleteSpace Y_d]
    (ms_s : FloerSourceModel ⟨⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩, hu_s⟩ W_s)
    (mt_d : FloerTargetModel ⟨⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩, hu_d⟩ Y_d)
    (hcut : 4 ≤ mt_d.choice.cut)
    (c₀ : ℝ) (T_op : W_s →L[ℝ] Y_d)
    (hT_op : ∀ w ξ η, ms_s.rel w ξ → mt_d.rel (T_op w) η →
      ∀ᵐ y : PlaneCoord, η y = (c₀ * deriv rotTheta (y 1)) • projDs q Jq y (ξ y)) :
    IsCompactOperator T_op := by
  classical
  letI := T.σ.manifold
  letI := T.σ.finite
  let x_s : FloerOperatorDatum := ⟨⟨T, p_s, q_s, P_s, u_s, k, δ, hP_s⟩, hu_s⟩
  let x_d : FloerOperatorDatum := ⟨⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩, hu_d⟩
  have hk6 : 6 ≤ k := hP_s.1
  have hk1 : 1 ≤ k := by omega
  have h4k : 4 ≤ k := by omega
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  choose s_p r_p hs_p hcov_p using fun j : Fin mt_d.choice.m =>
    neckMul_patch_cover x_d.raw (mt_d.choice.patch j)
  let τ := Σ j : Fin mt_d.choice.m, {z : PlaneCoord // z ∈ s_p j}
  let idx : Finset τ := Finset.univ.sigma fun j => (s_p j).attach
  let P_src : τ → FloerPatch x_s.raw := fun t =>
    let P := mt_d.choice.patch t.1
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := ball t.2.1 (2 * r_p t.1 t.2.1)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
      inPatch := fun w hw => by
        have h1 := (hs_p t.1 t.2.1 t.2.2).2 (closure_ball_subset_closedBall hw)
        have hw2 : -2 ≤ w 1 ∧ w 1 ≤ 2 := by
          have := abs_lt.1 (show |w 1| < 2 from h1.1); exact ⟨by linarith, by linarith⟩
        change u_s.outward true w ∈ (extChartAt T.I P.base).source
        rw [hs_neck w hw2.1 hw2.2, ← hd_neck w hw2.1 hw2.2]
        exact h1.2 }
  have hpatch_bd : ∀ t : τ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ f ∈ ms_s.choice.sourceCarrier,
        chartSobolevNormVec (P_src t).region k 2 ((P_src t).expr f) ≤ C * ms_s.choice.sourceNorm f :=
    fun t => by
      obtain ⟨C, hC0, hC⟩ := Bound.patchBound x_s ms_s.choice k h4k le_rfl (P_src t)
      exact ⟨C, hC0, fun f hf => hC f hf.1 hf.2.1 hf.2.2⟩
  choose C_bd hC_bd0 hC_bd using hpatch_bd
  have hmul_bd : ∀ (t : τ) (dir : Fin 2), ∃ M_c : ℝ, 0 < M_c ∧
      ∀ (ξ : PlaneCoord → T.E) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (∀ᵐ y : PlaneCoord, η y = (c₀ * deriv rotTheta (y 1)) • projDs q Jq y (ξ y)) →
        IsChartSobolevVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2 ((P_src t).expr ξ) →
        chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1) ∩ (mt_d.choice.patch t.1).region) (k - 1) 2
          ((mt_d.choice.patch t.1).expr (fun y => η y (planeDir dir))) ≤
          M_c * chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2 ((P_src t).expr ξ) :=
    fun t dir =>
      neckMul_ball_bound q Jq hJ_sm hs_neck hd_neck (mt_d.choice.patch t.1)
        t.2.1 (r_p t.1 t.2.1) (hs_p t.1 t.2.1 t.2.2).1 (hs_p t.1 t.2.1 t.2.2).2 c₀ dir
  choose M_c hM_c0 hM_c using hmul_bd
  refine compact_of_seq T_op fun w hw => ?_
  choose ξ hξ using fun n => ms_s.isRealization.exists_rep (w n)
  choose η hη using fun n => mt_d.isRealization.exists_rep (T_op (w n))
  have hξ_mem : ∀ n, ξ n ∈ ms_s.choice.sourceCarrier := fun n => ms_s.isRealization.rep_mem _ _ (hξ n)
  have hξ_norm : ∀ n, ms_s.choice.sourceNorm (ξ n) ≤ 1 := fun n => by
    rw [← ms_s.isRealization.norm_rep _ _ (hξ n)]; exact hw n
  obtain ⟨φ, hφ, hφ_lim⟩ := exists_subseq_finset_tendsto
    (fun (t : τ) (n m : ℕ) =>
      chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2
        ((P_src t).expr (ξ n) - (P_src t).expr (ξ m)))
    (fun t φ₁ _ => by
      have hrel := region_rellich (τ := Unit) (ι := Fin (P_src t).dim) hk1
        (fun _ => ball t.2.1 (r_p t.1 t.2.1)) (fun _ => (P_src t).region)
        (fun _ => isOpen_ball)
        (fun _ => (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
        (fun _ => isOpen_ball)
        (fun _ => closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [(hs_p t.1 t.2.1 t.2.2).1])))
        (fun _ n => (P_src t).expr (ξ (φ₁ n))) (C_bd t)
        (fun _ n => (hξ_mem (φ₁ n)).2.1 (P_src t))
        (fun _ n => (hC_bd t _ (hξ_mem (φ₁ n))).trans (by nlinarith [hC_bd0 t, hξ_norm (φ₁ n)]))
      obtain ⟨ψ, hψ, ht_lim⟩ := hrel
      exact ⟨ψ, hψ, ht_lim ()⟩)
    idx
  refine ⟨φ, hφ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  have hnorm_le : ∀ n m : ℕ, ‖T_op (w (φ n)) - T_op (w (φ m))‖ ≤
      ∑ dir : Fin 2, ∑ t ∈ idx,
        M_c t dir *
          chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2
            ((P_src t).expr (ξ (φ n)) - (P_src t).expr (ξ (φ m))) := by
    intro n m
    have hrel_sub : mt_d.rel (T_op (w (φ n)) - T_op (w (φ m))) (η (φ n) - η (φ m)) := by
      have hneg := mt_d.isRealization.rel_smul (-1 : ℝ) _ _ (hη (φ m))
      have hadd := mt_d.isRealization.rel_add _ _ _ _ (hη (φ n)) hneg
      simpa only [neg_one_smul, ← sub_eq_add_neg] using hadd
    have hrel_src_sub : ms_s.rel (w (φ n) - w (φ m)) (ξ (φ n) - ξ (φ m)) := by
      have hneg := ms_s.isRealization.rel_smul (-1 : ℝ) _ _ (hξ (φ m))
      have hadd := ms_s.isRealization.rel_add _ _ _ _ (hξ (φ n)) hneg
      simpa only [neg_one_smul, ← sub_eq_add_neg] using hadd
    have hη_sub_eq : ∀ᵐ y : PlaneCoord,
        (η (φ n) - η (φ m)) y = (c₀ * deriv rotTheta (y 1)) • projDs q Jq y ((ξ (φ n) - ξ (φ m)) y) := by
      have h1 := hT_op (w (φ n)) (ξ (φ n)) (η (φ n)) (hξ (φ n)) (hη (φ n))
      have h2 := hT_op (w (φ m)) (ξ (φ m)) (η (φ m)) (hξ (φ m)) (hη (φ m))
      filter_upwards [h1, h2] with y e1 e2
      ext v
      simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply, e1, e2, ContinuousLinearMap.smul_apply,
        projDs_apply, map_sub, smul_sub]
      module
    rw [mt_d.isRealization.norm_rep _ _ hrel_sub]
    unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
    refine Finset.sum_le_sum fun dir _ => ?_
    rw [neckMul_tails_zero x_d.raw q Jq mt_d.choice hcut c₀ dir _ _ hη_sub_eq, add_zero]
    rw [show ∑ t ∈ idx, M_c t dir * chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2
          ((P_src t).expr (ξ (φ n)) - (P_src t).expr (ξ (φ m))) =
        ∑ j : Fin mt_d.choice.m, ∑ z ∈ (s_p j).attach,
          M_c ⟨j, z⟩ dir * chartSobolevNormVec (ball z.1 (r_p j z.1)) (k - 1) 2
            ((P_src ⟨j, z⟩).expr (ξ (φ n)) - (P_src ⟨j, z⟩).expr (ξ (φ m))) from
      Finset.sum_sigma _ _ _]
    refine Finset.sum_le_sum fun j _ => ?_
    let P := mt_d.choice.patch j
    let W₀ := P.region ∩ {y : PlaneCoord | 1 < |y 1|}
    have hW₀ : IsOpen W₀ := P.isOpen_region.inter (isOpen_lt continuous_const h1c.abs)
    have hzero_W₀ : P.expr (fun y => (η (φ n) - η (φ m)) y (planeDir dir)) =ᵐ[volume.restrict W₀] 0 := by
      filter_upwards [ae_restrict_of_ae hη_sub_eq, ae_restrict_mem hW₀.measurableSet] with y hy hyW
      have habs : 1 ≤ |y 1| := le_of_lt hyW.2
      have h0 : (η (φ n) - η (φ m)) y (planeDir dir) = 0 := by
        rw [hy, deriv_rotTheta_of_one_le_abs habs, mul_zero, zero_smul]; rfl
      simp only [FloerPatch.expr, h0, map_zero, Pi.zero_apply]
    have hsob_P : IsChartSobolevVec P.region (k - 1) 2
        (P.expr (fun y => (η (φ n) - η (φ m)) y (planeDir dir))) :=
      ((mt_d.isRealization.rep_mem _ _ hrel_sub).2.2 dir).1 P
    have hsub := chartSobolevNormVec_le_finset_sum (s_p j).attach P.region W₀ P.isOpen_region hW₀
      inter_subset_left (fun z => ball z.1 (r_p j z.1) ∩ P.region)
      (fun z _ => isOpen_ball.inter P.isOpen_region) (fun _ _ => inter_subset_right)
      (by
        intro y hy
        rcases hcov_p j hy with h1 | h2
        · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h1
          exact Or.inl (mem_iUnion₂.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hyz⟩)
        · exact Or.inr h2)
      hsob_P hzero_W₀
    refine hsub.trans (Finset.sum_le_sum fun z _ => ?_)
    have hsob_z : IsChartSobolevVec (ball z.1 (r_p j z.1)) (k - 1) 2
        ((P_src ⟨j, z⟩).expr (ξ (φ n) - ξ (φ m))) := by
      have hk_sob : IsChartSobolevVec (P_src ⟨j, z⟩).region k 2
          ((P_src ⟨j, z⟩).expr (ξ (φ n) - ξ (φ m))) :=
        (ms_s.isRealization.rep_mem _ _ hrel_src_sub).2.1 (P_src ⟨j, z⟩)
      intro i
      obtain ⟨G, hG⟩ := hk_sob i
      have hsub_ball : ball z.1 (r_p j z.1) ⊆ (P_src ⟨j, z⟩).region :=
        ball_subset_ball (by linarith [(hs_p j z.1 z.2).1])
      refine ⟨G, fun ab hab => ?_⟩
      have hab_k : ab ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega
      exact ⟨word_restrict_cc isOpen_ball isOpen_ball hsub_ball _ (hG ab hab_k).1,
        (hG ab hab_k).2.mono_measure (Measure.restrict_mono hsub_ball le_rfl)⟩
    have hbd_z := hM_c ⟨j, z⟩ dir (ξ (φ n) - ξ (φ m)) (η (φ n) - η (φ m)) hη_sub_eq hsob_z
    have hexpr_sub : (P_src ⟨j, z⟩).expr (ξ (φ n) - ξ (φ m)) =
        (P_src ⟨j, z⟩).expr (ξ (φ n)) - (P_src ⟨j, z⟩).expr (ξ (φ m)) := by
      funext y; simp [FloerPatch.expr, map_sub]
    rwa [hexpr_sub] at hbd_z
  have hsum_tendsto : Tendsto (fun p : ℕ × ℕ =>
      ∑ dir : Fin 2, ∑ t ∈ idx,
        M_c t dir *
          chartSobolevNormVec (ball t.2.1 (r_p t.1 t.2.1)) (k - 1) 2
            ((P_src t).expr (ξ (φ p.1)) - (P_src t).expr (ξ (φ p.2)))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _dir : Fin 2, ∑ _t ∈ idx, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum _ fun dir _ => tendsto_finset_sum _ fun t ht => ?_
    simpa only [mul_zero] using (hφ_lim t ht).const_mul (M_c t dir)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsum_tendsto) ε hε
  refine ⟨max N.1 N.2, fun n hn m hm => ?_⟩
  have hpair : N ≤ (n, m) := ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
  have hdist := hN (n, m) hpair
  rw [Real.dist_eq, sub_zero] at hdist
  rw [dist_eq_norm]
  exact (hnorm_le n m).trans_lt (lt_of_le_of_lt (le_abs_self _) hdist)

/-- The conjugated commutator `Ψ⁻¹ ∘ (D₃ × Dq) ∘ Φ - (D₁ × D₂)` is a compact operator. -/
theorem isCompactOperator_conjComm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {nd : NeckGluingData T p q r k δ} (rs : RotationSystem nd) :
    IsCompactOperator (conjComm rs) := by
  have hJ_sm : letI := T.σ.manifold; ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
      (fun z : ℝ × TangentBundle T.I T.M => (⟨z.2.1, nd.Jq.endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)) := by
    have h := nd.sq.path.smoothJ
    simpa only [nd.sq_J] using h
  have hcut₁ : 4 ≤ rs.mt₁.choice.cut := by rw [rs.tcut₁]; exact_mod_cast nd.hR
  have hcut₂ : 4 ≤ rs.mt₂.choice.cut := by rw [rs.tcut₂]; exact_mod_cast nd.hR
  let T₁₂ : rs.W₂ →L[ℝ] rs.Y₁ :=
    (ContinuousLinearMap.fst ℝ rs.Y₁ rs.Y₂).comp
      ((conjComm rs).comp (ContinuousLinearMap.inr ℝ rs.W₁ rs.W₂))
  let T₂₁ : rs.W₁ →L[ℝ] rs.Y₂ :=
    (ContinuousLinearMap.snd ℝ rs.Y₁ rs.Y₂).comp
      ((conjComm rs).comp (ContinuousLinearMap.inl ℝ rs.W₁ rs.W₂))
  have hdiag₁ : ∀ w₁ : rs.W₁, (conjComm rs (w₁, 0)).1 = 0 := by
    intro w₁
    obtain ⟨ξ₁, hξ₁⟩ := rs.ms₁.isRealization.exists_rep w₁
    have h0_src : rs.ms₂.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.ms₂.isRealization.exists_rep 0
      simpa using rs.ms₂.isRealization.rel_smul 0 0 ζ hζ
    obtain ⟨η₁', hη₁'⟩ := rs.mt₁.isRealization.exists_rep (conjComm rs (w₁, 0)).1
    obtain ⟨η₂', hη₂'⟩ := rs.mt₂.isRealization.exists_rep (conjComm rs (w₁, 0)).2
    have hrep := (conjComm_rep rs w₁ 0 ξ₁ 0 hξ₁ h0_src η₁' η₂' hη₁' hη₂').1
    have h0_tgt : rs.mt₁.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.mt₁.isRealization.exists_rep 0
      simpa using rs.mt₁.isRealization.rel_smul 0 0 ζ hζ
    have hae0 : AEEqOnPlane η₁' 0 := by
      filter_upwards [hrep] with y hy
      rw [hy]
      change deriv rotTheta (y 1) • projDs q nd.Jq y 0 = 0
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
        projDs_apply, map_zero, smul_zero, sub_self]
    exact rs.mt₁.isRealization.unique _ _ _
      (rs.mt₁.ae_rep _ _ _ hη₁' hae0 (rs.mt₁.isRealization.rep_mem _ _ h0_tgt)) h0_tgt
  have hdiag₂ : ∀ w₂ : rs.W₂, (conjComm rs (0, w₂)).2 = 0 := by
    intro w₂
    obtain ⟨ξ₂, hξ₂⟩ := rs.ms₂.isRealization.exists_rep w₂
    have h0_src : rs.ms₁.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.ms₁.isRealization.exists_rep 0
      simpa using rs.ms₁.isRealization.rel_smul 0 0 ζ hζ
    obtain ⟨η₁', hη₁'⟩ := rs.mt₁.isRealization.exists_rep (conjComm rs (0, w₂)).1
    obtain ⟨η₂', hη₂'⟩ := rs.mt₂.isRealization.exists_rep (conjComm rs (0, w₂)).2
    have hrep := (conjComm_rep rs 0 w₂ 0 ξ₂ h0_src hξ₂ η₁' η₂' hη₁' hη₂').2
    have h0_tgt : rs.mt₂.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.mt₂.isRealization.exists_rep 0
      simpa using rs.mt₂.isRealization.rel_smul 0 0 ζ hζ
    have hae0 : AEEqOnPlane η₂' 0 := by
      filter_upwards [hrep] with y hy
      rw [hy]
      change -deriv rotTheta (y 1) • projDs q nd.Jq y 0 = 0
      ext v
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply, projDs_apply, map_zero, smul_zero, sub_self, neg_zero]
    exact rs.mt₂.isRealization.unique _ _ _
      (rs.mt₂.ae_rep _ _ _ hη₂' hae0 (rs.mt₂.isRealization.rep_mem _ _ h0_tgt)) h0_tgt
  have hT₁₂_comp : IsCompactOperator T₁₂ := by
    refine isCompactOperator_neckMul q nd.Jq hJ_sm
      (fun y h1 _ => nd.s₂_neck_map y h1) (fun y _ h2 => nd.s₁_neck_map y h2)
      rs.ms₂ rs.mt₁ hcut₁ 1 T₁₂ fun w₂ ξ₂ η₁' hξ₂ hη₁' => ?_
    have h0_src : rs.ms₁.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.ms₁.isRealization.exists_rep 0
      simpa using rs.ms₁.isRealization.rel_smul 0 0 ζ hζ
    obtain ⟨η₂', hη₂'⟩ := rs.mt₂.isRealization.exists_rep (conjComm rs (0, w₂)).2
    have hrep := (conjComm_rep rs 0 w₂ 0 ξ₂ h0_src hξ₂ η₁' η₂' hη₁' hη₂').1
    filter_upwards [hrep] with y hy
    simpa only [one_mul] using hy
  have hT₂₁_comp : IsCompactOperator T₂₁ := by
    refine isCompactOperator_neckMul q nd.Jq hJ_sm
      (fun y _ h2 => nd.s₁_neck_map y h2) (fun y h1 _ => nd.s₂_neck_map y h1)
      rs.ms₁ rs.mt₂ hcut₂ (-1) T₂₁ fun w₁ ξ₁ η₂' hξ₁ hη₂' => ?_
    have h0_src : rs.ms₂.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := rs.ms₂.isRealization.exists_rep 0
      simpa using rs.ms₂.isRealization.rel_smul 0 0 ζ hζ
    obtain ⟨η₁', hη₁'⟩ := rs.mt₁.isRealization.exists_rep (conjComm rs (w₁, 0)).1
    have hrep := (conjComm_rep rs w₁ 0 ξ₁ 0 hξ₁ h0_src η₁' η₂' hη₁' hη₂').2
    filter_upwards [hrep] with y hy
    simpa only [neg_one_mul] using hy
  have hdecomp : conjComm rs =
      (ContinuousLinearMap.inl ℝ rs.Y₁ rs.Y₂).comp (T₁₂.comp (ContinuousLinearMap.snd ℝ rs.W₁ rs.W₂)) +
      (ContinuousLinearMap.inr ℝ rs.Y₁ rs.Y₂).comp (T₂₁.comp (ContinuousLinearMap.fst ℝ rs.W₁ rs.W₂)) := by
    refine ContinuousLinearMap.ext fun ⟨w₁, w₂⟩ => Prod.ext ?_ ?_
    · have hpair : (w₁, w₂) = (w₁, 0) + (0, w₂) := by ext <;> simp
      have h1 : (conjComm rs (w₁, w₂)).1 = (conjComm rs (w₁, 0)).1 + (conjComm rs (0, w₂)).1 := by
        conv_lhs => rw [hpair, map_add]
        rfl
      rw [h1, hdiag₁ w₁, zero_add]
      simp only [T₁₂, T₂₁, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.fst_add, add_zero]
    · have hpair : (w₁, w₂) = (w₁, 0) + (0, w₂) := by ext <;> simp
      have h2 : (conjComm rs (w₁, w₂)).2 = (conjComm rs (w₁, 0)).2 + (conjComm rs (0, w₂)).2 := by
        conv_lhs => rw [hpair, map_add]
        rfl
      rw [h2, hdiag₂ w₂, add_zero]
      simp only [T₁₂, T₂₁, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.snd_add, zero_add]
  rw [hdecomp]
  exact (isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hT₁₂_comp _) _).add
    (isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hT₂₁_comp _) _)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
