import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.RangePartition

/-!
# Vanishing of the global pairing on `range D`

Proves `pairing_vanishes_on_range`: for every `g : DualSpace d` and `w : W`,
`pairing hHol C RY g (D w) = 0`.
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section PairingRange

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- The global pairing `pairing hHol C RY g` vanishes identically on `range D`. -/
theorem pairing_vanishes_on_range (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (C : SplitBallCover B d τ)
    {k : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    {D : W →L[ℝ] Y} (hD : ActsAsOperator B k RW RY D)
    (g : DualSpace d) (w : W) :
    pairing hHol C RY g (D w) = 0 := by
  have hcore_fin : ∀ b : A, volume (B.S.core b) < ⊤ := fun b =>
    lt_of_le_of_lt (measure_mono subset_closure) (B.S.relCompact_core b).1.measure_lt_top
  let K : C.t → Set PlaneCoord := fun j => closedBall (C.c j) (2 * C.r j)
  have hK_sub_P : ∀ j : C.t, K j ⊆ (C.P j).coordOpen := fun j =>
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans (C.hsub j)
  have hK_sub_core : ∀ j : C.t, K j ⊆ B.S.core (C.a j) := fun j =>
    (closedBall_subset_closedBall (by linarith [C.hr j])).trans (C.hsubCore j)
  let G : C.t → C.t → PlaneCoord → ℝ := fun m j x =>
    if x ∈ (C.P m).coordOpen then
      C.χ_ext m x * ∑ a : ι, RW.sec w (C.a m) x a *
        dualFrame ((C.P m).coordFrame x)
          (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x * localDensity (C.P m) g x l) a
    else 0
  have hG_int : ∀ (m j : C.t), IntegrableOn (G m j) (K m) volume := by
    intro m j
    have hopen_m := (C.P m).isOpen_coordOpen hHol
    have hopen_c := B.S.isOpen_core (C.a m)
    have hdbar_c : ContinuousOn (dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ))) (B.S.core (C.a m)) :=
      continuous_dbarScalar_of_contDiffOn hopen_c
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (C.χ_in_chart_contDiffOn j (C.a m) 2))
    have hloc_c : ContinuousOn (localDensity (C.P m) g) (C.P m).coordOpen :=
      (localDensity_contDiffOn hHol (C.P m) g).continuousOn
    have hw_cont : ∀ a : ι, ContinuousOn (fun x => C.χ_ext m x *
        dualFrame ((C.P m).coordFrame x)
          (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x * localDensity (C.P m) g x l) a)
        (K m) := fun a => by
      refine (C.χ_ext_contDiff m).continuous.continuousOn.mul ?_
      refine Complex.reCLM.continuous.comp_continuousOn ?_
      refine continuousOn_finset_sum _ fun l _ => ?_
      have hsym : ContinuousOn (fun x => ((C.P m).coordFrame x).symm (Pi.single a 1) l) (C.P m).coordOpen :=
        (contDiffOn_pi.1 (frame_symm_contDiffOn hopen_m (C.P m).coordFrame
          ((C.P m).coordFrame_contDiffOn hHol) (Pi.single a 1)) l).continuousOn
      exact (hsym.mono (hK_sub_P m)).mul
        ((hdbar_c.mono (hK_sub_core m)).mul ((continuousOn_pi.1 hloc_c l).mono (hK_sub_P m)))
    have hsum_int : IntegrableOn (fun x => ∑ a : ι, RW.sec w (C.a m) x a * (C.χ_ext m x *
        dualFrame ((C.P m).coordFrame x)
          (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x * localDensity (C.P m) g x l) a))
        (K m) volume := by
      refine integrable_finset_sum _ fun a _ => ?_
      obtain ⟨M, hM⟩ := (isCompact_closedBall (C.c m) (2 * C.r m)).exists_bound_of_continuousOn
        (hw_cont a).norm
      haveI : IsFiniteMeasure (volume.restrict (B.S.core (C.a m))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hcore_fin (C.a m)⟩
      have hf1 : Integrable (fun x => RW.sec w (C.a m) x a) (volume.restrict (K m)) :=
        IntegrableOn.mono_set ((memℒp_of_isChartSobolev ((RW.mem w).2 (C.a m) a)).integrable one_le_two)
          (hK_sub_core m)
      have hmeas : AEStronglyMeasurable (fun x => C.χ_ext m x *
          dualFrame ((C.P m).coordFrame x)
            (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x * localDensity (C.P m) g x l) a)
          (volume.restrict (K m)) := (hw_cont a).aestronglyMeasurable isClosed_ball.measurableSet
      refine (hf1.bdd_mul' hmeas (c := max M 0) ?_).congr (Eventually.of_forall fun x => mul_comm _ _)
      filter_upwards [ae_restrict_mem isClosed_ball.measurableSet] with x hx
      have h1 := hM x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    refine hsum_int.congr_fun (fun x hx => ?_) isClosed_ball.measurableSet
    simp only [G, if_pos (hK_sub_P m hx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hchange : ∀ (m j : C.t),
      ∫ y in K j, C.χ_in_chart m (C.a j) y * (∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a) =
        ∫ x in K m, G m j x := by
    intro m j
    let am := C.a m
    let aj := C.a j
    let ch := B.S.change am aj
    let U : Set PlaneCoord :=
      {x ∈ (C.P m).coordOpen ∩ B.S.core am |
        x ∈ B.S.overlap am aj ∧ ch x ∈ (C.P j).coordOpen ∩ B.S.core aj}
    have hU_open : IsOpen U := by
      have hch_c : ContinuousOn ch (B.S.overlap am aj) := (B.smoothAtlas 0 am aj).continuousOn
      have h2 := hch_c.isOpen_inter_preimage (B.hasOpenOverlaps am aj)
        (((C.P j).isOpen_coordOpen hHol).inter (B.S.isOpen_core aj))
      have heq : U = ((C.P m).coordOpen ∩ B.S.core am) ∩
          (B.S.overlap am aj ∩ ch ⁻¹' ((C.P j).coordOpen ∩ B.S.core aj)) := by
        ext x; simp only [U, mem_setOf_eq, mem_inter_iff, mem_preimage]
      rw [heq]
      exact (((C.P m).isOpen_coordOpen hHol).inter (B.S.isOpen_core am)).inter h2
    have hch_inj : InjOn ch U := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (extChange_back B am aj hx₁.2.1).1
      have h2 := (extChange_back B am aj hx₂.2.1).1
      change B.S.change am aj x₁ = B.S.change am aj x₂ at heq
      rw [← h1, ← h2, heq]
    have hch_fd : ∀ x ∈ U, HasFDerivWithinAt ch (fderiv ℝ ch x) U x := fun x hx =>
      (((B.smoothAtlas 1 am aj).contDiffAt
        ((B.hasOpenOverlaps am aj).mem_nhds hx.2.1)).differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    let F : PlaneCoord → ℝ := fun y =>
      C.χ_in_chart m aj y * ∑ a : ι, RW.sec w aj y a * rangePsi C g j y a
    have hF_zero_off_img : ∀ y ∈ K j \ ch '' U, F y = 0 := by
      rintro y ⟨hyK, hnot⟩
      have hχ0 : C.χ_in_chart m aj y = 0 := by
        rw [← C.χ_ext_transport m aj (hK_sub_core j hyK)]
        by_cases ho : y ∈ B.S.overlap aj am
        · rw [if_pos ho]
          by_contra hne
          apply hnot
          have hxK : B.S.change aj am y ∈ K m := by
            by_contra hnk; exact hne (C.χ_ext_supp m hnk)
          obtain ⟨hback, hch_ov, _⟩ := extChange_back B aj am ho
          refine ⟨B.S.change aj am y, ⟨⟨hK_sub_P m hxK, hK_sub_core m hxK⟩, hch_ov, ?_⟩, hback⟩
          dsimp only [ch]; rw [hback]; exact ⟨hK_sub_P j hyK, hK_sub_core j hyK⟩
        · rw [if_neg ho]
      simp [F, hχ0]
    have hF_zero_off_K : ∀ y ∈ ch '' U \ K j, F y = 0 := by
      rintro y ⟨_, hnot⟩
      simp [F, rangePsi_supp hHol hKill C g j hnot]
    have himg_meas : MeasurableSet (ch '' U) := by
      have hback_c : ContinuousOn (B.S.change aj am) (B.S.overlap aj am) :=
        (B.smoothAtlas 0 aj am).continuousOn
      have hopen_img : IsOpen (ch '' U) := by
        have heq : ch '' U = B.S.overlap aj am ∩ (B.S.change aj am) ⁻¹' U := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨hback, hch_ov, _⟩ := extChange_back B am aj hx.2.1
            refine ⟨hch_ov, ?_⟩
            show B.S.change aj am (B.S.change am aj x) ∈ U
            rwa [hback]
          · rintro ⟨ho, hxU⟩
            obtain ⟨hback, _, _⟩ := extChange_back B aj am ho
            exact ⟨B.S.change aj am y, hxU, hback⟩
        rw [heq]
        exact hback_c.isOpen_inter_preimage (B.hasOpenOverlaps aj am) hU_open
      exact hopen_img.measurableSet
    have hLHS : ∫ y in K j, F y = ∫ y in ch '' U, F y := by
      calc ∫ y in K j, F y
          = ∫ y in K j ∩ ch '' U, F y :=
              setIntegral_eq_of_subset_of_ae_diff_eq_zero isClosed_ball.nullMeasurableSet
                inter_subset_left (Eventually.of_forall fun y hy => hF_zero_off_img y ⟨hy.1, fun h => hy.2 ⟨hy.1, h⟩⟩)
        _ = ∫ y in ch '' U, F y := by
              symm
              exact setIntegral_eq_of_subset_of_ae_diff_eq_zero himg_meas.nullMeasurableSet
                inter_subset_right (Eventually.of_forall fun y hy => hF_zero_off_K y ⟨hy.1, fun h => hy.2 ⟨h, hy.1⟩⟩)
    rw [hLHS, integral_image_eq_integral_abs_det_fderiv_smul volume hU_open.measurableSet hch_fd hch_inj]
    have hae_compat : ∀ᵐ x ∂volume.restrict U,
        RW.sec w aj (ch x) = B.T.trans am aj ((B.S.chart am).symm x) *ᵥ RW.sec w am x := by
      have hcomp := (RW.mem w).1 am aj
      have hU_sub : U ⊆ B.S.overlap am aj := fun _ hx => hx.2.1
      exact ae_restrict_of_ae_restrict_of_subset hU_sub hcomp
    have hU_eq : ∫ x in U, |(fderiv ℝ ch x).det| • F (ch x) = ∫ x in U, G m j x := by
      refine setIntegral_congr_ae hU_open.measurableSet ?_
      filter_upwards [(ae_restrict_iff' hU_open.measurableSet).1 hae_compat] with x hcompat hx
      specialize hcompat hx
      simp only [smul_eq_mul, F, rangePsi, if_pos hx.2.2.1, G, if_pos hx.1.1]
      have hχm : C.χ_in_chart m aj (ch x) = C.χ_ext m x := by
        rw [← C.χ_ext_transport m aj hx.2.2.2]
        obtain ⟨hback, hch_ov, _⟩ := extChange_back B am aj hx.2.1
        rw [if_pos hch_ov, hback]
      rw [hχm, hcompat]
      have hring : |(fderiv ℝ ch x).det| * (C.χ_ext m x *
            ∑ a : ι, (B.T.trans am aj ((B.S.chart am).symm x) *ᵥ RW.sec w am x) a *
              dualFrame ((C.P j).coordFrame (ch x))
                (fun l => dbarScalar (fun z => (C.χ_ext j z : ℂ)) (ch x) *
                  localDensity (C.P j) g (ch x) l) a) =
          C.χ_ext m x * (|(fderiv ℝ ch x).det| *
            ∑ a : ι, (B.T.trans am aj ((B.S.chart am).symm x) *ᵥ RW.sec w am x) a *
              dualFrame ((C.P j).coordFrame (ch x))
                (fun l => dbarScalar (fun z => (C.χ_ext j z : ℂ)) (ch x) *
                  localDensity (C.P j) g (ch x) l) a) := by ring
      rw [hring]
      have hov := dualFrame_pairing_overlap_T_smul hHol (C.P m) (C.P j) g hx.1.1 hx.2.1 hx.2.2.1
        (RW.sec w am x) (dbarScalar (fun z => (C.χ_ext j z : ℂ)) (ch x))
      dsimp only [ch, am, aj, SplitBallCover.a] at hov ⊢
      rw [hov]
      have hχj_diff : DifferentiableAt ℝ (fun z => (C.χ_ext j z : ℂ)) (ch x) :=
        Complex.ofRealCLM.differentiableAt.comp (ch x)
          ((C.χ_ext_contDiff j).contDiffAt.differentiableAt (by simp))
      have hdbar_c := dbarScalar_comp_change (C.P m).chartIdx (C.P j).chartIdx hx.2.1 hχj_diff
      rw [← hdbar_c]
      have hev_χ : (fun z => (C.χ_ext j (ch z) : ℂ)) =ᶠ[𝓝 x]
          fun z => (C.χ_in_chart j am z : ℂ) := by
        filter_upwards [((B.hasOpenOverlaps am aj).inter (B.S.isOpen_core am)).mem_nhds
          ⟨hx.2.1, hx.1.2⟩] with z hz
        rw [← C.χ_ext_transport j am hz.2, if_pos hz.1]
      have hdbar_eq : dbarScalar (fun z => (C.χ_ext j (ch z) : ℂ)) x =
          dbarScalar (fun z => (C.χ_in_chart j am z : ℂ)) x := by
        unfold dbarScalar; rw [hev_χ.fderiv_eq]
      dsimp only [ch, am, aj, SplitBallCover.a] at hdbar_eq
      rw [hdbar_eq]
    rw [hU_eq]
    calc ∫ x in U, G m j x
        = ∫ x in K m ∩ U, G m j x := by
            refine setIntegral_eq_of_subset_of_ae_diff_eq_zero
              hU_open.nullMeasurableSet
              inter_subset_right (Eventually.of_forall fun x hx => ?_)
            have hnk : x ∉ K m := fun hm => hx.2 ⟨hm, hx.1⟩
            simp only [G]; split_ifs
            · rw [C.χ_ext_supp m hnk, zero_mul]
            · rfl
      _ = ∫ x in K m, G m j x := by
            symm
            refine setIntegral_eq_of_subset_of_ae_diff_eq_zero
              isClosed_ball.nullMeasurableSet
              inter_subset_left (Eventually.of_forall fun x hx => ?_)
            have hnot : ¬ (x ∈ B.S.overlap am aj ∧ ch x ∈ K j) := by
              rintro ⟨ho, hchK⟩
              exact hx.2 ⟨hx.1, ⟨hK_sub_P m hx.1, hK_sub_core m hx.1⟩, ho,
                hK_sub_P j hchK, hK_sub_core j hchK⟩
            have hd0 := dbarScalar_χ_in_chart_zero_off C m j (hK_sub_core m hx.1) hnot
            simp only [G, hd0, zero_mul]
            split_ifs
            · rw [show (fun _ : Fin n => (0 : ℂ)) = 0 from rfl, map_zero]; simp
            · rfl
  rw [pairing_range_step1 hHol hKill C RW RY hD g w, neg_eq_zero]
  have hpart : ∀ j : C.t,
      ∫ y in K j, ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a =
        ∑ m : C.t, ∫ y in K j, C.χ_in_chart m (C.a j) y * ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a := by
    intro j
    have hint_m : ∀ m : C.t, IntegrableOn
        (fun y => C.χ_in_chart m (C.a j) y * ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a) (K j) volume := by
      intro m
      have hχc : ContinuousOn (C.χ_in_chart m (C.a j)) (K j) :=
        ((C.χ_in_chart_contDiffOn m (C.a j) 0).continuousOn).mono (hK_sub_core j)
      obtain ⟨Mχ, hMχ⟩ := (isCompact_closedBall (C.c j) (2 * C.r j)).exists_bound_of_continuousOn hχc.norm
      have hint_ψ : IntegrableOn (fun y => ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a) (K j) volume := by
        refine integrable_finset_sum _ fun a _ => ?_
        obtain ⟨M, hM⟩ := (isCompact_closedBall (C.c j) (2 * C.r j)).exists_bound_of_continuousOn
          (rangePsi_continuous hHol hKill C g j a).norm.continuousOn
        refine ((integrable_mul_of_isChartSobolev (hcore_fin (C.a j)) ((RW.mem w).2 (C.a j) a)
          (rangePsi_continuous hHol hKill C g j a) (M := max M 0) fun y => ?_).1).mono_set (hK_sub_core j)
        by_cases hy : y ∈ K j
        · have h1 := hM y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
        · rw [rangePsi_supp hHol hKill C g j hy]; simp
      refine hint_ψ.bdd_mul' (hχc.aestronglyMeasurable isClosed_ball.measurableSet) (c := max Mχ 0) ?_
      filter_upwards [ae_restrict_mem isClosed_ball.measurableSet] with y hy
      have h1 := hMχ y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    rw [← integral_finset_sum _ fun m _ => hint_m m]
    refine setIntegral_congr_fun isClosed_ball.measurableSet fun y hy => ?_
    rw [← Finset.sum_mul, C.χ_in_chart_sum_one (C.a j) (hK_sub_core j hy), one_mul]
  change ∑ j : C.t, ∫ y in K j, ∑ a : ι, RW.sec w (C.a j) y a * rangePsi C g j y a = 0
  simp_rw [hpart, hchange]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← integral_finset_sum _ fun j _ => hG_int m j]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  simp only [G, if_pos (hK_sub_P m hx)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ a : ι,
      ∑ j : C.t, RW.sec w (C.a m) x a *
        dualFrame ((C.P m).coordFrame x)
          (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x *
            localDensity (C.P m) g x l) a = 0 := by
    intro a
    rw [← Finset.mul_sum]
    have hdu : (∑ j : C.t, dualFrame ((C.P m).coordFrame x)
        (fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x *
          localDensity (C.P m) g x l)) a = 0 := by
      rw [← map_sum]
      have hvec : (∑ j : C.t, fun l => dbarScalar (fun z => (C.χ_in_chart j (C.a m) z : ℂ)) x *
          localDensity (C.P m) g x l) = 0 := by
        ext l
        simp only [Finset.sum_apply, ← Finset.sum_mul, sum_dbarScalar_χ_in_chart C m (hK_sub_core m hx),
          zero_mul, Pi.zero_apply]
      rw [hvec, map_zero, Pi.zero_apply]
    simp only [Finset.sum_apply] at hdu
    rw [hdu, mul_zero]
  simp [hinner]

end PairingRange

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
