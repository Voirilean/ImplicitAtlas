import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PairingDef

/-!
# Local evaluation and injectivity of the global pairing

Proves `pairing_pushY` (evaluating `pairing C RY g` on a local pushed section `pushY` reduces
to a single chart integral against `dualFrame (P₀.coordFrame x) (localDensity P₀ g x)`) and
`pairing_injective`.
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

section PairingLocal

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Evaluating `pairing C RY g` on a local pushed section `pushY` reduces to a single chart integral. -/
lemma pairing_pushY (hHol : HolomorphicCharts Γ B)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (g : DualSpace d) (P₀ : SplitPatch B d τ)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ P₀.coordOpen)
    {v : PlaneCoord → ι → ℝ} (hv : ContDiff ℝ (k - 1) v) (hsupp : ∀ z ∉ K, v z = 0) :
    pairing hHol C RY g (pushY B RY P₀.chartIdx hK hV hKV (hVc.trans P₀.coordOpen_sub_core) hv hsupp) =
      ∫ x in P₀.coordOpen, ∑ i : ι, v x i * dualFrame (P₀.coordFrame x) (localDensity P₀ g x) i := by
  change pairingCLM hHol C RY g _ = _
  rw [pairingCLM_apply]
  unfold pairingVal
  let a₀ := P₀.chartIdx
  let hVc_core : V ⊆ B.S.core a₀ := hVc.trans P₀.coordOpen_sub_core
  let f₀ : PlaneCoord → ℝ := fun x =>
    ∑ i : ι, v x i * dualFrame (P₀.coordFrame x) (localDensity P₀ g x) i
  have hf₀_cont : ContinuousOn f₀ P₀.coordOpen := by
    have hd := (dualFrame_contDiffOn (P₀.isOpen_coordOpen hHol) P₀.coordFrame
      (P₀.coordFrame_contDiffOn hHol) (localDensity_contDiffOn hHol P₀ g)).continuousOn
    refine continuousOn_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).comp hv.continuous).continuousOn.mul
      ((continuous_apply i).continuousOn.comp hd (fun _ _ => mem_univ _))
  have hterm : ∀ j : C.t,
      (∫ y in B.S.core (C.a j),
        ∑ i : ι, RY.sec (pushY B RY a₀ hK hV hKV hVc_core hv hsupp) (C.a j) y i *
          pairingWeight C g j y i) =
      ∫ x in P₀.coordOpen, C.χ_in_chart j a₀ x * f₀ x := by
    intro j
    let aj := C.a j
    let ch := B.S.change a₀ aj
    let S : Set PlaneCoord := P₀.coordOpen ∩ B.S.overlap a₀ aj ∩ ch ⁻¹' (C.P j).coordOpen
    let T : Set PlaneCoord := (C.P j).coordOpen ∩ B.S.overlap aj a₀ ∩ B.S.change aj a₀ ⁻¹' P₀.coordOpen
    have hS_open : IsOpen S := by
      have h2 := (B.smoothAtlas 0 a₀ aj).continuousOn.isOpen_inter_preimage
        (B.hasOpenOverlaps a₀ aj) ((C.P j).isOpen_coordOpen hHol)
      have hEq : S = P₀.coordOpen ∩ (B.S.overlap a₀ aj ∩ ch ⁻¹' (C.P j).coordOpen) := by
        ext x; simp [S, and_assoc]
      rw [hEq]
      exact (P₀.isOpen_coordOpen hHol).inter h2
    have hT_open : IsOpen T := by
      have h2 := (B.smoothAtlas 0 aj a₀).continuousOn.isOpen_inter_preimage
        (B.hasOpenOverlaps aj a₀) (P₀.isOpen_coordOpen hHol)
      have hEq : T = (C.P j).coordOpen ∩ (B.S.overlap aj a₀ ∩ B.S.change aj a₀ ⁻¹' P₀.coordOpen) := by
        ext y; simp [T, and_assoc]
      rw [hEq]
      exact ((C.P j).isOpen_coordOpen hHol).inter h2
    have hT_sub : T ⊆ B.S.core aj := fun y hy => (C.P j).coordOpen_sub_core hy.1.1
    have hstep1 : (∫ y in B.S.core aj,
        ∑ i : ι, RY.sec (pushY B RY a₀ hK hV hKV hVc_core hv hsupp) aj y i *
          pairingWeight C g j y i) =
        ∫ y in B.S.core aj, ∑ i : ι, glue B B.F a₀ v aj y i * pairingWeight C g j y i := by
      refine integral_congr_ae ?_
      filter_upwards [pushY_sec B RY a₀ hK hV hKV hVc_core hv hsupp aj] with y hy
      simp only [hy]
    rw [hstep1]
    have hstep2 : (∫ y in B.S.core aj, ∑ i : ι, glue B B.F a₀ v aj y i * pairingWeight C g j y i) =
        ∫ y in T, ∑ i : ι, glue B B.F a₀ v aj y i * pairingWeight C g j y i := by
      refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (B.S.isOpen_core aj).measurableSet.nullMeasurableSet hT_sub ?_
      filter_upwards with y hy
      have hnotT : y ∉ T := hy.2
      by_cases hyP : y ∈ (C.P j).coordOpen
      · by_cases hyo : y ∈ B.S.overlap aj a₀
        · have hnotP0 : B.S.change aj a₀ y ∉ P₀.coordOpen := fun hp => hnotT ⟨⟨hyP, hyo⟩, hp⟩
          have hnotK : B.S.change aj a₀ y ∉ K := fun hk => hnotP0 (hVc (hKV hk))
          simp [glue, if_pos hyo, hsupp _ hnotK]
        · simp [glue, if_neg hyo]
      · have hnot2 : y ∉ closedBall (C.c j) (2 * C.r j) := fun hm =>
          hyP ((C.hsub j) ((closedBall_subset_closedBall (by linarith [C.hr j])) hm))
        simp [pairingWeight_supp C g j hnot2]
    rw [hstep2]
    have himg : ch '' S = T := by
      ext y; constructor
      · rintro ⟨x, ⟨⟨hxP0, hxo⟩, hxPj⟩, rfl⟩
        obtain ⟨hback, hch_ov, _⟩ := extChange_back B a₀ aj hxo
        refine ⟨⟨hxPj, hch_ov⟩, ?_⟩
        show B.S.change aj a₀ (B.S.change a₀ aj x) ∈ P₀.coordOpen
        rwa [hback]
      · rintro ⟨⟨hyPj, hyo⟩, hyP0⟩
        obtain ⟨hback, hch_ov, _⟩ := extChange_back B aj a₀ hyo
        refine ⟨B.S.change aj a₀ y, ⟨⟨hyP0, hch_ov⟩, ?_⟩, hback⟩
        show B.S.change a₀ aj (B.S.change aj a₀ y) ∈ (C.P j).coordOpen
        rwa [hback]
    have hinj : InjOn ch S := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (extChange_back B a₀ aj hx₁.1.2).1
      have h2 := (extChange_back B a₀ aj hx₂.1.2).1
      dsimp only [ch] at heq
      rw [← h1, ← h2, heq]
    have hderiv : ∀ x ∈ S, HasFDerivWithinAt ch (fderiv ℝ ch x) S x := fun x hx =>
      ((B.smoothAtlas 1 a₀ aj).contDiffAt ((B.hasOpenOverlaps a₀ aj).mem_nhds hx.1.2)
        |>.differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hS_open.measurableSet hderiv hinj]
    have hstep3 : (∫ x in S, |(fderiv ℝ ch x).det| •
        ∑ i : ι, glue B B.F a₀ v aj (ch x) i * pairingWeight C g j (ch x) i) =
        ∫ x in S, C.χ_in_chart j a₀ x * f₀ x := by
      refine setIntegral_congr_fun hS_open.measurableSet fun x hx => ?_
      obtain ⟨hback, hch_ov, hsymm⟩ := extChange_back B a₀ aj hx.1.2
      have hglue : glue B B.F a₀ v aj (ch x) =
          B.F.trans a₀ aj ((B.S.chart a₀).symm x) *ᵥ v x := by
        dsimp only [ch]
        simp only [glue, if_pos hch_ov, hback, hsymm]
      have hpw : pairingWeight C g j (ch x) =
          C.χ_ext j (ch x) • dualFrame ((C.P j).coordFrame (ch x)) (localDensity (C.P j) g (ch x)) :=
        pairingWeight_eq_of_mem C g j hx.2
      have hχ : C.χ_ext j (ch x) = C.χ_in_chart j a₀ x := by
        have ht := C.χ_ext_transport j a₀ (P₀.coordOpen_sub_core hx.1.1)
        rwa [if_pos hx.1.2] at ht
      rw [hglue, hpw, smul_eq_mul]
      have hpull : (∑ i : ι, (B.F.trans a₀ aj ((B.S.chart a₀).symm x) *ᵥ v x) i *
          (C.χ_ext j (ch x) • dualFrame ((C.P j).coordFrame (ch x)) (localDensity (C.P j) g (ch x))) i) =
          C.χ_ext j (ch x) * ∑ i : ι, (B.F.trans a₀ aj ((B.S.chart a₀).symm x) *ᵥ v x) i *
            dualFrame ((C.P j).coordFrame (ch x)) (localDensity (C.P j) g (ch x)) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hpull, ← mul_assoc, mul_comm |(fderiv ℝ ch x).det|, mul_assoc]
      have hov : |(fderiv ℝ ch x).det| *
          ∑ i : ι, (B.F.trans a₀ aj ((B.S.chart a₀).symm x) *ᵥ v x) i *
            dualFrame ((C.P j).coordFrame (ch x)) (localDensity (C.P j) g (ch x)) i = f₀ x :=
        dualFrame_pairing_overlap hHol P₀ (C.P j) g hx.1.1 hx.1.2 hx.2 (v x)
      rw [hov, hχ]
    rw [hstep3]
    symm
    refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (P₀.isOpen_coordOpen hHol).measurableSet.nullMeasurableSet
      (fun x hx => hx.1.1) ?_
    filter_upwards with x hx
    have htr := C.χ_ext_transport j a₀ (P₀.coordOpen_sub_core hx.1)
    by_cases hxo : x ∈ B.S.overlap a₀ aj
    · have hnotPj : ch x ∉ (C.P j).coordOpen := fun hp => hx.2 ⟨⟨hx.1, hxo⟩, hp⟩
      have hnot2 : ch x ∉ closedBall (C.c j) (2 * C.r j) := fun hm =>
        hnotPj ((C.hsub j) ((closedBall_subset_closedBall (by linarith [C.hr j])) hm))
      rw [if_pos hxo, C.χ_ext_supp j hnot2] at htr
      rw [← htr, zero_mul]
    · rw [if_neg hxo] at htr
      rw [← htr, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  have hint_j : ∀ j : C.t, IntegrableOn (fun x => C.χ_in_chart j a₀ x * f₀ x) P₀.coordOpen volume := by
    intro j
    have hcont_j : ContinuousOn (fun x => C.χ_in_chart j a₀ x * f₀ x) K :=
      (((C.χ_in_chart_contDiffOn j a₀ 0).continuousOn.mono P₀.coordOpen_sub_core).mul hf₀_cont).mono
        (hKV.trans hVc)
    have hsupp_j : ∀ x ∉ K, C.χ_in_chart j a₀ x * f₀ x = 0 := fun x hx => by
      simp [f₀, hsupp x hx]
    have hiK : IntegrableOn (fun x => C.χ_in_chart j a₀ x * f₀ x) K volume :=
      hcont_j.integrableOn_compact hK
    have hdiff : IntegrableOn (fun x => C.χ_in_chart j a₀ x * f₀ x) (P₀.coordOpen \ K) volume :=
      (integrableOn_zero (s := P₀.coordOpen \ K) (μ := volume)).congr_fun
        (fun x hx => (hsupp_j x hx.2).symm)
        ((P₀.isOpen_coordOpen hHol).measurableSet.diff hK.measurableSet)
    rw [← union_diff_cancel (hKV.trans hVc)]
    exact hiK.union hdiff
  rw [← integral_finset_sum _ fun j _ => hint_j j]
  refine setIntegral_congr_fun (P₀.isOpen_coordOpen hHol).measurableSet fun x hx => ?_
  rw [← Finset.sum_mul, C.χ_in_chart_sum_one a₀ (P₀.coordOpen_sub_core hx), one_mul]

/-- The pairing `DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)` is injective. -/
lemma pairing_injective (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ)
    (C : SplitBallCover B d τ) (RY : SobolevRealization B.S B.F (k - 1) 2 Y) :
    Function.Injective (pairing hHol C RY) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hdens_zero : ∀ (P : SplitPatch B d τ), ∀ x ∈ P.coordOpen, localDensity P g x = 0 := by
    intro P x₀ hx₀
    have hopen := P.isOpen_coordOpen hHol
    obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hx₀)
    let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
    let v : PlaneCoord → ι → ℝ := fun x =>
      if x ∈ P.coordOpen then b x • dualFrame (P.coordFrame x) (localDensity P g x) else 0
    have hv_supp : ∀ x ∉ closedBall x₀ (R / 2), v x = 0 := by
      intro x hx
      unfold v
      split_ifs with h
      · have hdist : R / 2 ≤ dist x x₀ := le_of_lt (not_le.1 fun hle => hx (mem_closedBall.2 hle))
        rw [b.zero_of_le_dist hdist, zero_smul]
      · rfl
    have hv_cd : ContDiff ℝ (k - 1) v := by
      refine (contDiff_iff_contDiffAt.2 fun x => ?_).of_le (WithTop.coe_le_coe.mpr le_top)
      by_cases hx : x ∈ P.coordOpen
      · have hd := dualFrame_contDiffOn hopen P.coordFrame (P.coordFrame_contDiffOn hHol)
          (localDensity_contDiffOn hHol P g)
        refine (b.contDiff.contDiffAt.smul (hd.contDiffAt (hopen.mem_nhds hx))).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact if_pos hy
      · have hx2 : x ∉ closedBall x₀ (R / 2) := fun hm =>
          hx (hRsub ((closedBall_subset_closedBall (by linarith)) hm))
        refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
        have hcl : IsClosed (closedBall x₀ (R / 2)) := isClosed_ball
        filter_upwards [hcl.isOpen_compl.mem_nhds hx2] with y hy
        exact hv_supp y hy
    have hVsub : ball x₀ R ⊆ P.coordOpen := ball_subset_closedBall.trans hRsub
    have hKV : closedBall x₀ (R / 2) ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
    have h0 := pairing_pushY hHol C RY g P (isCompact_closedBall x₀ (R / 2)) isOpen_ball hKV hVsub
      hv_cd hv_supp
    rw [hg, ContinuousLinearMap.zero_apply] at h0
    let F : PlaneCoord → ℝ := fun x =>
      ∑ i : ι, v x i * dualFrame (P.coordFrame x) (localDensity P g x) i
    have hF_nn : ∀ x ∈ P.coordOpen, 0 ≤ F x := fun x hx => by
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [v, if_pos hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_nonneg b.nonneg (mul_self_nonneg _)
    have hF_cont : ContinuousOn F P.coordOpen := by
      have hd := (dualFrame_contDiffOn hopen P.coordFrame (P.coordFrame_contDiffOn hHol)
        (localDensity_contDiffOn hHol P g)).continuousOn
      refine continuousOn_finset_sum _ fun i _ => ?_
      exact ((continuous_apply i).comp hv_cd.continuous).continuousOn.mul
        ((continuous_apply i).continuousOn.comp hd (fun _ _ => mem_univ _))
    have hFx0_zero : F x₀ = 0 := by
      by_contra hne
      have hpos : 0 < F x₀ := lt_of_le_of_ne (hF_nn x₀ hx₀) (Ne.symm hne)
      have hev : ∀ᶠ x in 𝓝 x₀, F x₀ / 2 < F x :=
        (hF_cont.continuousAt (hopen.mem_nhds hx₀)).eventually (Ioi_mem_nhds (half_lt_self hpos))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hev.and (hopen.mem_nhds hx₀))
      have hint_F : IntegrableOn F P.coordOpen volume := by
        have h1 : IntegrableOn F (closedBall x₀ (R / 2)) volume :=
          (hF_cont.mono (hKV.trans hVsub)).integrableOn_compact (isCompact_closedBall _ _)
        have h2 : IntegrableOn F (P.coordOpen \ closedBall x₀ (R / 2)) volume :=
          (integrableOn_zero (s := P.coordOpen \ closedBall x₀ (R / 2)) (μ := volume)).congr_fun
            (fun x hx => by simp [F, hv_supp x hx.2])
            (hopen.measurableSet.diff isClosed_ball.measurableSet)
        rw [← union_diff_cancel (hKV.trans hVsub)]
        exact h1.union h2
      have hle : ∫ x in ball x₀ δ, (F x₀ / 2) ≤ ∫ x in P.coordOpen, F x := by
        calc ∫ x in ball x₀ δ, (F x₀ / 2)
            ≤ ∫ x in ball x₀ δ, F x :=
              setIntegral_mono_on (integrableOn_const.2 (Or.inr measure_ball_lt_top))
                (hint_F.mono_set (fun x hx => (hδ_sub hx).2)) measurableSet_ball
                (fun x hx => (hδ_sub hx).1.le)
          _ ≤ ∫ x in P.coordOpen, F x :=
              setIntegral_mono_set hint_F
                ((ae_restrict_iff' hopen.measurableSet).2 (Eventually.of_forall hF_nn))
                (Eventually.of_forall fun x hx => (hδ_sub hx).2)
      rw [setIntegral_const, smul_eq_mul, ← h0] at hle
      have hvol_pos : 0 < (volume (ball x₀ δ)).toReal :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ hδ).ne' measure_ball_lt_top.ne
      linarith [mul_pos hvol_pos (half_pos hpos)]
    have hdual_zero : dualFrame (P.coordFrame x₀) (localDensity P g x₀) = 0 := by
      ext i
      have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      have hsum : ∑ l : ι, (dualFrame (P.coordFrame x₀) (localDensity P g x₀) l) ^ 2 = 0 := by
        simpa only [F, v, if_pos hx₀, hb1, one_smul, sq] using hFx0_zero
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 hsq
    exact dualFrame_injective (P.coordFrame x₀) (by simpa [dualFrame] using hdual_zero)
  funext K j
  apply Subtype.ext
  funext q
  obtain ⟨P, hPq⟩ := exists_splitPatch_at hHol hSplit q.val
  have hKeq : P.K = K := by
    have h1 : ConnectedComponents.mk P.p.val = P.K := P.p.2
    have h2 : ConnectedComponents.mk q.val = K := q.2
    rw [← h1, ← h2, hPq]
  subst hKeq
  have hpq : P.p = q := Subtype.ext hPq
  subst hpq
  set h := Classical.choose ((g P.K j).property P.p)
  have hh := Classical.choose_spec ((g P.K j).property P.p)
  have hψ_ev := localDensity_eventuallyEq_center hHol P g j
  have hAt_eq := hψ_ev.self_of_nhds
  dsimp only at hAt_eq
  rw [planeToC.symm_apply_apply, P.toCenter_center, congrFun (hdens_zero P P.centerCoord P.centerCoord_mem) j] at hAt_eq
  have hAt : Classical.choose ((g P.K j).property P.p) (chartAt ℂ P.p P.p) = 0 :=
    (mul_eq_zero.1 hAt_eq.symm).resolve_right (P.toCenter_deriv_ne_zero hHol P.centerCoord_mem)
  have hself := hh.2.self_of_nhds
  rw [(chartAt ℂ P.p).left_inv (mem_chart_source ℂ P.p), chartFactor_self, one_pow, mul_one,
    hAt, mul_zero] at hself
  exact hself

end PairingLocal

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
