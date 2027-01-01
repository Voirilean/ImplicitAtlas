import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.CoreDisk
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Period
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic

/-!
# Target Norm Upper Bound: Finite Cover & Periodic Cylinder Helpers

Proves:
1. `chartSobolevNorm_finiteCover_le` and `chartSobolevNormVec_finiteCover_le`: uniform finite-cover
   upper bound on `chartSobolevNormVec` with constant independent of the function `F`.
2. `cyl_to_chartSobolev_bound`: converts a periodic `HasPieceNormSq` on `r : CylinderRegion` into
   a `chartSobolevNormVec` bound on any bounded open subset `V' ⊆ r.strip`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (redPeriod)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

/-! ### Restriction of `chartWeakDerivWord` and uniform finite cover bound -/

lemma restrictChartWeakDeriv {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun ψ hψ => ?_⟩
  have hψU : IsChartTestFunction U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hVU⟩
  have hid := h.2.2 ψ hψU
  have hsupp_fd : ∀ y, y ∉ V → fderiv ℝ ψ y v = 0 := fun y hy => by
    have hy0 : y ∉ tsupport ψ := fun hmem => hy (hψ.2.2 hmem)
    have hzero : ψ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.mp hy0
    have hfd : fderiv ℝ ψ y = 0 := by
      rw [hzero.fderiv_eq]; change fderiv ℝ (fun _ => (0 : ℝ)) y = 0; simp
    simp [hfd]
  have hsupp_ψ : ∀ y, y ∉ V → ψ y = 0 := fun y hy =>
    image_eq_zero_of_nmem_tsupport fun hmem => hy (hψ.2.2 hmem)
  have hL : ∫ y in V, f y * fderiv ℝ ψ y v = ∫ y in U, f y * fderiv ℝ ψ y v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hsupp_fd y hy]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        simp [hsupp_fd y (fun hv => hy (hVU hv))]).symm
  have hR : ∫ y in V, g y * ψ y = ∫ y in U, g y * ψ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hsupp_ψ y hy]).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        simp [hsupp_ψ y (fun hv => hy (hVU hv))]).symm
  rw [hL, hR, hid]

lemma restrictChartWeakDerivWord {U V : Set PlaneCoord} (hVU : V ⊆ U)
    (ws : List PlaneCoord) {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivWord U ws f g) :
    chartWeakDerivWord V ws f g := by
  induction ws generalizing g with
  | nil => exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v ws ih =>
    obtain ⟨hmid, h1, h2⟩ := h
    exact ⟨hmid, ih h1, restrictChartWeakDeriv hVU h2⟩

lemma chartSobolevNorm_finiteCover_le {α : Type} [Fintype α] {U : Set PlaneCoord} (hU : IsOpen U)
    (W : α → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i)
    (k' : ℕ) (f : PlaneCoord → ℝ) (hf : ∀ i, IsChartSobolev (W i) k' 2 f) :
    IsChartSobolev U k' 2 f ∧
      chartSobolevNorm U k' 2 f ≤
        ((chartMultiIndices k').card : ℝ) * ∑ i, chartSobolevNorm (W i) k' 2 f := by
  have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hsob : IsChartSobolev U k' 2 f :=
    (finiteCover α U hU W hW hcov k' 2 hp2 (fun _ => f) hf f (fun _ => EventuallyEq.rfl)).1
  refine ⟨hsob, ?_⟩
  obtain ⟨G, hG⟩ := hsob
  have hGi : ∀ i, ∃ Gi, HasChartWeakJet (W i) k' 2 f Gi := hf
  choose Gi hGi using hGi
  have hmulti : ∀ ab ∈ chartMultiIndices k',
      (eLpNorm (G ab) 2 (volume.restrict U)).toReal ≤
        ∑ i, chartSobolevNorm (W i) k' 2 f := by
    intro ab hab
    have hsq_U : eLpNorm (G ab) 2 (volume.restrict U) ^ (2 : ℝ) =
        ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using
        (lintegral_nnnorm_rpow_eq (volume.restrict U) hp2 (G ab)).symm
    have hsub : U ⊆ ⋃ i, U ∩ W i := fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    have hpiece : ∀ i, ∫⁻ x in U ∩ W i, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((chartSobolevNorm (W i) k' 2 f) ^ 2) := by
      intro i
      have hae : G ab =ᵐ[volume.restrict (U ∩ W i)] Gi i ab := by
        have h1 := restrictChartWeakDerivWord (V := U ∩ W i) inter_subset_left (chartDirectionWord ab) (hG ab hab).1
        have h2 := restrictChartWeakDerivWord (V := U ∩ W i) inter_subset_right (chartDirectionWord ab) (hGi i ab hab).1
        exact weakWordUnique_ae (U ∩ W i) (hU.inter (hW i)) (chartDirectionWord ab)
          f f (G ab) (Gi i ab) EventuallyEq.rfl h1 h2
      have hcongr : ∫⁻ x in U ∩ W i, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
          ∫⁻ x in U ∩ W i, (‖Gi i ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
        lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
      rw [hcongr]
      have hle_W : ∫⁻ x in U ∩ W i, (‖Gi i ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          eLpNorm (Gi i ab) 2 (volume.restrict (W i)) ^ (2 : ℝ) := by
        have hsq_W : eLpNorm (Gi i ab) 2 (volume.restrict (W i)) ^ (2 : ℝ) =
            ∫⁻ x in W i, (‖Gi i ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          simpa only [ENNReal.toReal_ofNat] using
            (lintegral_nnnorm_rpow_eq (volume.restrict (W i)) hp2 (Gi i ab)).symm
        rw [hsq_W]
        exact lintegral_mono_set inter_subset_right
      have hjb := (jetNormBounds (W i) (hW i) k' 2 hp2 (Gi i) (fun c hc => (hGi i c hc).2)).1 ab hab
      have hnorm_eq : chartSobolevNorm (W i) k' 2 f =
          (chartJetNormPow (W i) k' 2 (Gi i) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
        unfold chartSobolevNorm chartSobolevENorm
        rw [weakJetNormAgreement_ae (W i) (hW i) k' 2 f (Gi i) (hGi i)]
      have hto_le : (eLpNorm (Gi i ab) 2 (volume.restrict (W i))).toReal ≤
          chartSobolevNorm (W i) k' 2 f := by
        rw [hnorm_eq]; exact hjb
      have hfin : eLpNorm (Gi i ab) 2 (volume.restrict (W i)) ≠ ⊤ := (hGi i ab hab).2.2.ne
      refine hle_W.trans ?_
      rw [← ENNReal.ofReal_toReal hfin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg hto_le 2)
    have hsum_le : eLpNorm (G ab) 2 (volume.restrict U) ^ (2 : ℝ) ≤
        ENNReal.ofReal (∑ i, (chartSobolevNorm (W i) k' 2 f) ^ 2) := by
      rw [hsq_U]
      calc ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ x in ⋃ i, U ∩ W i, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_set hsub
        _ ≤ ∫⁻ x, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂Measure.sum (fun i => volume.restrict (U ∩ W i)) :=
            lintegral_mono' Measure.restrict_iUnion_le le_rfl
        _ = ∑' i, ∫⁻ x in U ∩ W i, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_sum_measure _ _
        _ = ∑ i, ∫⁻ x in U ∩ W i, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := tsum_fintype _
        _ ≤ ∑ i, ENNReal.ofReal ((chartSobolevNorm (W i) k' 2 f) ^ 2) :=
            Finset.sum_le_sum fun i _ => hpiece i
        _ = ENNReal.ofReal (∑ i, (chartSobolevNorm (W i) k' 2 f) ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _).symm
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hto
    have hsq_sum : ∑ i, (chartSobolevNorm (W i) k' 2 f) ^ 2 ≤
        (∑ i, chartSobolevNorm (W i) k' 2 f) ^ 2 := by
      have hnn : ∀ i, 0 ≤ chartSobolevNorm (W i) k' 2 f := fun _ => ENNReal.toReal_nonneg
      calc ∑ i, (chartSobolevNorm (W i) k' 2 f) ^ 2
          ≤ ∑ i, chartSobolevNorm (W i) k' 2 f * (∑ j, chartSobolevNorm (W j) k' 2 f) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)) (hnn i)
        _ = (∑ i, chartSobolevNorm (W i) k' 2 f) ^ 2 := by rw [← Finset.sum_mul, sq]
    exact le_of_sq_le_sq (hto.trans hsq_sum) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k' 2 f G hG]
  refine (jetNormBounds U hU k' 2 hp2 G (fun c hc => (hG c hc).2)).2.trans ?_
  calc ∑ ab ∈ chartMultiIndices k', (eLpNorm (G ab) 2 (volume.restrict U)).toReal
      ≤ ∑ _ab ∈ chartMultiIndices k', ∑ i, chartSobolevNorm (W i) k' 2 f :=
        Finset.sum_le_sum hmulti
    _ = ((chartMultiIndices k').card : ℝ) * ∑ i, chartSobolevNorm (W i) k' 2 f := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma chartSobolevNormVec_finiteCover_le {α ι : Type} [Fintype α] [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) (W : α → Set PlaneCoord) (hW : ∀ i, IsOpen (W i))
    (hcov : U ⊆ ⋃ i, W i) (k' : ℕ) (F : PlaneCoord → ι → ℝ)
    (hF : ∀ i, IsChartSobolevVec (W i) k' 2 F) :
    IsChartSobolevVec U k' 2 F ∧
      chartSobolevNormVec U k' 2 F ≤
        ((chartMultiIndices k').card : ℝ) * ∑ i, chartSobolevNormVec (W i) k' 2 F := by
  have hcomp : ∀ l : ι, IsChartSobolev U k' 2 (fun x => F x l) ∧
      chartSobolevNorm U k' 2 (fun x => F x l) ≤
        ((chartMultiIndices k').card : ℝ) * ∑ i, chartSobolevNorm (W i) k' 2 (fun x => F x l) :=
    fun l => chartSobolevNorm_finiteCover_le hU W hW hcov k' (fun x => F x l) (fun i => hF i l)
  refine ⟨fun l => (hcomp l).1, ?_⟩
  unfold chartSobolevNormVec
  calc ∑ l : ι, chartSobolevNorm U k' 2 (fun x => F x l)
      ≤ ∑ l : ι, ((chartMultiIndices k').card : ℝ) *
          ∑ i, chartSobolevNorm (W i) k' 2 (fun x => F x l) :=
        Finset.sum_le_sum fun l _ => (hcomp l).2
    _ = ((chartMultiIndices k').card : ℝ) * ∑ i, ∑ l : ι, chartSobolevNorm (W i) k' 2 (fun x => F x l) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-! ### Periodic cylinder piece to chart Sobolev bound on a bounded open subset -/

private lemma period_ae_mem_strip (r : CylinderRegion) :
    ∀ᵐ y ∂volume.restrict r.period, y ∈ r.strip := by
  have hzero : volume (r.period \ r.strip) = 0 := by
    have hsub : r.period \ r.strip ⊆
        {y : PlaneCoord | y 1 = match r with
          | .positive a => a | .negative b => b | .finite a _ => a} ∪
        {y : PlaneCoord | y 1 = match r with
          | .positive a => a | .negative b => b | .finite _ b => b} := by
      intro y ⟨hp, hs⟩
      cases r with
      | positive a => left; exact le_antisymm (not_lt.mp hs) hp.2.2
      | negative b => left; exact le_antisymm hp.2.2 (not_lt.mp hs)
      | finite a b =>
        by_cases h1 : a < y 1
        · right; exact le_antisymm hp.2.2.2 (not_lt.mp fun h2 => hs ⟨h1, h2⟩)
        · left; exact le_antisymm (not_lt.mp h1) hp.2.2.1
    have hline : ∀ c : ℝ, volume {y : PlaneCoord | y 1 = c} = 0 := fun c => by
      let L : Submodule ℝ PlaneCoord :=
        LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
      have hL_ne : L ≠ ⊤ := by
        intro htop
        have hmem : plane 1 0 ∈ L := by rw [htop]; trivial
        have h1 : (plane 1 0 : PlaneCoord) 1 = 0 := hmem
        simp [plane_apply_one] at h1
      have hS : {y : PlaneCoord | y 1 = c} = (fun y => y + (-plane c 0)) ⁻¹' (L : Set PlaneCoord) := by
        ext y
        change y 1 = c ↔ (y + (-plane c 0)) 1 = 0
        simp [plane_apply_one, sub_eq_zero, ← sub_eq_add_neg]
      rw [hS, measure_preimage_add_right volume (-plane c 0) (L : Set PlaneCoord)]
      exact Measure.addHaar_submodule (volume : Measure PlaneCoord) L hL_ne
    exact measure_mono_null hsub (measure_union_null (hline _) (hline _))
  rw [ae_restrict_iff' (periodMeas r)]
  have : ∀ᵐ y ∂volume, y ∉ r.period \ r.strip := by rw [ae_iff]; simpa using hzero
  filter_upwards [this] with y hy hmem
  by_contra hns; exact hy ⟨hmem, hns⟩

lemma cyl_to_chartSobolev_bound {ι κ : Type} [Fintype ι] [Fintype κ] (proj : ι → κ)
    (r : CylinderRegion)
    {V' : Set PlaneCoord} (hV'_open : IsOpen V') (hV'_sub : V' ⊆ r.strip)
    (hV'_bdd : ∃ R : ℝ, ∀ y ∈ V', |y 0| ≤ R) (k' : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h_cyl : PlaneCoord → κ → ℝ) (x : ℝ),
      0 ≤ x → ContinuousOn h_cyl r.strip → IsPeriodicIn r h_cyl →
      HasPieceNormSq r 0 k' δ 0 h_cyl x →
      IsChartSobolevVec V' k' 2 (fun y l => h_cyl y (proj l)) ∧
      chartSobolevNormVec V' k' 2 (fun y l => h_cyl y (proj l)) ≤ C * Real.sqrt x := by
  obtain ⟨R, hR⟩ := hV'_bdd
  obtain ⟨M, hM⟩ := redBound r R
  have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  refine ⟨(Fintype.card ι : ℝ) * ((chartMultiIndices k').card : ℝ) * Real.sqrt M + 1,
    by positivity, fun h_cyl x hx_nn hcont hper hpiece => ?_⟩
  obtain ⟨G, hG, hwf, hweq⟩ := hpiece
  have hG_V' : HasCovJet V' 0 k' h_cyl G :=
    fun wd hwd => restrictWord r.isOpen_strip hV'_open hV'_sub (hG wd hwd)
  have hword_lp : ∀ wd : List (Fin 2), wd.length ≤ k' → ∀ l : κ,
      Memℒp (fun y => G wd y l) 2 (volume.restrict V') ∧
      (eLpNorm (fun y => G wd y l) 2 (volume.restrict V')).toReal ≤ Real.sqrt M * Real.sqrt x := by
    intro wd hwd l
    have hm : AEStronglyMeasurable (fun y => G wd y l) (volume.restrict V') :=
      (covJet_aestronglyMeasurable r.isOpen_strip hcont hG hwd l).mono_measure
        (Measure.restrict_mono hV'_sub le_rfl)
    have hred_V' : ∀ᵐ y ∂volume.restrict V', G wd (redPeriod y) l = G wd y l :=
      ae_restrict_of_ae_restrict_of_subset hV'_sub (wordRed hper hG hwd l)
    have hper_le : ∫⁻ y in r.period, (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal x := by
      have hJ_per : ∀ᵐ y ∂volume.restrict r.period,
          (G wd y l) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
            weightedIntegrand k' δ r.distance (pieceJets 0 h_cyl G) y := by
        have h0 := ae_imp_of_ae_restrict (jet_sq_le_weightedIntegrand (δ := δ) (dist := r.distance) hG hwd l)
        rw [ae_restrict_iff' (periodMeas r)]
        filter_upwards [h0, ae_imp_of_ae_restrict (period_ae_mem_strip r)] with y hy hys hp
        exact hy (hys hp)
      have hpt : ∀ᵐ y ∂volume.restrict r.period,
          (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal (weightedIntegrand k' δ r.distance (pieceJets 0 h_cyl G) y) := by
        filter_upwards [hJ_per, self_mem_ae_restrict (periodMeas r)] with y hy hmem
        have hexp : 1 ≤ Real.exp (2 * δ * r.distance y) :=
          Real.one_le_exp (mul_nonneg (by positivity) (periodNonneg hmem))
        have hsq_le : (G wd y l) ^ 2 ≤ weightedIntegrand k' δ r.distance (pieceJets 0 h_cyl G) y :=
          (le_mul_of_one_le_right (sq_nonneg _) hexp).trans hy
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
        exact ENNReal.ofReal_le_ofReal hsq_le
      calc ∫⁻ y in r.period, (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ y in r.period, ENNReal.ofReal
              (weightedIntegrand k' δ r.distance (pieceJets 0 h_cyl G) y) := lintegral_mono_ae hpt
        _ = ENNReal.ofReal x := by
            unfold weightedIntegrand
            rw [← ofReal_integral_eq_lintegral_ofReal hwf
              (ae_of_all _ fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Real.exp_pos _).le)]
            congr 1
            have h0 : frameNormSq (0 : κ → ℝ) = 0 := by simp [frameNormSq]
            rw [h0, zero_add] at hweq
            exact hweq.symm
    have hint_V' : ∫⁻ y in V', (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal ((M : ℝ) * x) := by
      calc ∫⁻ y in V', (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          = ∫⁻ y in V', (‖G wd (redPeriod y) l‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
            lintegral_congr_ae (hred_V'.mono fun y hy => by dsimp only; rw [hy])
        _ ≤ (M : ℝ≥0∞) * ∫⁻ y in r.period, (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
            hM V' hV'_open.measurableSet hV'_sub hR (fun z => (‖G wd z l‖₊ : ℝ≥0∞) ^ (2 : ℝ))
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal x := mul_le_mul_left' hper_le _
        _ = ENNReal.ofReal ((M : ℝ) * x) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    have hsq_eq : eLpNorm (fun y => G wd y l) 2 (volume.restrict V') ^ (2 : ℝ) =
        ∫⁻ y in V', (‖G wd y l‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using
        (lintegral_nnnorm_rpow_eq (volume.restrict V') hp2 (fun y => G wd y l)).symm
    have hlt : eLpNorm (fun y => G wd y l) 2 (volume.restrict V') < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
        (by rw [hsq_eq]; exact hint_V'.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨⟨hm, hlt⟩, ?_⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsq_eq.symm ▸ hint_V')
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg M) hx_nn),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hto
    have hsq_rhs : (Real.sqrt M * Real.sqrt x) ^ 2 = (M : ℝ) * x := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt hx_nn]
    exact le_of_sq_le_sq (hsq_rhs.symm ▸ hto) (by positivity)
  have hcomp : ∀ l : ι, IsChartSobolev V' k' 2 (fun y => h_cyl y (proj l)) ∧
      chartSobolevNorm V' k' 2 (fun y => h_cyl y (proj l)) ≤
        ((chartMultiIndices k').card : ℝ) * Real.sqrt M * Real.sqrt x := by
    intro l
    have hjet : HasChartWeakJet V' k' 2 (fun y => h_cyl y (proj l))
        (fun ab y => G (canonicalWord ab) y (proj l)) :=
      canonicalJet hG_V' (proj l) (fun wd hwd => (hword_lp wd hwd (proj l)).1)
    refine ⟨⟨_, hjet⟩, ?_⟩
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae V' hV'_open k' 2 _ _ hjet]
    refine (jetNormBounds V' hV'_open k' 2 hp2 _ (fun ab hab => (hjet ab hab).2)).2.trans ?_
    calc ∑ ab ∈ chartMultiIndices k',
            (eLpNorm (fun y => G (canonicalWord ab) y (proj l)) 2 (volume.restrict V')).toReal
        ≤ ∑ _ab ∈ chartMultiIndices k', Real.sqrt M * Real.sqrt x :=
          Finset.sum_le_sum fun ab hab =>
            (hword_lp (canonicalWord ab) (by simpa [canonicalWord] using (Finset.mem_filter.mp hab).2) (proj l)).2
      _ = ((chartMultiIndices k').card : ℝ) * Real.sqrt M * Real.sqrt x := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine ⟨fun l => (hcomp l).1, ?_⟩
  unfold chartSobolevNormVec
  calc ∑ l : ι, chartSobolevNorm V' k' 2 (fun y => h_cyl y (proj l))
      ≤ ∑ _l : ι, ((chartMultiIndices k').card : ℝ) * Real.sqrt M * Real.sqrt x :=
        Finset.sum_le_sum fun l _ => (hcomp l).2
    _ = (Fintype.card ι : ℝ) * ((chartMultiIndices k').card : ℝ) * Real.sqrt M * Real.sqrt x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ((Fintype.card ι : ℝ) * ((chartMultiIndices k').card : ℝ) * Real.sqrt M + 1) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper
