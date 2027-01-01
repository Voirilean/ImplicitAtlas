import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyEndTail

/-! # Bubble-End Piece Energy (`bubbleEnd_openPiece`) -/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
  (ordered_iff glueOrdered wordUnique restrictWord degree degree_length degree_mem)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble (LocalChanges)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
  (neckField_periodic leib_jet leibR prof contDiff_prof)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I} {p : g.D.P}

lemma bubbleEnd_openPiece (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e ∧
      ∀ (m : ℤ) (y : PlaneCoord),
        y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
        ρ e (y + (m : ℝ) • planeDir 0) = ρ e y)
    (hcore : ∀ a : ModelChart g p,
      ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y))))
        ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
      s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
        (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y)))))
    (hv_end : ∀ (e : NodeEnd g p) (y : PlaneCoord),
      y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
      g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y)
    (hc : LocalChanges g p) (e : NodeEnd g p) :
    ∃ r, OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p v e.1.1 e.1.2) (s.2.1 e) r := by
  let reg := PieceKind.bubbleEnd.region
  let f := g.neckField p v e.1.1 e.1.2
  let c := s.2.1 e
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hbuf_strip : reg.strip ⊆ buffer g p (.inr (e.1.1, e.1.2)) := fun y hy =>
    ⟨hy.le, Or.inl e.2⟩
  obtain ⟨hcont_strip, hloc_strip⟩ := isChartSobolevLocVec_of_local fun z hz =>
    viewed_buffer_local_sobolev hg hp hs (fun e' => ⟨(hρ e').1, (hρ e').2.1⟩)
      hcore hv_end hc (.inr (e.1.1, e.1.2)) (hbuf_strip hz)
  obtain ⟨J, hJ⟩ := glueOrdered reg.isOpen_strip hloc_strip
  have hper : IsPeriodicIn reg f :=
    (ae_restrict_mem reg.isOpen_strip.measurableSet).mono fun y hy =>
      neckField_periodic hg hp v e.1.1 e.1.2 ⟨lt_trans (by norm_num) hy, Or.inl e.2⟩
  have hconst : PieceKind.bubbleEnd.IsConstant f c := by
    obtain ⟨B, hB0, hB⟩ := endRem_bounded_tail hg hp hs hρ e
    intro ε hε
    refine ⟨max 2 (1 + Real.log ((B + 1) / ε) / g.D.δ + 1), fun y _ hyR => ?_⟩
    have hy2 : 2 ≤ y 1 := le_trans (le_max_left _ _) hyR
    have hy1 : 1 < y 1 := by linarith
    have hdiff : f y - c = Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y := by
      dsimp only [f, c]; rw [hv_end e y hy1]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlt : Real.exp (-g.D.δ * (y 1 - 1)) * (B + 1) < ε := by
      have harg : Real.log ((B + 1) / ε) < g.D.δ * (y 1 - 1) := by
        have h1 : 1 + Real.log ((B + 1) / ε) / g.D.δ + 1 ≤ y 1 := le_trans (le_max_right _ _) hyR
        have h2 : Real.log ((B + 1) / ε) / g.D.δ < y 1 - 1 := by linarith
        exact (div_lt_iff₀ hδ_pos).mp h2 |>.trans_eq (mul_comm _ _)
      have hexp : (B + 1) / ε < Real.exp (g.D.δ * (y 1 - 1)) := by
        rw [← Real.exp_log (div_pos (by linarith) hε)]
        exact Real.exp_lt_exp.mpr harg
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
      exact (div_lt_iff₀ (Real.exp_pos _)).mpr ((div_lt_iff₀ hε).mp hexp |>.trans_eq (mul_comm _ _))
    calc Real.exp (-g.D.δ * (y 1 - 1)) * ‖ρ e y‖
        ≤ Real.exp (-g.D.δ * (y 1 - 1)) * B :=
          mul_le_mul_of_nonneg_left (hB y hy2) (Real.exp_pos _).le
      _ < Real.exp (-g.D.δ * (y 1 - 1)) * (B + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
      _ < ε := hlt
  -- Split `reg.period` into `P₁ = {y ∈ reg.period | y 1 ≤ 2}` and `P₂ = {y ∈ reg.period | 2 < y 1}`
  let P₁ : Set PlaneCoord := reg.period ∩ {y | y 1 ≤ 2}
  let P₂ : Set PlaneCoord := reg.period ∩ {y | 2 < y 1}
  have hP_union : reg.period = P₁ ∪ P₂ := by
    ext y; simp only [P₁, P₂, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hy; by_cases h : y 1 ≤ 2; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, not_le.mp h⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  -- Part A: Integrability on `P₁`
  let K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2}
  have hK_compact : IsCompact K := by
    have heq : K = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Set.Icc 0 1 else Set.Icc 0 2) := by
      ext y; simp [K, Fin.forall_fin_two, EuclideanSpace.equiv]; tauto
    rw [heq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  obtain ⟨U, hU_open, hKU, _, hUs⟩ := open_cover_of_compact_local hK_compact fun z hz =>
    viewed_buffer_local_sobolev hg hp hs (fun e' => ⟨(hρ e').1, (hρ e').2.1⟩)
      hcore hv_end hc (.inr (e.1.1, e.1.2)) ⟨hz.2.2.1, Or.inl e.2⟩
  obtain ⟨JU, hJU, hJU_mem⟩ := (ordered_iff hU_open).mpr hUs
  have hP₁_sub_K : P₁ ⊆ K := fun y hy => ⟨hy.1.1, hy.1.2.1.le, hy.1.2.2, hy.2⟩
  have hc0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hper_meas : MeasurableSet reg.period :=
    (measurableSet_le measurable_const hc0.measurable).inter
      ((measurableSet_lt hc0.measurable measurable_const).inter
        (measurableSet_le measurable_const hc1.measurable))
  have hP₁_meas : MeasurableSet P₁ :=
    hper_meas.inter (measurableSet_le hc1.measurable measurable_const)
  have hvol_P₁ : volume P₁ < ⊤ := lt_of_le_of_lt (measure_mono hP₁_sub_K) hK_compact.measure_lt_top
  have hJ_eq_JU : ∀ w : List (Fin 2), w.length ≤ g.D.k →
      J w =ᵐ[volume.restrict P₁] JU w := fun w hw => by
    have hOU := hU_open.inter reg.isOpen_strip
    have hagree := wordUnique hOU w
      (restrictWord reg.isOpen_strip hOU inter_subset_right (hJ w hw))
      (restrictWord hU_open hOU inter_subset_left (hJU w hw))
    rw [EventuallyEq, ae_restrict_iff' hOU.measurableSet] at hagree
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left ae_strip_pos0,
      ae_restrict_mem hP₁_meas, ae_restrict_of_ae hagree] with y hystrip hyP₁ hall
    exact hall ⟨hKU (hP₁_sub_K hyP₁), hystrip⟩
  have hint_P₁ : IntegrableOn (weightedIntegrand g.D.k g.D.δ reg.distance (pieceJets c f J)) P₁ := by
    have hsum1 : Integrable (fun y => ∑ j ∈ Finset.range (g.D.k + 1), (pieceJets c f J y j) ^ 2)
        (volume.restrict P₁) := by
      refine integrable_finset_sum _ fun m hm => ?_
      have hmle : m ≤ g.D.k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      cases m with
      | zero =>
        have hsq : (fun y => (pieceJets c f J y 0) ^ 2) = fun y => ∑ i, (f y i - c i) ^ 2 := by
          funext y; simp [pieceJets, frameNormSq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hsq]
        refine integrable_finset_sum _ fun i _ => ?_
        have hmem_f : Memℒp (fun y => f y i) 2 (volume.restrict P₁) := by
          have h1 : Memℒp (fun y => JU [] y i) 2 (volume.restrict P₁) :=
            (hJU_mem [] (Nat.zero_le _) i).mono_measure (Measure.restrict_mono (hP₁_sub_K.trans hKU) le_rfl)
          have hae : f =ᵐ[volume.restrict P₁] JU [] :=
            ae_restrict_of_ae_restrict_of_subset (hP₁_sub_K.trans hKU) (hJU [] (Nat.zero_le _))
          exact h1.ae_eq (hae.symm.mono fun y hy => congrFun hy i)
        haveI : IsFiniteMeasure (volume.restrict P₁) := ⟨by simpa using hvol_P₁⟩
        exact memLp_two_integrable_sq (hmem_f.sub (memℒp_const (μ := volume.restrict P₁) (c i)))
      | succ m' =>
        have hsq : (fun y => (pieceJets c f J y (m' + 1)) ^ 2) =
            fun y => ∑ w : Fin (m' + 1) → Fin 2, ∑ i, (J (List.ofFn w) y i) ^ 2 := by
          funext y; simp [pieceJets, covTensorNormSq, frameNormSq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hsq]; refine integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun i _ => ?_
        have h1 : Memℒp (fun y => JU (List.ofFn w) y i) 2 (volume.restrict P₁) :=
          (hJU_mem (List.ofFn w) (by simp; omega) i).mono_measure (Measure.restrict_mono (hP₁_sub_K.trans hKU) le_rfl)
        exact memLp_two_integrable_sq (h1.ae_eq ((hJ_eq_JU (List.ofFn w) (by simp; omega)).symm.mono
          fun y hy => congrFun hy i))
    have hmeas_w : AEStronglyMeasurable (fun y => Real.exp (2 * g.D.δ * reg.distance y))
        (volume.restrict P₁) :=
      (Real.continuous_exp.comp (continuous_const.mul (hc1.sub continuous_const))).aestronglyMeasurable
    refine Integrable.mono' (hsum1.const_mul (Real.exp (4 * g.D.δ)))
      (hsum1.aestronglyMeasurable.mul hmeas_w) ?_
    filter_upwards [ae_restrict_mem hP₁_meas] with y hy
    unfold weightedIntegrand
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.exp_le_exp]
    change 2 * g.D.δ * (y 1 - 0) ≤ 4 * g.D.δ
    have hy2 : y 1 ≤ 2 := hy.2
    nlinarith
  -- Part B: Integrability on `P₂`
  have hP₂_sub_per : P₂ ⊆ (CylinderRegion.positive 1).period := fun y hy => by
    have hy2 : 2 < y 1 := hy.2
    exact ⟨hy.1.1, hy.1.2.1, by linarith⟩
  have hP₂_sub_strip : P₂ ⊆ (CylinderRegion.positive 1).strip := fun y hy => by
    have hy2 : 2 < y 1 := hy.2
    change 1 < y 1; linarith
  choose G₀ hG using fun i => (hs.2.2.1 e i).2
  have hJρ : HasCovJet (CylinderRegion.positive 1).strip 0 g.D.k (s.2.2 e)
      (fun w y i => G₀ i (degree w) y) := endWeakJet_to_hasCovJet hG
  have hG_int : ∀ (i : G.UnitFrame (I := I)) (ab : ℕ × ℕ), ab ∈ chartMultiIndices g.D.k →
      Integrable (fun y => (G₀ i ab y) ^ 2) (volume.restrict P₂) := fun i ab hab => by
    have hlt := (hG i ab hab).2
    have hloc : LocallyIntegrableOn (G₀ i ab) (CylinderRegion.positive 1).strip volume := by
      have hw := (hG i ab hab).1
      unfold chartWeakDerivMulti at hw
      cases hcd : chartDirectionWord ab with
      | nil =>
        have hab0 : ab = (0, 0) := by
          simp [chartDirectionWord, List.append_eq_nil_iff, List.replicate_eq_nil_iff] at hcd
          exact Prod.ext hcd.1 hcd.2
        subst hab0
        have hcont : ContinuousOn (fun y => ρ e y i) (CylinderRegion.positive 1).strip :=
          (continuousOn_pi.mp (hρ e).1) i
        rw [hcd] at hw
        have h1 : (fun y => ρ e y i) =ᵐ[volume.restrict (CylinderRegion.positive 1).strip] (fun y => s.2.2 e y i) :=
          (hρ e).2.1.symm.mono fun y hy => congrFun hy i
        exact locallyIntegrableOn_congr_ae
          (hcont.locallyIntegrableOn (CylinderRegion.positive 1).isOpen_strip.measurableSet) (h1.trans hw)
      | cons d l =>
        rw [hcd] at hw; exact hw.choose_spec.2.2.1
    have hmeas : AEStronglyMeasurable (G₀ i ab) (volume.restrict P₂) :=
      (hloc.aestronglyMeasurable).mono_measure (Measure.restrict_mono hP₂_sub_strip le_rfl)
    have hmem : Memℒp (G₀ i ab) 2 (volume.restrict P₂) := by
      refine ⟨hmeas, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      exact (lintegral_mono_set hP₂_sub_per).trans_lt (by simpa [enorm_eq_nnnorm] using hlt)
    exact memLp_two_integrable_sq hmem
  let χ : PlaneCoord → ℝ := prof (fun t => Real.exp (-g.D.δ * t)) 1
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_prof (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) 1
  have hsub_ae : (fun y => f y - c) =ᵐ[volume.restrict (CylinderRegion.positive 1).strip]
      (fun y i => χ y * s.2.2 e y i) := by
    filter_upwards [(hρ e).2.1, ae_restrict_mem (CylinderRegion.positive 1).isOpen_strip.measurableSet]
      with y hsy hyS
    funext i
    have h1 := hv_end e y hyS
    have h2 : f y - c = Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y := by dsimp only [f, c]; rw [h1]; abel
    simp only [χ, prof, hsy, congrFun h2 i, Pi.smul_apply, smul_eq_mul]
  have hJ_sub : HasCovJet (CylinderRegion.positive 1).strip 0 g.D.k (fun y => f y - c)
      (fun w y => if w = [] then f y - c else J w y) :=
    hasCovJet_sub_const (CylinderRegion.positive 1).isOpen_strip
      (fun w hw => restrictWord reg.isOpen_strip (CylinderRegion.positive 1).isOpen_strip
        (fun y hy => by change 0 < y 1; linarith [show 1 < y 1 from hy]) (hJ w hw)) c
  have h00_mem : (0, 0) ∈ chartMultiIndices g.D.k := degree_mem (w := []) (Nat.zero_le _)
  have hint_P₂ : IntegrableOn (weightedIntegrand g.D.k g.D.δ reg.distance (pieceJets c f J)) P₂ := by
    unfold weightedIntegrand
    have hrew : (fun y => (∑ m ∈ Finset.range (g.D.k + 1), (pieceJets c f J y m) ^ 2) *
        Real.exp (2 * g.D.δ * reg.distance y)) =
        fun y => ∑ m ∈ Finset.range (g.D.k + 1),
          Real.exp (2 * g.D.δ * reg.distance y) * (pieceJets c f J y m) ^ 2 := by
      funext y; rw [mul_comm, Finset.mul_sum]
    rw [IntegrableOn, hrew]
    refine integrable_finset_sum _ fun m hm => ?_
    have hmle : m ≤ g.D.k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    cases m with
    | zero =>
      have hsq : (fun y => Real.exp (2 * g.D.δ * reg.distance y) * (pieceJets c f J y 0) ^ 2) =
          fun y => ∑ i, Real.exp (2 * g.D.δ * reg.distance y) * (f y i - c i) ^ 2 := by
        funext y
        simp [pieceJets, frameNormSq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.mul_sum]
      rw [hsq]
      refine integrable_finset_sum _ fun i _ => ?_
      have hae : (fun y => Real.exp (2 * g.D.δ * reg.distance y) * (f y i - c i) ^ 2) =ᵐ[volume.restrict P₂]
          (fun y => Real.exp (2 * g.D.δ) * (G₀ i (0, 0) y) ^ 2) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hP₂_sub_strip hsub_ae,
          ae_restrict_of_ae_restrict_of_subset hP₂_sub_strip (hG i (0, 0) h00_mem).1]
          with y hy1 hy2
        have h1 : f y i - c i = Real.exp (-g.D.δ * (y 1 - 1)) * G₀ i (0, 0) y := by
          have := congrFun hy1 i; simp only [χ, prof, one_mul, Pi.sub_apply] at this
          rw [this, hy2]
        rw [h1]
        change Real.exp (2 * g.D.δ * (y 1 - 0)) * (Real.exp (-g.D.δ * (y 1 - 1)) * G₀ i (0, 0) y) ^ 2 = _
        rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; congr 1; ring
      exact ((hG_int i (0, 0) h00_mem).const_mul (Real.exp (2 * g.D.δ))).congr hae.symm
    | succ m' =>
      have hsq : (fun y => Real.exp (2 * g.D.δ * reg.distance y) * (pieceJets c f J y (m' + 1)) ^ 2) =
          fun y => ∑ w : Fin (m' + 1) → Fin 2, ∑ i,
            Real.exp (2 * g.D.δ * reg.distance y) * (J (List.ofFn w) y i) ^ 2 := by
        funext y
        simp [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.mul_sum]
      rw [hsq]
      refine integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun i _ => ?_
      let wl : List (Fin 2) := List.ofFn w
      have hwl_len : wl.length = m' + 1 := by simp [wl]
      have hwl_le : wl.length ≤ g.D.k := by omega
      have hleib : chartWeakCovWord (CylinderRegion.positive 1).strip 0 wl
          (fun y i => χ y * s.2.2 e y i) (leibR wl.reverse χ (fun u y i => G₀ i (degree u) y)) := by
        have h1 := leib_jet (CylinderRegion.positive 1).isOpen_strip
          (CylinderRegion.positive 1).isOpen_strip wl.reverse χ (s.2.2 e)
          (fun u y i => G₀ i (degree u) y) hχ_sm inter_subset_right
          (fun u hu => hJρ u (le_trans hu (by rw [List.length_reverse]; exact hwl_le)))
        simpa [List.reverse_reverse] using h1
      have hJw : chartWeakCovWord (CylinderRegion.positive 1).strip 0 wl
          (fun y => f y - c) (J wl) := by
        simpa [show wl ≠ [] by simp [wl]] using hJ_sub wl hwl_le
      have hJ_eq : J wl =ᵐ[volume.restrict (CylinderRegion.positive 1).strip]
          leibR wl.reverse χ (fun u y i => G₀ i (degree u) y) :=
        wordUnique (CylinderRegion.positive 1).isOpen_strip wl hJw
          (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.word_congr wl hleib
            hsub_ae.symm EventuallyEq.rfl)
      have hdom : Integrable (fun y =>
          ((1 + g.D.δ) ^ (m' + 1)) ^ 2 * Real.exp (2 * g.D.δ) *
            ((chartMultiIndices g.D.k).card : ℝ) *
            ∑ ab ∈ chartMultiIndices g.D.k, (G₀ i ab y) ^ 2) (volume.restrict P₂) :=
        (integrable_finset_sum _ fun ab hab => hG_int i ab hab).const_mul _
      have hmeas_J : AEStronglyMeasurable
          (fun y => Real.exp (2 * g.D.δ * reg.distance y) * (J wl y i) ^ 2) (volume.restrict P₂) := by
        have hJ_meas : AEStronglyMeasurable (fun y => J wl y i) (volume.restrict P₂) := by
          have hloc : LocallyIntegrableOn (fun y => J wl y i) (CylinderRegion.positive 1).strip volume := by
            have hw := restrictWord reg.isOpen_strip (CylinderRegion.positive 1).isOpen_strip
              (fun y hy => by change 0 < y 1; linarith [show 1 < y 1 from hy]) (hJ wl hwl_le)
            cases hwl_eq : wl with
            | nil => simp [wl] at hwl_eq
            | cons d l =>
              rw [hwl_eq] at hw
              exact (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.derive_iff.mp
                hw.choose_spec.2 i).2.1
          exact hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hP₂_sub_strip le_rfl)
        have hw_meas : AEStronglyMeasurable (fun y => Real.exp (2 * g.D.δ * reg.distance y))
            (volume.restrict P₂) :=
          (Real.continuous_exp.comp (continuous_const.mul (hc1.sub continuous_const))).aestronglyMeasurable
        exact hw_meas.mul (hJ_meas.pow 2)
      refine Integrable.mono' hdom hmeas_J ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hP₂_sub_strip hJ_eq] with y hy
      rw [congrFun hy i, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      let B : ℝ := ∑ ab ∈ chartMultiIndices g.D.k, |G₀ i ab y|
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hb := leibR_prof_exp_bound g.D.δ hδ_pos.le wl.reverse 1
        (fun u y i => G₀ i (degree u) y) y i B hB0 fun u hu =>
          Finset.single_le_sum (f := fun ab => |G₀ i ab y|) (fun _ _ => abs_nonneg _)
            (degree_mem (k := g.D.k) (le_trans hu (by rw [List.length_reverse]; exact hwl_le)))
      simp only [abs_one, one_mul, List.length_reverse, hwl_len] at hb
      have hsq_le : (leibR wl.reverse χ (fun u y i => G₀ i (degree u) y) y i) ^ 2 ≤
          ((1 + g.D.δ) ^ (m' + 1) * Real.exp (-g.D.δ * (y 1 - 1)) * B) ^ 2 := by
        rw [← sq_abs (leibR wl.reverse χ _ y i)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hcs : B ^ 2 ≤ ((chartMultiIndices g.D.k).card : ℝ) * ∑ ab ∈ chartMultiIndices g.D.k, (G₀ i ab y) ^ 2 := by
        simpa [B, sq_abs] using sq_sum_le_card_mul_sum_sq (s := chartMultiIndices g.D.k) (f := fun ab => |G₀ i ab y|)
      have hexp_eq : Real.exp (2 * g.D.δ * (y 1 - 0)) * (Real.exp (-g.D.δ * (y 1 - 1))) ^ 2 = Real.exp (2 * g.D.δ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      calc Real.exp (2 * g.D.δ * reg.distance y) * (leibR wl.reverse χ (fun u y i => G₀ i (degree u) y) y i) ^ 2
          ≤ Real.exp (2 * g.D.δ * (y 1 - 0)) * ((1 + g.D.δ) ^ (m' + 1) * Real.exp (-g.D.δ * (y 1 - 1)) * B) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le
        _ = ((1 + g.D.δ) ^ (m' + 1)) ^ 2 * (Real.exp (2 * g.D.δ * (y 1 - 0)) * (Real.exp (-g.D.δ * (y 1 - 1))) ^ 2) * B ^ 2 := by ring
        _ = ((1 + g.D.δ) ^ (m' + 1)) ^ 2 * Real.exp (2 * g.D.δ) * B ^ 2 := by rw [hexp_eq]
        _ ≤ ((1 + g.D.δ) ^ (m' + 1)) ^ 2 * Real.exp (2 * g.D.δ) * (((chartMultiIndices g.D.k).card : ℝ) * ∑ ab ∈ chartMultiIndices g.D.k, (G₀ i ab y) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
  have hfin : weightedFinite (volume.restrict reg.period) g.D.k g.D.δ reg.distance (pieceJets c f J) := by
    rw [weightedFinite, ← IntegrableOn, hP_union]; exact hint_P₁.union hint_P₂
  exact ⟨_, hcont_strip, hper, hconst, J, hJ, hfin, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
