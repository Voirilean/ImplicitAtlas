import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyLocal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Words
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Assemble
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic

/-!
# Disk and Finite-Neck Piece Energies

Constructs `diskEnergy` for every core disk and `OpenPiece` for every finite neck (`p.1 j ≠ 0`)
of the reconstructed field `v` from `Field.lean`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (isChartSobolevVec_restrict)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
  (ordered_iff glueOrdered wordUnique restrictWord)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
  (viewed LocalChanges diskEnergy)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits (neckField_periodic)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-! ### 1. Compactness and locality helpers -/

lemma open_cover_of_compact_local {ι : Type} [Fintype ι] {k : ℕ}
    {K : Set PlaneCoord} (hK : IsCompact K) {f : PlaneCoord → ι → ℝ}
    (hloc : ∀ z ∈ K, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧
      ContinuousOn f W ∧ IsChartSobolevVec W k 2 f) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ K ⊆ U ∧ ContinuousOn f U ∧ IsChartSobolevVec U k 2 f := by
  classical
  choose W hW hzW hfc hfs using fun z : K => hloc z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => W z) hW
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hzW ⟨x, hx⟩⟩
  let U : Set PlaneCoord := ⋃ a : t, W a.1
  have hU_open : IsOpen U := isOpen_iUnion fun a => hW a.1
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨a, ha_t, hxa⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨a, ha_t⟩, hxa⟩
  have hUc : ContinuousOn f U := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact ((hfc a.1 x hxa).continuousAt ((hW a.1).mem_nhds hxa)).continuousWithinAt
  have hUs : IsChartSobolevVec U k 2 f := fun i =>
    (finiteCover (↥t) U hU_open (fun a => W a.1) (fun a => hW a.1) Subset.rfl k 2
      ⟨by norm_num, by norm_num⟩ (fun _ x => f x i) (fun a => hfs a.1 i)
      (fun x => f x i) (fun _ => EventuallyEq.rfl)).1
  exact ⟨U, hU_open, hKU, hUc, hUs⟩

lemma isChartSobolevLocVec_of_local {ι : Type} [Fintype ι] {k : ℕ}
    {U : Set PlaneCoord} {f : PlaneCoord → ι → ℝ}
    (hloc : ∀ z ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧
      ContinuousOn f W ∧ IsChartSobolevVec W k 2 f) :
    ContinuousOn f U ∧ IsChartSobolevLocVec U k 2 f := by
  refine ⟨fun z hz => ?_, fun i V hV hrc => ?_⟩
  · obtain ⟨W, hW, hzW, hfc, _⟩ := hloc z hz
    exact ((hfc z hzW).continuousAt (hW.mem_nhds hzW)).continuousWithinAt
  · obtain ⟨O, _, hKO, _, hOs⟩ :=
      open_cover_of_compact_local hrc.1 fun z hz => hloc z (hrc.2 hz)
    exact isChartSobolevVec_restrict O V hV (subset_closure.trans hKO) k 2 hOs i

lemma memLp_two_integrable_sq {μ : Measure PlaneCoord} {u : PlaneCoord → ℝ}
    (hu : Memℒp u 2 μ) : Integrable (fun x => (u x) ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using hu.integrable_sq

lemma ae_strip_finite {a b : ℝ} (hab : a < b) :
    ∀ᵐ y ∂(volume.restrict (CylinderRegion.finite a b).period),
      y ∈ (CylinderRegion.finite a b).strip := by
  let r := CylinderRegion.finite a b
  have hsub : r.period \ r.strip ⊆ {y : PlaneCoord | y 1 = a} ∪ {y : PlaneCoord | y 1 = b} := by
    intro y ⟨hy1, hy2⟩
    have hlo : a ≤ y 1 := hy1.2.2.1
    have hhi : y 1 ≤ b := hy1.2.2.2
    by_cases ha : y 1 = a
    · exact Or.inl ha
    · right
      by_contra hb
      exact hy2 ⟨lt_of_le_of_ne hlo (Ne.symm ha), lt_of_le_of_ne hhi hb⟩
  have hzero : volume ({y : PlaneCoord | y 1 = a} ∪ {y : PlaneCoord | y 1 = b}) = 0 := by
    have hline : ∀ c : ℝ, volume {y : PlaneCoord | y 1 = c} = 0 := fun c => by
      have heq : {y : PlaneCoord | y 1 = c} =
          (EuclideanSpace.measurableEquiv (Fin 2)) ⁻¹' {v : Fin 2 → ℝ | v 1 = c} := by
        ext y; simp [EuclideanSpace.measurableEquiv]
      rw [heq, (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).measure_preimage_emb
        (EuclideanSpace.measurableEquiv (Fin 2)).measurableEmbedding]
      refine measure_mono_null (fun v (hv : v 1 = c) => ?_)
        (MeasureTheory.Measure.addHaar_affineSubspace volume
          (AffineSubspace.mk' (fun i : Fin 2 => if i = 1 then c else 0)
            (Submodule.span ℝ {Pi.single 0 1})) (by
            intro htop
            have : (fun i : Fin 2 => if i = 1 then c + 1 else 0) ∈
                AffineSubspace.mk' (fun i : Fin 2 => if i = 1 then c else 0)
                  (Submodule.span ℝ {Pi.single 0 1}) := by rw [htop]; trivial
            rw [AffineSubspace.mem_mk'_iff_vsub_mem, Submodule.mem_span_singleton] at this
            rcases this with ⟨t, ht⟩
            have h1 := congrFun ht 1
            simp at h1))
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'_iff_vsub_mem, Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [hv]
    exact measure_union_null (hline a) (hline b)
  rw [ae_restrict_iff' (by
    change MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ a ≤ y 1 ∧ y 1 ≤ b}
    have hc0 : Continuous (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact (measurableSet_le measurable_const hc0.measurable).inter
      ((measurableSet_lt hc0.measurable measurable_const).inter
        ((measurableSet_le measurable_const hc1.measurable).inter
          (measurableSet_le hc1.measurable measurable_const))))]
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hsub hzero)] with y hy hper
  by_contra hns
  exact hy ⟨hper, hns⟩

/-! ### 2. Core disk energy -/

variable {I : Context} {g : G I} {p : g.D.P}

lemma diskEnergy_reconstructed (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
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
    (hc : LocalChanges g p) (l : Fin g.c.m) :
    ∃ r : ℝ, diskEnergy g p l v r := by
  have hK_sub : closedBall (0 : PlaneCoord) 1 ⊆ buffer g p (.inl l) := by
    intro z hz
    change dist z 0 < 2
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by norm_num)
  obtain ⟨U, _, hKU, hUc, hUs⟩ := open_cover_of_compact_local (isCompact_closedBall (0 : PlaneCoord) 1)
    fun z hz => viewed_buffer_local_sobolev hg hp hs hρ hcore hv_end hc (.inl l) (hK_sub hz)
  have hd_sub : disk 1 ⊆ U := ball_subset_closedBall.trans hKU
  have hcont : ContinuousOn (g.coreField p v l) (disk 1) := hUc.mono hd_sub
  have hsob : IsChartSobolevVec (disk 1) g.D.k 2 (g.coreField p v l) :=
    isChartSobolevVec_restrict U (disk 1) Metric.isOpen_ball hd_sub g.D.k 2 hUs
  obtain ⟨J, hJ, hmem⟩ := (ordered_iff Metric.isOpen_ball).mpr hsob
  have hfin : weightedFinite (volume.restrict (disk 1)) g.D.k 0 (fun _ => 0)
      (pieceJets 0 (g.coreField p v l) J) := by
    unfold weightedFinite
    simp only [mul_zero, Real.exp_zero, mul_one]
    refine integrable_finset_sum _ fun j hj => ?_
    have hjle : j ≤ g.D.k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have hsq : (fun x => (pieceJets (0 : I.R) (g.coreField p v l) J x 0) ^ 2) =
          fun x => ∑ i, (g.coreField p v l x i) ^ 2 := by
        funext x; simp [pieceJets, frameNormSq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hsq]
      refine integrable_finset_sum _ fun i _ => ?_
      have hae : (fun x => (g.coreField p v l x i) ^ 2) =ᵐ[volume.restrict (disk 1)]
          fun x => (J [] x i) ^ 2 :=
        (hJ [] (Nat.zero_le _)).mono fun x hx => by dsimp only; rw [congrFun hx i]
      exact (memLp_two_integrable_sq (hmem [] (Nat.zero_le _) i)).congr hae.symm
    | succ m =>
      have hsq : (fun x => (pieceJets (0 : I.R) (g.coreField p v l) J x (m + 1)) ^ 2) =
          fun x => ∑ w : Fin (m + 1) → Fin 2, ∑ i, (J (List.ofFn w) x i) ^ 2 := by
        funext x
        simp [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hsq]
      refine integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun i _ => ?_
      exact memLp_two_integrable_sq (hmem (List.ofFn w) (by simp; omega) i)
  exact ⟨_, rfl, hcont, J, hJ, hfin, rfl⟩

/-! ### 3. Finite neck piece energy -/

lemma finiteNeck_openPiece (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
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
    (hc : LocalChanges g p) (j : Fin g.D.N) (hj : p.1 j ≠ 0) :
    ∃ c r, OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))
      (g.neckField p v j true) c r := by
  let S := length (p.1 j)
  have hS : 0 < S := lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 hj)
  let reg := (PieceKind.bubbleNeck S).region
  let f := g.neckField p v j true
  have hbuf_strip : reg.strip ⊆ buffer g p (.inr (j, true)) := fun y hy =>
    ⟨hy.1.le, Or.inr hy.2.le⟩
  obtain ⟨hcont_strip, hloc_strip⟩ := isChartSobolevLocVec_of_local fun z hz =>
    viewed_buffer_local_sobolev hg hp hs hρ hcore hv_end hc (.inr (j, true)) (hbuf_strip hz)
  obtain ⟨J, hJ⟩ := glueOrdered reg.isOpen_strip hloc_strip
  have hper : IsPeriodicIn reg f :=
    (ae_restrict_mem reg.isOpen_strip.measurableSet).mono fun y hy =>
      neckField_periodic hg hp v j true ⟨by linarith [hy.1], Or.inr (by linarith [hy.2])⟩
  let K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S}
  have hK_compact : IsCompact K := by
    have heq : K = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Set.Icc 0 1 else Set.Icc 0 (6 * S)) := by
      ext y; simp [K, Fin.forall_fin_two, EuclideanSpace.equiv]; tauto
    rw [heq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hK_buf : K ⊆ buffer g p (.inr (j, true)) := fun y hy => ⟨hy.2.2.1, Or.inr hy.2.2.2⟩
  obtain ⟨U, hU_open, hKU, _, hUs⟩ := open_cover_of_compact_local hK_compact fun z hz =>
    viewed_buffer_local_sobolev hg hp hs hρ hcore hv_end hc (.inr (j, true)) (hK_buf hz)
  obtain ⟨JU, hJU, hJU_mem⟩ := (ordered_iff hU_open).mpr hUs
  have hper_sub_K : reg.period ⊆ K := fun y hy => ⟨hy.1, hy.2.1.le, hy.2.2.1, hy.2.2.2⟩
  have hvol_per : volume reg.period < ⊤ := lt_of_le_of_lt (measure_mono hper_sub_K) hK_compact.measure_lt_top
  have hJ_eq_JU : ∀ w : List (Fin 2), w.length ≤ g.D.k →
      J w =ᵐ[volume.restrict reg.period] JU w := fun w hw => by
    have hOU := hU_open.inter reg.isOpen_strip
    have hagree := wordUnique hOU w
      (restrictWord reg.isOpen_strip hOU inter_subset_right (hJ w hw))
      (restrictWord hU_open hOU inter_subset_left (hJU w hw))
    rw [EventuallyEq, ae_restrict_iff' hOU.measurableSet] at hagree
    filter_upwards [ae_strip_finite (by linarith : (0 : ℝ) < 6 * S),
      ae_restrict_mem (by
        change MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 6 * S}
        have hc0 : Continuous (fun y : PlaneCoord => y 0) :=
          (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        have hc1 : Continuous (fun y : PlaneCoord => y 1) :=
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        exact (measurableSet_le measurable_const hc0.measurable).inter
          ((measurableSet_lt hc0.measurable measurable_const).inter
            ((measurableSet_le measurable_const hc1.measurable).inter
              (measurableSet_le hc1.measurable measurable_const)))),
      ae_restrict_of_ae hagree] with y hystrip hyper hall
    exact hall ⟨hKU (hper_sub_K hyper), hystrip⟩
  let c : I.R := ∫ t in Set.Ioc (0 : ℝ) 1, f !₂[t, 3 * S]
  have hslice_int : IntegrableOn (fun t : ℝ => f !₂[t, 3 * S]) (Set.Ioc 0 1) := by
    have hmap : Continuous (fun t : ℝ => (!₂[t, 3 * S] : PlaneCoord)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
    have hcont_Icc : ContinuousOn (fun t : ℝ => f !₂[t, 3 * S]) (Set.Icc 0 1) :=
      hcont_strip.comp hmap.continuousOn fun t _ => ⟨by simp; linarith, by simp; linarith⟩
    exact hcont_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hδ : 0 ≤ g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1.le
  have hfin : weightedFinite (volume.restrict reg.period) g.D.k g.D.δ reg.distance (pieceJets c f J) := by
    unfold weightedFinite
    have hsum_int : Integrable (fun y => ∑ j ∈ Finset.range (g.D.k + 1), (pieceJets c f J y j) ^ 2)
        (volume.restrict reg.period) := by
      refine integrable_finset_sum _ fun m hm => ?_
      have hmle : m ≤ g.D.k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      cases m with
      | zero =>
        have hsq : (fun y => (pieceJets c f J y 0) ^ 2) = fun y => ∑ i, (f y i - c i) ^ 2 := by
          funext y; simp [pieceJets, frameNormSq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hsq]
        refine integrable_finset_sum _ fun i _ => ?_
        have hmem_f : Memℒp (fun y => f y i) 2 (volume.restrict reg.period) := by
          have h1 : Memℒp (fun y => JU [] y i) 2 (volume.restrict reg.period) :=
            (hJU_mem [] (Nat.zero_le _) i).mono_measure (Measure.restrict_mono (hper_sub_K.trans hKU) le_rfl)
          have hae : f =ᵐ[volume.restrict reg.period] JU [] :=
            ae_restrict_of_ae_restrict_of_subset (hper_sub_K.trans hKU) (hJU [] (Nat.zero_le _))
          exact h1.ae_eq (hae.symm.mono fun y hy => congrFun hy i)
        have hmem_c : Memℒp (fun _ : PlaneCoord => c i) 2 (volume.restrict reg.period) := by
          haveI : IsFiniteMeasure (volume.restrict reg.period) := ⟨by simpa using hvol_per⟩
          exact memℒp_const (c i)
        exact memLp_two_integrable_sq (hmem_f.sub hmem_c)
      | succ m' =>
        have hsq : (fun y => (pieceJets c f J y (m' + 1)) ^ 2) =
            fun y => ∑ w : Fin (m' + 1) → Fin 2, ∑ i, (J (List.ofFn w) y i) ^ 2 := by
          funext y
          simp [pieceJets, covTensorNormSq, frameNormSq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hsq]
        refine integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun i _ => ?_
        have h1 : Memℒp (fun y => JU (List.ofFn w) y i) 2 (volume.restrict reg.period) :=
          (hJU_mem (List.ofFn w) (by simp; omega) i).mono_measure
            (Measure.restrict_mono (hper_sub_K.trans hKU) le_rfl)
        exact memLp_two_integrable_sq (h1.ae_eq ((hJ_eq_JU (List.ofFn w) (by simp; omega)).symm.mono
          fun y hy => congrFun hy i))
    have hmeas_w : AEStronglyMeasurable (fun y => Real.exp (2 * g.D.δ * reg.distance y))
        (volume.restrict reg.period) := by
      have hc1 : Continuous (fun y : PlaneCoord => y 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      have hd_cont : Continuous reg.distance :=
        (hc1.sub continuous_const).min (continuous_const.sub hc1)
      exact (Real.continuous_exp.comp (continuous_const.mul hd_cont)).aestronglyMeasurable
    refine Integrable.mono' (hsum_int.const_mul (Real.exp (6 * g.D.δ * S)))
      (hsum_int.aestronglyMeasurable.mul hmeas_w) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.exp_le_exp]
    have hmin : reg.distance y ≤ 3 * S := by
      change min (y 1 - 0) (6 * S - y 1) ≤ 3 * S
      by_cases h : y 1 ≤ 3 * S
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    nlinarith
  exact ⟨c, _, hcont_strip, hper, ⟨hS, hslice_int, rfl⟩, J, hJ, hfin, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
