import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Period
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Disk

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero ae_strip_translate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (deriv_congr)
variable {r : CylinderRegion} {δ : ℝ}

lemma liftEstimate (r : CylinderRegion) (hδ : 0 < δ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set PlaneCoord, MeasurableSet K → K ⊆ r.strip →
      (∀ x ∈ K, |x 0| ≤ R) → ∀ (v : PeriodH ι k r) (w : List (Fin 2)) (i : ι),
      Memℒp (fun x => lifted r δ v w x i) 2 (volume.restrict K) ∧
      (eLpNorm (fun x => lifted r δ v w x i) 2 (volume.restrict K)).toReal ≤ C * ‖v‖ := by
  obtain ⟨M,hM⟩ := redBound r R
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun K hm hs hR v w i => ?_⟩
  let u := fun x => unweight r δ v w x i
  let g := fun x => lifted r δ v w x i
  let μ := volume.restrict r.period
  let ν := volume.restrict K
  have hsq : ∀ (μ : Measure PlaneCoord) (g : PlaneCoord → ℝ),
      ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ = eLpNorm g 2 μ ^ (2 : ℝ) := by
    intro μ g
    have h := lintegral_nnnorm_rpow_eq μ (show IsSobolevExponent 2 from ⟨by norm_num,by norm_num⟩) g
    simpa only [ENNReal.toReal_ofNat] using h
  have hu : eLpNorm u 2 μ ≤ eLpNorm v 2 μ := by
    apply eLpNorm_mono_ae
    exact (ae_restrict_iff' (periodMeas r)).mpr (ae_of_all _ fun _ hx => unweightBound hδ v w i hx)
  have hle : eLpNorm g 2 ν ^ (2 : ℝ) ≤ M * eLpNorm v 2 μ ^ (2 : ℝ) := by
    rw [← hsq]
    exact (hM K hm hs hR (fun z => (‖u z‖₊ : ℝ≥0∞) ^ (2 : ℝ))).trans
      (mul_le_mul' le_rfl (by rw [hsq]; exact ENNReal.rpow_le_rpow hu (by norm_num)))
  have hv := (Lp.memℒp v).2
  have hf := ENNReal.mul_lt_top (ENNReal.natCast_lt_top M)
    (ENNReal.rpow_lt_top_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) hv.ne)
  have hg : eLpNorm g 2 ν < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 2)).mp (hle.trans_lt hf)
  refine ⟨⟨((unweightSm (δ := δ) v w i).comp_measurable measurable_redPeriod).aestronglyMeasurable,
    hg⟩, ?_⟩
  have he := ENNReal.toReal_mono hf.ne hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at he
  norm_num at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Lp.norm_def]
  exact he

lemma liftCompact (hδ : 0 < δ) (v : PeriodH ι k r) (K : Set PlaneCoord)
    (hc : IsCompact K) (hs : K ⊆ r.strip) (w : List (Fin 2)) (i : ι) :
    Memℒp (fun x => lifted r δ v w x i) 2 (volume.restrict K) := by
  have ht := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  obtain ⟨R,hR⟩ := (hc.image ht.norm).bddAbove
  obtain ⟨C,_,hC⟩ := liftEstimate (ι := ι) (k := k) r hδ R
  exact (hC K hc.isClosed.measurableSet hs (fun x hx => hR ⟨x,hx,rfl⟩) v w i).1

lemma liftStep (ho : IsOpen U) {v : PeriodH ι k r}
    (hs : U ⊆ r.strip) (p : IsPeriodicIn r f) (h : Rep r.strip δ r.distance f v)
    (e : Fin 2) (w : List (Fin 2)) (hw : w.length < k) (i : ι) :
    chartWeakDeriv U (planeDir e) (fun x => lifted r δ v w x i)
      (fun x => lifted r δ v (e :: w) x i) := by
  obtain ⟨G,hG,he⟩ := h
  have hG' : HasCovJet U 0 k f G :=
    fun a ha => restrictWord r.isOpen_strip ho hs (hG a ha)
  exact deriv_congr (stepJet ho hG' e w hw i)
    (ae_restrict_of_ae_restrict_of_subset hs ((liftedAE p hG he hw.le).symm.fun_comp (fun u => u i)))
    (ae_restrict_of_ae_restrict_of_subset hs
      ((liftedAE p hG he (w := e :: w) hw).symm.fun_comp (fun u => u i)))

lemma liftSub (v u : PeriodH ι k r) (w : List (Fin 2)) (i : ι)
    {K : Set PlaneCoord} (hs : K ⊆ r.strip) :
    (fun x => lifted r δ v w x i - lifted r δ u w x i) =ᵐ[volume.restrict K]
      fun x => lifted r δ (v-u) w x i := by
  refine ae_restrict_of_ae_restrict_of_subset hs ?_
  filter_upwards [lift_period_ae (Lp.coeFn_sub v u)] with y hy
  change _ * readCLM k w i (v (redPeriod y)) - _ * readCLM k w i (u (redPeriod y)) =
    _ * readCLM k w i ((v-u) (redPeriod y))
  rw [hy, Pi.sub_apply,map_sub,mul_sub]

lemma liftConv (hδ : 0 < δ) {u : ℕ → PeriodH ι k r} {v : PeriodH ι k r}
    (h : Tendsto u atTop (𝓝 v)) (w : List (Fin 2)) (i : ι) (K : Set PlaneCoord)
    (hc : IsCompact K) (hs : K ⊆ r.strip) :
    Tendsto (fun n => eLpNorm ((fun x => lifted r δ (u n) w x i) -
      fun x => lifted r δ v w x i) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have ht := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  obtain ⟨R,hR⟩ := (hc.image ht.norm).bddAbove
  obtain ⟨C,hC,hb⟩ := liftEstimate (ι := ι) (k := k) r hδ R
  have he := hb K hc.isClosed.measurableSet hs (fun x hx => hR ⟨x,hx,rfl⟩)
  have h0 : Tendsto (fun n => ENNReal.ofReal (C * ‖u n - v‖)) atTop (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (C * ‖v - v‖)).comp
      ((h.sub tendsto_const_nhds).norm.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le _)
    (fun n => ?_)
  refine (eLpNorm_congr_ae (p := 2) (liftSub (δ := δ) (u n) v w i hs)).le.trans ?_
  obtain ⟨hg,hle⟩ := he (u n-v) w i
  exact (ENNReal.ofReal_toReal hg.2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hle)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
