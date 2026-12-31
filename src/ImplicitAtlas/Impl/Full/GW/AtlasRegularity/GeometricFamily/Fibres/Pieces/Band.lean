import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.CylGraph
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Translate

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

open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero ae_periodic_int)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (aeInvariant)

variable {r : CylinderRegion} {δ : ℝ}

lemma coordDist (x y : PlaneCoord) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact projectionBound (x-y) i

lemma ballBound (r : CylinderRegion) (hδ : 0 < δ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : PlaneCoord, |x 0| ≤ 1 → Metric.ball x R ⊆ r.strip →
      ∀ (v : cylGraph ι k r δ) (i : ι),
        IsChartSobolev (Metric.ball x R) k 2 (fun y => cylFn v y i) ∧
        chartSobolevNorm (Metric.ball x R) k 2 (fun y => cylFn v y i) ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hb⟩ := liftEstimate (ι := ι) (k := k) r hδ (R+1)
  refine ⟨(chartMultiIndices k).card * C, by positivity, fun x hx hs v i => ?_⟩
  let W := Metric.ball x R
  have ho : IsOpen W := Metric.isOpen_ball
  have hR : ∀ y ∈ W, |y 0| ≤ R+1 := by
    intro y hy
    have hh := (coordDist y x 0).trans_lt (Metric.mem_ball.mp hy)
    exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_lt.mp hh).1,(abs_lt.mp hh).2]))
  have h := hb W ho.measurableSet hs hR v.val
  have hj : HasCovJet W 0 k (cylFn v) (lifted r δ v.val) :=
    fun w hw => restrictWord r.isOpen_strip ho hs
      (liftJetOfRep (cylSpec v).2.1 (cylSpec v).2.2 w hw)
  have hc := canonicalJet hj i (fun w _ => (h w i).1)
  refine ⟨⟨_,hc⟩,?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae W ho k 2 _ _ hc]
  apply (jetNormBounds W ho k 2 ⟨by norm_num, by norm_num⟩ _
    (fun ab hab => (hc ab hab).2)).2.trans
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun ab _ => (h (canonicalWord ab) i).2

lemma bandBound (r : CylinderRegion) (hk : 2 ≤ k) (hδ : 0 < δ) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : PlaneCoord, |x 0| ≤ 1 → Metric.ball x R ⊆ r.strip →
      ∀ v : cylGraph ι k r δ, ‖cylFn v x‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hb⟩ := ballBound (ι := ι) (k := k) r hδ R
  have hk' : ChartSobolevPointwiseCondition k 0 2 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [ChartSobolevPointwiseCondition, Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
    linarith
  let B := Metric.ball (0 : PlaneCoord) R
  have ho : IsOpen B := Metric.isOpen_ball
  have h0 : (0 : PlaneCoord) ∈ B := Metric.mem_ball_self hr
  obtain ⟨W,hw,hz,hcl,hcmp⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (0 : PlaneCoord))) ho (singleton_subset_iff.mpr h0)
  have hp : IsSobolevExponent 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨D,hD,hest⟩ := interiorChartEstimate B ho k 0 2 hp hk' W hw ⟨hcmp,hcl⟩
  refine ⟨D*C,by positivity,fun x hx hs v => ?_⟩
  rw [mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨hF,hn⟩ := hb x hx hs v i
  have hh := chartSobolev_translate Metric.isOpen_ball x hF
  have heq : (fun y => y+x) ⁻¹' Metric.ball x R = B := by
    ext y
    simp [B,Metric.mem_ball,dist_eq_norm]
  rw [heq] at hh
  have ht : ContinuousOn (fun y => cylFn v (y+x) i) B :=
    ((continuous_apply i).comp_continuousOn (cylSpec v).1).comp
      (continuous_id.add continuous_const).continuousOn
      (fun y hy => hs (show y+x ∈ Metric.ball x R from
        (show y ∈ (fun z => z+x) ⁻¹' Metric.ball x R by rwa [heq])))
  have hh0 := (hest _ hh.1 (by simpa using ht) 0 (subset_closure (hz (mem_singleton _)))).1
  simp only [zero_add] at hh0
  refine hh0.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hn) hD.le)
  exact ENNReal.toReal_mono (aeInvariant _ Metric.isOpen_ball k 2 hp _ _
    EventuallyEq.rfl hF).2.1 hh.2

lemma cylPeriodic (v : cylGraph ι k r δ) {x : PlaneCoord} (hx : x ∈ r.strip) :
    cylFn v (redPeriod x) = cylFn v x := by
  let n := -⌊x 0⌋
  have hh : (fun y => cylFn v (y + (n : ℝ) • planeDir 0)) =ᵐ[volume.restrict r.strip]
      cylFn v := by
    have h : ∀ᵐ y ∂volume.restrict r.strip, ∀ i,
        cylFn v (y + (n : ℝ) • planeDir 0) i = cylFn v y i :=
      ae_all_iff.mpr fun i => ae_periodic_int (f := fun y => cylFn v y i)
        ((cylSpec v).2.1.mono fun y hy => congrFun hy i) n
    filter_upwards [h] with y hy using funext hy
  have hc : ContinuousOn (fun y => cylFn v (y + (n : ℝ) • planeDir 0)) r.strip :=
    (cylSpec v).1.comp (continuous_id.add continuous_const).continuousOn
      (fun y hy => (strip_add_dir_zero r y _).mpr hy)
  have he := Measure.eqOn_open_of_ae_eq hh r.isOpen_strip hc (cylSpec v).1 hx
  simpa [n,redPeriod_eq_add] using he

lemma cylEvalBound (r : CylinderRegion) (hk : 2 ≤ k) (hδ : 0 < δ)
    {x : PlaneCoord} (hx : x ∈ r.strip) :
    ∃ C : ℝ, ∀ v : cylGraph ι k r δ, ‖cylFn v x‖ ≤ C * ‖v‖ := by
  obtain ⟨R,hr,hs⟩ := Metric.isOpen_iff.mp r.isOpen_strip _ (redStrip hx)
  obtain ⟨C,_,hb⟩ := bandBound (ι := ι) r hk hδ hr
  have h0 : |redPeriod x 0| ≤ 1 := by
    rw [redPeriod_zero,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact ⟨C,fun v => by rw [← cylPeriodic v hx]; exact hb _ h0 hs v⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
