import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyEndUtil
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Sources
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Bubble-End Tail Bound & Strip A.E. Helper

Proves the uniform tail bound `endRem_bounded_tail` for the continuous end remainder `ρ e`
and the measure-zero boundary lemma `ae_strip_pos0`.
-/
noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (end_ball)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

/-! ### 1. Uniform tail bound on `ρ e` for `2 ≤ y 1` -/

lemma endRem_bounded_tail (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e ∧
      ∀ (m : ℤ) (y : PlaneCoord),
        y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
        ρ e (y + (m : ℝ) • planeDir 0) = ρ e y)
    (e : NodeEnd g p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : PlaneCoord, 2 ≤ y 1 → ‖ρ e y‖ ≤ B := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hk2 : 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  let x₀ : PlaneCoord := !₂[1 / 2, 5 / 2]
  have hcb : closedBall x₀ 1 ⊆ (D.endData e).region.strip := by
    intro y hy
    change 1 < y 1
    have h1 : |y 1 - 5 / 2| ≤ 1 := by
      have hd : dist y x₀ ≤ 1 := mem_closedBall.mp hy
      have hproj : |y 1 - x₀ 1| ≤ dist y x₀ := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        calc |y 1 - x₀ 1| = Real.sqrt ((y 1 - x₀ 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (dist (y 0) (x₀ 0) ^ 2 + dist (y 1) (x₀ 1) ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [Real.dist_eq (y 1) (x₀ 1), sq_abs]
            linarith [sq_nonneg (dist (y 0) (x₀ 0))]
      simpa [x₀] using hproj.trans hd
    linarith [(abs_le.mp h1).1]
  obtain ⟨M, hM0, hend_ball⟩ := end_ball (D := D) e (by omega : 1 ≤ g.D.k) hcb
  have hpt0 : ChartSobolevPointwiseCondition g.D.k 0 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have : (2 : ℝ) ≤ (g.D.k : ℝ) := by exact_mod_cast hk2
    norm_num; linarith
  have hrc : IsChartRelCompact (ball x₀ (4 / 5)) (ball x₀ 1) :=
    ⟨(isCompact_closedBall x₀ (4 / 5)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
  obtain ⟨C, hC0, hIC⟩ :=
    (localChartAnalysis.2.2.2.1 (ball x₀ 1) isOpen_ball g.D.k 2 ⟨by norm_num, by norm_num⟩).2.2
      0 hpt0 (ball x₀ (4 / 5)) isOpen_ball hrc
  let N₀ : ℝ := endSobolevNormVec (D.endData e).region g.D.k (s.2.2 e)
  have hN₀ : 0 ≤ N₀ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨C * (M * N₀), by positivity, fun y hy2 => ?_⟩
  let m : ℤ := ⌊y 0⌋
  let n : ℕ := Int.toNat ⌊y 1 - 2⌋
  have hn_cast : (n : ℝ) = (⌊y 1 - 2⌋ : ℝ) := by
    have hnn : (0 : ℤ) ≤ ⌊y 1 - 2⌋ := Int.floor_nonneg.mpr (by linarith)
    exact_mod_cast Int.toNat_of_nonneg hnn
  let z : PlaneCoord := y - (m : ℝ) • planeDir 0 - (n : ℝ) • planeDir 1
  have hz0_eq : z 0 = y 0 - m := by
    simp [z, planeDir, EuclideanSpace.single_apply]
  have hz1_eq : z 1 = y 1 - ⌊y 1 - 2⌋ := by
    simp [z, planeDir, EuclideanSpace.single_apply, hn_cast]
  have hz0_lo : 0 ≤ z 0 := by linarith [hz0_eq, Int.floor_le (y 0)]
  have hz0_hi : z 0 < 1 := by linarith [hz0_eq, Int.lt_floor_add_one (y 0)]
  have hz1_lo : 2 ≤ z 1 := by linarith [hz1_eq, Int.floor_le (y 1 - 2)]
  have hz1_hi : z 1 < 3 := by linarith [hz1_eq, Int.lt_floor_add_one (y 1 - 2)]
  have hz_ball : z ∈ closure (ball x₀ (4 / 5)) := by
    apply subset_closure
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    have h0 : (z 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have h1 : (z 1 - 5 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hsq : ∑ i : Fin 2, dist (z i) (x₀ i) ^ 2 ≤ 1 / 2 := by
      rw [Fin.sum_univ_two]; simp [x₀, Real.dist_eq, sq_abs]; linarith
    calc Real.sqrt (∑ i : Fin 2, dist (z i) (x₀ i) ^ 2)
        ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hsq
      _ < 4 / 5 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let u_n : PlaneCoord → I.R := fun w => s.2.2 e (w + (n : ℝ) • planeDir 1)
  let ρ_n : PlaneCoord → I.R := fun w => ρ e (w + (n : ℝ) • planeDir 1)
  have hu_end : IsEndSobolevVec (D.endData e).region g.D.k u_n := fun i =>
    (isEndSobolev_shift_vert n (hs.2.2.1 e i)).1
  have hu_norm : endSobolevNormVec (D.endData e).region g.D.k u_n ≤ N₀ :=
    Finset.sum_le_sum fun i _ => (isEndSobolev_shift_vert n (hs.2.2.1 e i)).2
  obtain ⟨hu_ball, hu_ble⟩ := hend_ball u_n hu_end
  have hρ_eq_y : ρ e y = ρ_n z := by
    have hzy : z + (n : ℝ) • planeDir 1 + (m : ℝ) • planeDir 0 = y := by simp [z]
    have hmem : z + (n : ℝ) • planeDir 1 ∈ (D.endData e).region.strip := by
      change 1 < (z + (n : ℝ) • planeDir 1) 1
      have h1 : (z + (n : ℝ) • planeDir 1) 1 = z 1 + n := by
        simp [planeDir, EuclideanSpace.single_apply]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [← hzy, (hρ e).2.2 m _ hmem]
  rw [hρ_eq_y, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hae_i : (fun w => u_n w i) =ᵐ[volume.restrict (ball x₀ 1)] (fun w => ρ_n w i) := by
    have h1 := (ae_restrict_iff' (D.endData e).region.isOpen_strip.measurableSet).mp (hρ e).2.1
    rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [(measurePreserving_add_right volume ((n : ℝ) • planeDir 1)).quasiMeasurePreserving.ae h1]
      with w hw hwB
    have hmem : w + (n : ℝ) • planeDir 1 ∈ (D.endData e).region.strip := by
      have hw1 : 1 < w 1 := hcb (ball_subset_closedBall hwB)
      change 1 < (w + (n : ℝ) • planeDir 1) 1
      have h1 : (w + (n : ℝ) • planeDir 1) 1 = w 1 + n := by
        simp [planeDir, EuclideanSpace.single_apply]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact congrFun (hw hmem) i
  have hcongr := (localChartAnalysis.2.2.2.1 (ball x₀ 1) isOpen_ball g.D.k 2
    ⟨by norm_num, by norm_num⟩).2.1 _ _ hae_i (hu_ball i)
  have hcont_i : ContDiffOn ℝ (0 : ℕ) (fun w => ρ_n w i) (ball x₀ 1) := by
    rw [Nat.cast_zero, contDiffOn_zero]
    have hmaps : MapsTo (fun w : PlaneCoord => w + (n : ℝ) • planeDir 1)
        (ball x₀ 1) (D.endData e).region.strip := fun w hw => by
      have hw1 : 1 < w 1 := hcb (ball_subset_closedBall hw)
      change 1 < (w + (n : ℝ) • planeDir 1) 1
      have h1 : (w + (n : ℝ) • planeDir 1) 1 = w 1 + n := by
        simp [planeDir, EuclideanSpace.single_apply]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ((continuousOn_pi.mp (hρ e).1) i).comp (continuous_add_right _).continuousOn hmaps
  have hpt_le := (hIC (fun w => ρ_n w i) hcongr.1 hcont_i z hz_ball).1
  have hnorm_le : chartSobolevNorm (ball x₀ 1) g.D.k 2 (fun w => u_n w i) ≤ M * N₀ := by
    calc chartSobolevNorm (ball x₀ 1) g.D.k 2 (fun w => u_n w i)
        ≤ chartSobolevNormVec (ball x₀ 1) g.D.k 2 u_n := by
          unfold chartSobolevNormVec chartSobolevNorm
          exact Finset.single_le_sum
            (f := fun j => (chartSobolevENorm (ball x₀ 1) g.D.k 2 fun w => u_n w j).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      _ ≤ M * endSobolevNormVec (D.endData e).region g.D.k u_n := hu_ble
      _ ≤ M * N₀ := mul_le_mul_of_nonneg_left hu_norm hM0
  calc ‖ρ_n z i‖
      ≤ C * chartSobolevNorm (ball x₀ 1) g.D.k 2 (fun w => ρ_n w i) := hpt_le
    _ = C * chartSobolevNorm (ball x₀ 1) g.D.k 2 (fun w => u_n w i) := by rw [hcongr.2.2]
    _ ≤ C * (M * N₀) := mul_le_mul_of_nonneg_left hnorm_le hC0.le

/-! ### 2. Measure-zero boundary of `positive 0` -/

lemma ae_strip_pos0 :
    ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 0).period),
      y ∈ (CylinderRegion.positive 0).strip := by
  have hsub : (CylinderRegion.positive 0).period \ (CylinderRegion.positive 0).strip ⊆
      {y : PlaneCoord | y 1 = 0} := by
    intro y ⟨hy1, hy2⟩
    by_contra hne
    exact hy2 (lt_of_le_of_ne hy1.2.2 (Ne.symm hne))
  have hzero : volume {y : PlaneCoord | y 1 = 0} = 0 := by
    have heq : {y : PlaneCoord | y 1 = 0} =
        (EuclideanSpace.measurableEquiv (Fin 2)) ⁻¹' {v : Fin 2 → ℝ | v 1 = 0} := by
      ext y; simp [EuclideanSpace.measurableEquiv]
    rw [heq, (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).measure_preimage_emb
      (EuclideanSpace.measurableEquiv (Fin 2)).measurableEmbedding]
    refine measure_mono_null (fun v (hv : v 1 = 0) => ?_)
      (MeasureTheory.Measure.addHaar_affineSubspace volume
        (AffineSubspace.mk' (0 : Fin 2 → ℝ) (Submodule.span ℝ {Pi.single 0 1})) (by
          intro htop
          have : (Pi.single 1 1 : Fin 2 → ℝ) ∈
              AffineSubspace.mk' (0 : Fin 2 → ℝ) (Submodule.span ℝ {Pi.single 0 1}) := by
            rw [htop]; trivial
          rw [AffineSubspace.mem_mk'_iff_vsub_mem, Submodule.mem_span_singleton] at this
          rcases this with ⟨t, ht⟩
          have h1 := congrFun ht 1
          simp at h1))
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'_iff_vsub_mem, Submodule.mem_span_singleton]
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [hv]
  rw [ae_restrict_iff' (by
    change MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ y 1}
    have hc0 : Continuous (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact (measurableSet_le measurable_const hc0.measurable).inter
      ((measurableSet_lt hc0.measurable measurable_const).inter
        (measurableSet_le measurable_const hc1.measurable)))]
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hsub hzero)] with y hy hper
  by_contra hns
  exact hy ⟨hper, hns⟩

lemma hasCovJet_sub_const {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) (c : ι → ℝ) :
    HasCovJet U 0 k (fun x => f x - c)
      (fun w x => if w = [] then f x - c else G w x) := by
  have h1 := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_add hU hG
    (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_const hU (k := k) (-c))
  intro w hw
  have hw1 := h1 w hw
  have hf : (fun x => f x + -c) = (fun x => f x - c) := by ext x; simp [sub_eq_add_neg]
  rw [hf] at hw1
  cases w with
  | nil => simp only [↓reduceIte]; exact EventuallyEq.rfl
  | cons d w' =>
    simp only [reduceCtorEq, ↓reduceIte]
    simp only [reduceCtorEq, ↓reduceIte, Pi.zero_apply, add_zero] at hw1
    exact hw1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
