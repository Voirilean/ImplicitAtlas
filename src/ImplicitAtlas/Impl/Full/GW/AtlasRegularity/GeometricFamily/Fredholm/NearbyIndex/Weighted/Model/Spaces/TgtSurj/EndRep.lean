import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.EndWindow

/-!
# Continuous Representatives on Cylindrical Ends

Extracts a continuous `1`-periodic representative `endRep e` on `r.strip` for each cylindrical
end component of `t ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2)`, agreeing a.e. with `t.2 e`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000

private lemma exists_endRep_comp {r : CylinderRegion} {k : ℕ} (hk : 6 ≤ k)
    {f : PlaneCoord → ℝ} (hf_end : IsEndSobolev r (k - 1) f) :
    ∃ W : PlaneCoord → ℝ, ContinuousOn W r.strip ∧
      (∀ y, W (y + planeDir 0) = W y) ∧
      f =ᵐ[volume.restrict r.strip] W := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hcond := chartSobolevPointwise_zero hk
  have hf_win : IsChartSobolev (endWindow r) (k - 1) 2 f :=
    isChartSobolev_of_isEndSobolev_window hk1 hf_end
  obtain ⟨W₀, hW₀_cd, hW₀_ae⟩ := representativeEmbedding (endWindow r) (isOpen_endWindow r)
    (k - 1) 0 2 isSobolevExponent_two hcond f hf_win
  have hW₀_cont : ContinuousOn W₀ (endWindow r) := hW₀_cd.continuousOn
  let U₀ : Set PlaneCoord := {y | -1 < y 0 ∧ y 0 < 1 ∧ y ∈ r.strip}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter r.isOpen_strip)
  have hU₀_sub : U₀ ⊆ endWindow r := fun y ⟨h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
  have hU₀_maps : MapsTo (fun y => y + planeDir 0) U₀ (endWindow r) := fun y ⟨h1, h2, h3⟩ => by
    refine ⟨?_, ?_, by simpa [intShift_one] using (mem_strip_add_intShift r 1 y).mpr h3⟩ <;>
      (simp [planeDir, EuclideanSpace.single_apply]; linarith)
  have hinv : HasSmoothChartInverse U₀ (fun y => y + planeDir 0) := by
    have himg : (fun y => y + planeDir 0) '' U₀ = {z | 0 < z 0 ∧ z 0 < 2 ∧ z ∈ r.strip} := by
      ext z; constructor
      · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
        refine ⟨by simp [planeDir, EuclideanSpace.single_apply]; linarith,
          by simp [planeDir, EuclideanSpace.single_apply]; linarith,
          by simpa [intShift_one] using (mem_strip_add_intShift r 1 y).mpr h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨z - planeDir 0, ⟨by simp [planeDir, EuclideanSpace.single_apply]; linarith,
          by simp [planeDir, EuclideanSpace.single_apply]; linarith, ?_⟩, sub_add_cancel z _⟩
        have : z - planeDir 0 = z + intShift (-1) := by
          rw [sub_eq_add_neg, ← intShift_one]; ext i; fin_cases i <;> simp [intShift]
        rw [this]; exact (mem_strip_add_intShift r (-1) z).mpr h3
    have himg_open : IsOpen ((fun y => y + planeDir 0) '' U₀) := by
      rw [himg]
      exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter r.isOpen_strip)
    exact ⟨himg_open, fun z => z - planeDir 0, fun _ => (contDiff_id.sub contDiff_const).contDiffOn,
      fun y _ => add_sub_cancel_right y _⟩
  have hper_W₀ : ∀ y ∈ U₀, W₀ (y + planeDir 0) = W₀ y := by
    have h1 : (fun y => f (y + planeDir 0)) =ᵐ[volume.restrict U₀] f :=
      ae_restrict_of_ae_restrict_of_subset (fun _ h => h.2.2) hf_end.1
    have h2 : f =ᵐ[volume.restrict U₀] W₀ := ae_restrict_of_ae_restrict_of_subset hU₀_sub hW₀_ae
    exact fun y hy => eqAt_of_smooth_inverse hU₀_open (isOpen_endWindow r)
      (fun _ => (contDiff_id.add contDiff_const).contDiffOn) hinv hU₀_maps hW₀_cont
      (hW₀_cont.mono hU₀_sub) hW₀_ae (h1.trans h2) hy
  let W : PlaneCoord → ℝ := fun y => W₀ (y - intShift ⌊y 0⌋)
  have hW_per : ∀ y, W (y + planeDir 0) = W y := fun y => by
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hfl : ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1 := by rw [h0, Int.floor_add_one]
    have heq : y + planeDir 0 - intShift (⌊y 0⌋ + 1) = y - intShift ⌊y 0⌋ := by
      rw [intShift_add, intShift_one]; abel
    simp only [W, hfl, heq]
  have hW_cont : ContinuousOn W r.strip := by
    refine continuousOn_iff_continuous_restrict.mpr ?_
    refine continuous_iff_continuousAt.mpr fun ⟨y, hy⟩ => ?_
    have hcont_at : ContinuousAt W y := by
      let n : ℤ := ⌊y 0⌋
      let N : Set PlaneCoord := {z | (n : ℝ) - 1 < z 0 ∧ z 0 < (n : ℝ) + 1 ∧ z ∈ r.strip}
      have hN_open : IsOpen N :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter r.isOpen_strip)
      have hyN : y ∈ N := ⟨by linarith [Int.floor_le (y 0)], Int.lt_floor_add_one (y 0), hy⟩
      have hsub_eq : ∀ z : PlaneCoord, z - intShift n = z + intShift (-n) := fun z => by
        ext i; fin_cases i <;> simp [intShift, sub_eq_add_neg]
      have hN_eq : ∀ z ∈ N, W z = W₀ (z - intShift n) := fun z ⟨h1, h2, h3⟩ => by
        by_cases hle : (n : ℝ) ≤ z 0
        · have hfl : ⌊z 0⌋ = n := Int.floor_eq_iff.mpr ⟨hle, h2⟩
          simp [W, hfl]
        · push_neg at hle
          have hfl : ⌊z 0⌋ = n - 1 := Int.floor_eq_iff.mpr
            ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hmem : z - intShift n ∈ U₀ := by
            refine ⟨by simp [intShift_apply_zero]; linarith,
              by simp [intShift_apply_zero]; linarith, ?_⟩
            rw [hsub_eq]; exact (mem_strip_add_intShift r (-n) z).mpr h3
          have heq : z - intShift (n - 1) = (z - intShift n) + planeDir 0 := by
            ext i; fin_cases i <;> simp [intShift, planeDir, EuclideanSpace.single_apply]; ring
          simp only [W, hfl, heq]
          exact hper_W₀ _ hmem
      have hsub_win : MapsTo (fun z => z - intShift n) N (endWindow r) := fun z ⟨h1, h2, h3⟩ => by
        refine ⟨by simp [intShift_apply_zero]; linarith,
          by simp [intShift_apply_zero]; linarith, ?_⟩
        change z - intShift n ∈ r.strip
        rw [hsub_eq]; exact (mem_strip_add_intShift r (-n) z).mpr h3
      have hbase : ContinuousAt (fun z => W₀ (z - intShift n)) y :=
        (hW₀_cont.comp (continuous_id.sub continuous_const).continuousOn hsub_win).continuousAt
          (hN_open.mem_nhds hyN)
      exact hbase.congr (Filter.eventuallyEq_of_mem (hN_open.mem_nhds hyN) fun z hz => (hN_eq z hz).symm)
    exact hcont_at.comp continuous_subtype_val.continuousAt
  have hW_ae : f =ᵐ[volume.restrict r.strip] W := by
    let S : ℤ → Set PlaneCoord := fun n => {y | (n : ℝ) ≤ y 0 ∧ y 0 < (n : ℝ) + 1 ∧ y ∈ r.strip}
    have hcover : r.strip = ⋃ n : ℤ, S n := by
      ext y; simp only [S, mem_iUnion, mem_setOf_eq]
      exact ⟨fun hy => ⟨⌊y 0⌋, Int.floor_le (y 0), Int.lt_floor_add_one (y 0), hy⟩,
        fun ⟨_, _, _, hy⟩ => hy⟩
    rw [hcover]
    change ∀ᵐ y ∂volume.restrict (⋃ n : ℤ, S n), f y = W y
    rw [ae_restrict_iUnion_iff]
    intro n
    have h1 : (fun y => f (y + intShift (-n))) =ᵐ[volume.restrict (S n)] f :=
      ae_restrict_of_ae_restrict_of_subset (fun _ h => h.2.2) (isEndPeriodic_intShift hf_end.1 (-n))
    have hmaps : MapsTo (fun y => y + intShift (-n)) (S n) (endWindow r) := fun y ⟨ha, hb, hc⟩ =>
      ⟨by simp [intShift_apply_zero]; linarith, by simp [intShift_apply_zero]; linarith,
        (mem_strip_add_intShift r (-n) y).mpr hc⟩
    have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (intShift (-n))
    have hS_meas : MeasurableSet (S n) :=
      (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
        ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
          r.isOpen_strip.measurableSet)
    have h2 : (fun y => f (y + intShift (-n))) =ᵐ[volume.restrict (S n)]
        (fun y => W₀ (y + intShift (-n))) := by
      have hw := (ae_restrict_iff' (isOpen_endWindow r).measurableSet).mp hW₀_ae
      exact (ae_restrict_iff' hS_meas).mpr
        ((hmp.quasiMeasurePreserving.ae hw).mono fun y hy hyS => hy (hmaps hyS))
    have h3 : (fun y => W₀ (y + intShift (-n))) =ᵐ[volume.restrict (S n)] W := by
      refine (ae_restrict_iff' hS_meas).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      have hfl : ⌊y 0⌋ = n := Int.floor_eq_iff.mpr ⟨hy.1, hy.2.1⟩
      have heq : y + intShift (-n) = y - intShift n := by
        ext i; fin_cases i <;> simp [intShift, sub_eq_add_neg]
      simp [W, hfl, heq]
    exact (h1.symm.trans h2).trans h3
  exact ⟨W, hW_cont, hW_per, hW_ae⟩

lemma exists_endRep {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2)) :
    let A := modelWeightedAtlasData hg hp
    let D := A.dummyData
    ∃ endRep : NodeEnd g p → PlaneCoord → I.R,
      (∀ e, ContinuousOn (endRep e) (D.endData e).region.strip) ∧
      (∀ e y, y ∈ (D.endData e).region.strip → endRep e (y + planeDir 0) = endRep e y) ∧
      (∀ e, t.2 e =ᵐ[volume.restrict (D.endData e).region.strip] endRep e) := by
  intro A D
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hex : ∀ (e : NodeEnd g p) (m : G.UnitFrame (I := I)),
      ∃ W : PlaneCoord → ℝ, ContinuousOn W (D.endData e).region.strip ∧
        (∀ y, W (y + planeDir 0) = W y) ∧
        (fun y => tgtWeighted D g.D.δ (1 / 2) t e y m) =ᵐ[volume.restrict (D.endData e).region.strip] W :=
    fun e m => exists_endRep_comp hk (ht.2.1 e m)
  choose W hW_cont hW_per hW_ae using hex
  let endRep : NodeEnd g p → PlaneCoord → I.R := fun e y m =>
    Real.exp (-D.endWeight g.D.δ (1 / 2) e * (D.endData e).region.distance y) * W e m y
  refine ⟨endRep, ?_, ?_, ?_⟩
  · intro e
    refine continuousOn_pi.mpr fun m => ?_
    exact (Real.continuous_exp.comp
      ((continuous_const.mul (D.endData e).region.continuous_distance))).continuousOn.mul
      (hW_cont e m)
  · intro e y _
    funext m
    simp only [endRep, show y + planeDir 0 = y + (1 : ℝ) • planeDir 0 by simp,
      CylinderRegion.distance_add_period]
    rw [show y + (1 : ℝ) • planeDir 0 = y + planeDir 0 by simp, hW_per e m y]
  · intro e
    filter_upwards [ae_all_iff.mpr (hW_ae e)] with y hy
    funext m
    have hmul := congrArg (fun x =>
      Real.exp (-D.endWeight g.D.δ (1 / 2) e * (D.endData e).region.distance y) * x) (hy m)
    simp only [tgtWeighted, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add] at hmul
    simpa [endRep] using hmul

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
