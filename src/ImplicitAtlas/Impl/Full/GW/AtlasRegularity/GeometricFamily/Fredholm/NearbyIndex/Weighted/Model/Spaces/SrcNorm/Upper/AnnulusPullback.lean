import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper.LogBranch
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Local
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart

/-!
# Annulus pullback bound from cylindrical `HasPieceNormSq`

Bounds the cylindrical `W^{k,2}` norms on the two open rectangles `cylRect a b j` (`j = 0, 1`)
from `HasPieceNormSq` and `1`-periodicity, then transports the bound to any open annulus
`U = {z | exp(-s_hi) < ‖z‖ < exp(-s_lo)}` via `CylindricalFredholm.Cokernel.transport`.
-/

noncomputable section
open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma chartWeakCovWord_congr_left {U : Set PlaneCoord} {f₁ f₂ : PlaneCoord → ι → ℝ}
    (hf : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ {w : List (Fin 2)} {g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f₁ g → chartWeakCovWord U 0 w f₂ g
  | [], _, h => hf.symm.trans h
  | _ :: _, _, ⟨h, hw, hd⟩ => ⟨h, chartWeakCovWord_congr_left hf hw, hd⟩

/-- Periodic `jE` integral bound on `cylRect a b j` (`j = 0, 1`). -/
lemma cylRect_jE_integral_le {r : CylinderRegion} {a b : ℝ} (_ha : 0 < a) (_hab : a < b)
    (hstrip : ∀ y : PlaneCoord, a < y 1 → y 1 < b → y ∈ r.strip)
    (hper_mem : ∀ y : PlaneCoord, 0 ≤ y 0 → y 0 < 1 → a < y 1 → y 1 < b → y ∈ r.period)
    (hdist : ∀ y ∈ r.period, 0 ≤ r.distance y)
    {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (hper : IsPeriodicIn r f) (hp : HasPieceNormSq r 0 k δ c f s) :
    ∃ H : List (Fin 2) → PlaneCoord → ι → ℝ,
      HasCovJet r.strip 0 k (fun y => f y - c) H ∧
      0 ≤ s ∧ frameNormSq c ≤ s ∧
      ∀ j : Fin 2, IntegrableOn (jE k H) (cylRect a b j) volume ∧
        ∫ y in cylRect a b j, jE k H y ≤ 2 * s := by
  obtain ⟨H, hH, hint, hs⟩ := piece_elim hp
  have hmeas_per : MeasurableSet r.period := by
    have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    rcases r with t | t | ⟨t₁, t₂⟩ <;>
      exact (measurableSet_le measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
          (by first | exact measurableSet_le measurable_const h1.measurable
                    | exact measurableSet_le h1.measurable measurable_const
                    | exact (measurableSet_le measurable_const h1.measurable).inter
                        (measurableSet_le h1.measurable measurable_const)))
  have hInt0 : 0 ≤ ∫ y in r.period, jE k H y * Real.exp (2 * δ * r.distance y) :=
    setIntegral_nonneg hmeas_per fun y _ => mul_nonneg (jE_nonneg k H y) (Real.exp_pos _).le
  have hc0 : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs0 : 0 ≤ s := by linarith
  have hc_le : frameNormSq c ≤ s := by linarith
  have hInt_le : ∫ y in r.period, jE k H y * Real.exp (2 * δ * r.distance y) ≤ s := by linarith
  have hje_le : ∀ y ∈ r.period, jE k H y ≤ jE k H y * Real.exp (2 * δ * r.distance y) := fun y hy =>
    le_mul_of_one_le_right (jE_nonneg k H y) (Real.one_le_exp (by nlinarith [hdist y hy]))
  have hje_int_per : IntegrableOn (jE k H) r.period volume := by
    refine Integrable.mono' hint ?_ ?_
    · have hcont : Continuous fun y : PlaneCoord => Real.exp (-(2 * δ * r.distance y)) := by
        rcases r with t | t | ⟨t₁, t₂⟩ <;>
          have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous <;>
          unfold CylinderRegion.distance <;> continuity
      have heq : ∀ y, jE k H y =
          (jE k H y * Real.exp (2 * δ * r.distance y)) * Real.exp (-(2 * δ * r.distance y)) := fun y => by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [show jE k H = fun y => (jE k H y * Real.exp (2 * δ * r.distance y)) *
          Real.exp (-(2 * δ * r.distance y)) from funext heq]
      exact hint.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas_per] with y hy
      rw [Real.norm_of_nonneg (jE_nonneg k H y)]
      exact hje_le y hy
  have hje_per_le : ∫ y in r.period, jE k H y ≤ s :=
    (setIntegral_mono_on hje_int_per hint hmeas_per hje_le).trans hInt_le
  have hpre_strip : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' r.strip = r.strip := by
    ext y; rcases r with t | t | ⟨t₁, t₂⟩ <;>
      simp [CylinderRegion.strip, planeDir, EuclideanSpace.single_apply]
  have hH_shift : HasCovJet r.strip 0 k (fun y => f y - c) (shiftJ (planeDir 0) H) := by
    intro w hw
    have h1 := hasCovJet_shift r.isOpen_strip (planeDir 0) hH w hw
    rw [hpre_strip] at h1
    have hae : (fun y => f (y + planeDir 0) - c) =ᵐ[volume.restrict r.strip] (fun y => f y - c) :=
      hper.mono fun y hy => by simp [hy]
    exact chartWeakCovWord_congr_left hae h1
  have hje_per_ae : (fun y => jE k H (y + planeDir 0)) =ᵐ[volume.restrict r.strip] jE k H := by
    have hall : ∀ w : Word k, (fun y => H w.1 (y + planeDir 0)) =ᵐ[volume.restrict r.strip] H w.1 :=
      fun w => word_unique r.isOpen_strip w.1 (hH_shift w.1 w.2) (hH w.1 w.2)
    have hfin : ∀ᵐ y ∂volume.restrict r.strip, ∀ w : Word k, H w.1 (y + planeDir 0) = H w.1 y :=
      ae_all_iff.2 hall
    exact hfin.mono fun y hy => by unfold jE; exact Finset.sum_congr rfl fun w _ => by rw [hy w]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨H, hH, hs0, hc_le, fun j => ?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · let T : Set PlaneCoord := r.period ∩ {y : PlaneCoord | a < y 1 ∧ y 1 < b}
    have hT_sub : T ⊆ r.period := inter_subset_left
    have hT_strip : T ⊆ r.strip := fun y hy => hstrip y hy.2.1 hy.2.2
    have hT_int : IntegrableOn (jE k H) T volume := hje_int_per.mono_set hT_sub
    have hT_meas : MeasurableSet T := by
      have h1' : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact hmeas_per.inter
        ((isOpen_lt continuous_const h1').inter (isOpen_lt h1' continuous_const)).measurableSet
    let S : Set PlaneCoord := (fun y : PlaneCoord => y + planeDir 0) ⁻¹' T
    have hS_meas : MeasurableSet S := hT_meas.preimage (continuous_add_right _).measurable
    have hS_strip : S ⊆ r.strip := by rw [← hpre_strip]; exact preimage_mono hT_strip
    have hshift_int : IntegrableOn (fun y => jE k H (y + planeDir 0)) S volume := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (planeDir 0)
      exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (planeDir 0))).2 hT_int
    have hS_int : IntegrableOn (jE k H) S volume :=
      hshift_int.congr (ae_restrict_of_ae_restrict_of_subset hS_strip hje_per_ae)
    have hS_eq : ∫ y in S, jE k H y = ∫ y in T, jE k H y := by
      have h1 : ∫ y in S, jE k H y = ∫ y in S, jE k H (y + planeDir 0) :=
        integral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset hS_strip hje_per_ae).mono fun y hy => hy.symm)
      rw [h1]
      exact (measurePreserving_add_right (volume : Measure PlaneCoord) (planeDir 0)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (planeDir 0)) (jE k H) T
    have hsub : cylRect a b 0 ⊆ T ∪ S := by
      intro y hy
      simp only [cylRect, ↓reduceIte, mem_setOf_eq] at hy
      by_cases hy0 : 0 ≤ y 0
      · exact Or.inl ⟨hper_mem y hy0 (by linarith) hy.2.2.1 hy.2.2.2, hy.2.2.1, hy.2.2.2⟩
      · refine Or.inr ⟨hper_mem (y + planeDir 0) ?_ ?_ ?_ ?_, ?_, ?_⟩ <;>
          simp only [PiLp.add_apply, planeDir, EuclideanSpace.single_apply, ↓reduceIte,
            h10, add_zero] <;> linarith
    refine ⟨(hT_int.union hS_int).mono_set hsub, ?_⟩
    have hT_le : ∫ y in T, jE k H y ≤ s :=
      (setIntegral_mono_set hje_int_per (Eventually.of_forall (jE_nonneg k H)) hT_sub.eventuallyLE).trans hje_per_le
    calc ∫ y in cylRect a b 0, jE k H y
        ≤ ∫ y in T ∪ S, jE k H y :=
          setIntegral_mono_set (hT_int.union hS_int) (Eventually.of_forall (jE_nonneg k H)) hsub.eventuallyLE
      _ = (∫ y in T, jE k H y) + (∫ y in S \ T, jE k H y) := by
          rw [← Set.union_diff_self, setIntegral_union Set.disjoint_sdiff_right (hS_meas.diff hT_meas)
            hT_int (hS_int.mono_set Set.diff_subset)]
      _ ≤ (∫ y in T, jE k H y) + (∫ y in S, jE k H y) :=
          add_le_add_left (setIntegral_mono_set hS_int (Eventually.of_forall (jE_nonneg k H))
            Set.diff_subset.eventuallyLE) _
      _ ≤ 2 * s := by linarith [hS_eq]
  · have hsub : cylRect a b 1 ⊆ r.period := by
      intro y hy
      simp only [cylRect, h10, ↓reduceIte, mem_setOf_eq] at hy
      exact hper_mem y (le_of_lt hy.1) hy.2.1 hy.2.2.1 hy.2.2.2
    refine ⟨hje_int_per.mono_set hsub, ?_⟩
    have hle : ∫ y in cylRect a b 1, jE k H y ≤ s :=
      (setIntegral_mono_set hje_int_per (Eventually.of_forall (jE_nonneg k H)) hsub.eventuallyLE).trans hje_per_le
    linarith

/-- Unified annulus Sobolev norm upper bound from cylindrical `HasPieceNormSq` and `1`-periodicity. -/
theorem annulus_chartSobolevNormVec_le {r : CylinderRegion} {a s_lo s_hi b : ℝ}
    (ha : 0 < a) (has : a < s_lo) (hsh : s_lo < s_hi) (hsb : s_hi < b)
    (hstrip : ∀ y : PlaneCoord, a < y 1 → y 1 < b → y ∈ r.strip)
    (hper_mem : ∀ y : PlaneCoord, 0 ≤ y 0 → y 0 < 1 → a < y 1 → y 1 < b → y ∈ r.period)
    (hdist : ∀ y ∈ r.period, 0 ≤ r.distance y)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) :
    let U : Set PlaneCoord := {z | Real.exp (-s_hi) < ‖z‖ ∧ ‖z‖ < Real.exp (-s_lo)}
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {c : ι → ℝ} {f g_chart : PlaneCoord → ι → ℝ} {s : ℝ},
        IsPeriodicIn r f → HasPieceNormSq r 0 k δ c f s →
        (∀ y : PlaneCoord, a < y 1 → y 1 < b → g_chart (endToDisc y) = f y) →
        IsChartSobolevVec U k 2 g_chart ∧
          chartSobolevNormVec U k 2 g_chart ≤ C * Real.sqrt s := by
  intro U
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_cl_sub : closure U ⊆ {z : PlaneCoord | Real.exp (-s_hi) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-s_lo)} :=
    closure_minimal (fun _ hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hUc : IsCompact (closure U) :=
    (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-s_lo))).of_isClosed_subset isClosed_closure
      (hU_cl_sub.trans fun z hz => by simp [mem_closedBall, dist_zero_right, hz.2])
  have hcov : closure U ⊆ ⋃ j : Fin 2, slitAnnulus a b j := by
    intro z hz
    have hz' := hU_cl_sub hz
    have h1 : Real.exp (-b) < ‖z‖ := lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) hz'.1
    have h2 : ‖z‖ < Real.exp (-a) := lt_of_le_of_lt hz'.2 (Real.exp_lt_exp.2 (by linarith))
    have hne : planeToC z ≠ 0 := by
      intro h0
      have : ‖z‖ = 0 := by rw [← norm_planeToC, h0, norm_zero]
      linarith [Real.exp_pos (-b)]
    by_cases h0 : planeToC z ∈ Complex.slitPlane
    · exact mem_iUnion.2 ⟨0, h1, h2, h0⟩
    · refine mem_iUnion.2 ⟨1, h1, h2, ?_⟩
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h0 ⊢
      left
      have hre_ne : (planeToC z).re ≠ 0 := fun hr => hne (Complex.ext hr h0.2)
      simp only [Complex.neg_re]; linarith [lt_of_le_of_ne h0.1 hre_ne]
  obtain ⟨C_tr, hC_tr0, htr⟩ := transport (ι := ι) (κ := Fin 2) k U hU_open hUc
    (slitAnnulus a b) (isOpen_slitAnnulus a b) hcov (logBranch) (contDiffOn_logBranch a b)
    (hasSmoothChartInverse_logBranch a b) (cylRect a b) (isOpen_cylRect a b)
    (mapsTo_logBranch a b) (fun _ _ => 1) (fun _ _ => contDiffOn_const)
  have hN : ∀ j : Fin 2, ∃ N : ℝ, 0 ≤ N ∧ ∀ c : ι → ℝ,
      IsChartSobolevVec (cylRect a b j) k 2 (fun _ => c) ∧
      chartSobolevNormVec (cylRect a b j) k 2 (fun _ => c) ≤ N * ∑ i, |c i| :=
    fun j => constVec_sob (isOpen_cylRect a b j) (isCompact_closure_cylRect a b j) k
  choose N hN0 hN_bound using hN
  let K_jet : ℝ := (Fintype.card ι : ℝ) * Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt 2
  let C_tot : ℝ := C_tr * ∑ j : Fin 2, (K_jet + N j * (Fintype.card ι : ℝ))
  refine ⟨C_tot, mul_nonneg hC_tr0 (Finset.sum_nonneg fun j _ =>
    add_nonneg (by dsimp [K_jet]; positivity) (mul_nonneg (hN0 j) (Nat.cast_nonneg _))), ?_⟩
  intro c f g_chart s hper hp hg
  obtain ⟨H, hH, _, hc_le, hrect⟩ := cylRect_jE_integral_le ha (lt_trans has (lt_trans hsh hsb))
    hstrip hper_mem hdist hδ0 hper hp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfc_sob : ∀ j : Fin 2, IsChartSobolevVec (cylRect a b j) k 2 f ∧
      chartSobolevNormVec (cylRect a b j) k 2 f ≤ (K_jet + N j * (Fintype.card ι : ℝ)) * Real.sqrt s := by
    intro j
    have hV_sub : cylRect a b j ⊆ r.strip := fun y hy => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp only [cylRect, ↓reduceIte, mem_setOf_eq] at hy
        exact hstrip y hy.2.2.1 hy.2.2.2
      · simp only [cylRect, h10, ↓reduceIte, mem_setOf_eq] at hy
        exact hstrip y hy.2.2.1 hy.2.2.2
    obtain ⟨hsub_sob, hsub_le⟩ := chartSobolevNormVec_le_of_covJet_jE (isOpen_cylRect a b j)
      hV_sub hk hH (hrect j).1
    obtain ⟨hc_sob, hc_nrm⟩ := hN_bound j c
    have hf_eq : f = (fun y => f y - c) + (fun _ => c) := by funext y i; simp
    rw [hf_eq]
    refine ⟨sobolevVec_add (isOpen_cylRect a b j) hsub_sob hc_sob, ?_⟩
    have hadd := sobolevNormVec_add (isOpen_cylRect a b j) hsub_sob hc_sob
    have hsqrt_int : Real.sqrt (∫ y in cylRect a b j, jE k H y) ≤ Real.sqrt 2 * Real.sqrt s := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (hrect j).2
    have hc_sum : ∑ i : ι, |c i| ≤ (Fintype.card ι : ℝ) * Real.sqrt s := by
      calc ∑ i : ι, |c i|
          ≤ ∑ _i : ι, Real.sqrt s := Finset.sum_le_sum fun i _ =>
            Real.abs_le_sqrt ((Finset.single_le_sum (f := fun l => (c l) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hc_le)
        _ = (Fintype.card ι : ℝ) * Real.sqrt s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : chartSobolevNormVec (cylRect a b j) k 2 (fun y => f y - c) ≤ K_jet * Real.sqrt s := by
      refine hsub_le.trans ?_
      have hK_eq : K_jet * Real.sqrt s = ((Fintype.card ι : ℝ) *
          Real.sqrt ((chartMultiIndices k).card : ℝ)) * (Real.sqrt 2 * Real.sqrt s) := by
        dsimp [K_jet]; ring
      rw [hK_eq]
      exact mul_le_mul_of_nonneg_left hsqrt_int (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    have h2 : chartSobolevNormVec (cylRect a b j) k 2 (fun _ => c) ≤
        N j * (Fintype.card ι : ℝ) * Real.sqrt s := by
      refine hc_nrm.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc_sum (hN0 j)
    linarith
  have htr_res := htr (fun _ => f) (fun j => (hfc_sob j).1) g_chart (fun j => by
    filter_upwards [ae_restrict_mem (isOpen_slitAnnulus a b j).measurableSet] with z hz
    have hmem : logBranch j z ∈ cylRect a b j := mapsTo_logBranch a b j hz
    have h12 : a < (logBranch j z) 1 ∧ (logBranch j z) 1 < b := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp only [cylRect, ↓reduceIte, mem_setOf_eq] at hmem; exact ⟨hmem.2.2.1, hmem.2.2.2⟩
      · simp only [cylRect, h10, ↓reduceIte, mem_setOf_eq] at hmem; exact ⟨hmem.2.2.1, hmem.2.2.2⟩
    have hge := hg (logBranch j z) h12.1 h12.2
    rw [endToDisc_logBranch j hz] at hge
    simp [hge])
  refine ⟨htr_res.1, htr_res.2.trans ?_⟩
  dsimp [C_tot]
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hfc_sob j).2) hC_tr0

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper
