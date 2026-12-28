import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Core
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Jets
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Series
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
# Auxiliary Sobolev, tail, and homotopy helpers for smooth cylinder deformation

Reusable lemmas for constructing continuous paths in `FloerStage.standard`:
1. `floerRelativeClass_eq_of_retraction`: close cylinder maps via a smooth tubular retraction
   share the same `floerRelativeClass`;
2. `enorm_le_sum_cover`: uniform finite open-cover bound for `chartSobolevENorm`;
3. `comp_enorm_tendsto`: `W^{k,2}` continuity of smooth composition `y ↦ Φ (y 0, f y)`,
   derived directly from `FloerLocalMultiplierContinuity`;
4. `isChartSobolev_of_tail`, `floerTailBound_mono_N`, `floerTailBound_mul_smooth_s`,
   `floerTailBound_smul`: tail-to-local Sobolev conversion and smooth `s`-cutoff stability.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff ENNReal

private theorem lintegral_biUnion_finset_le' {α : Type*} (s : Finset α)
    (S : α → Set PlaneCoord) (f : PlaneCoord → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, S i, f x ≤ ∑ i ∈ s, ∫⁻ x in S i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)

private theorem locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hfg : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume := fun x hx => by
  obtain ⟨s, hs, hsf⟩ := hf x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hsf.mono_set Set.inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hfg)

private theorem contDiff_iteratedDeriv_infty {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m φ)
  | 0 => by simpa [iteratedDeriv_zero] using hφ
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 (contDiff_iteratedDeriv_infty hφ m)).2

private theorem tsupport_fderiv_apply_subset (φ : PlaneCoord → ℝ) (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport (fderiv ℝ φ) :=
  closure_minimal (fun _ hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure

private theorem locallyIntegrableOn_continuousOn_mul_left {U : Set PlaneCoord} (hU : IsOpen U)
    {ψ f : PlaneCoord → ℝ} (hψ : Continuous ψ) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => ψ y * f y) U volume :=
  locallyIntegrableOn_congr_ae (hf.mul_continuousOn hψ.continuousOn hU.isLocallyClosed)
    (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem locallyIntegrableOn_const_mul {U : Set PlaneCoord} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => c * f y) U volume := fun x hx =>
  let ⟨s, hs, hsf⟩ := hf x hx
  ⟨s, hs, hsf.const_mul c⟩

/-! ### Relative homotopy class via tubular retraction -/

theorem floerRelativeClass_eq_of_retraction
    {T : FloerTarget} {p q : FloerEnd T}
    {N : ℕ} {e : T.M → EuclideanSpace ℝ (Fin N)} {ε : ℝ} {r : EuclideanSpace ℝ (Fin N) → T.M}
    (hε : 0 < ε) (he : Continuous e) (hr : ∀ x, r (e x) = x)
    (hr_cont : ContinuousOn r (Metric.thickening ε (Set.range e)))
    {u U : FloerCylinderMap T p q}
    (hclose : ∀ y : PlaneCoord, dist (e (u.outward true y)) (e (U.outward true y)) < ε) :
    floerRelativeClass u = floerRelativeClass U := by
  rw [floerRelativeClass_eq_iff]
  have hdist_path : ∀ (s : unitInterval) (θ : FloerTime),
      dist (e (u.toLoopSpacePath s θ)) (e (U.toLoopSpacePath s θ)) < ε := by
    intro s θ
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
    · have hs : s = 0 := Subtype.ext hs0.symm
      rw [hs, u.toLoopSpacePath.source, U.toLoopSpacePath.source, dist_self]
      exact hε
    · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · have hs : s = 1 := Subtype.ext hs1
        rw [hs, u.toLoopSpacePath.target, U.toLoopSpacePath.target, dist_self]
        exact hε
      · rw [FloerCylinderMap.toLoopSpacePath_apply, FloerCylinderMap.toLoopSpacePath_apply]
        set ρ : ℝ := 2 * (s : ℝ) - 1
        have hρ1 : -1 < ρ := by dsimp [ρ]; linarith
        have hρ2 : ρ < 1 := by dsimp [ρ]; linarith
        simp only [FloerCylinderMap.compactify, not_le.mpr hρ1, not_le.mpr hρ2, if_false]
        obtain ⟨θ₀, rfl⟩ := Quotient.exists_rep θ
        let y : PlaneCoord := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ₀, ρ / (1 - ρ ^ 2)]
        have hu : u.outward true y = u.u ((θ₀ : FloerTime), ρ / (1 - ρ ^ 2)) := rfl
        have hU : U.outward true y = U.u ((θ₀ : FloerTime), ρ / (1 - ρ ^ 2)) := rfl
        rw [← hu, ← hU]
        exact hclose y
  let H_eucl : (unitInterval × unitInterval) × FloerTime → EuclideanSpace ℝ (Fin N) := fun z =>
    (1 - (z.1.1 : ℝ)) • e (u.toLoopSpacePath z.1.2 z.2) +
      (z.1.1 : ℝ) • e (U.toLoopSpacePath z.1.2 z.2)
  have hH_mem : ∀ z, H_eucl z ∈ Metric.thickening ε (Set.range e) := by
    intro z
    rw [Metric.mem_thickening_iff]
    refine ⟨e (u.toLoopSpacePath z.1.2 z.2), ⟨_, rfl⟩, ?_⟩
    have hsub : H_eucl z - e (u.toLoopSpacePath z.1.2 z.2) =
        (z.1.1 : ℝ) • (e (U.toLoopSpacePath z.1.2 z.2) - e (u.toLoopSpacePath z.1.2 z.2)) := by
      dsimp only [H_eucl]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg z.1.1.2.1, ← dist_eq_norm, dist_comm]
    calc (z.1.1 : ℝ) * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2))
        ≤ 1 * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) :=
          mul_le_mul_of_nonneg_right z.1.1.2.2 dist_nonneg
      _ = dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) := one_mul _
      _ < ε := hdist_path z.1.2 z.2
  have hH_eucl_cont : Continuous H_eucl := by
    have hu_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
        u.toLoopSpacePath z.1.2 z.2) := by
      have heq : (fun z : (unitInterval × unitInterval) × FloerTime =>
          u.toLoopSpacePath z.1.2 z.2) =
          fun z => FloerCylinderMap.pathCylinder u.toLoopSpacePath (z.2, 2 * (z.1.2 : ℝ) - 1) := by
        funext z
        simp only [FloerCylinderMap.pathCylinder]
        rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring,
          u.toLoopSpacePath.extend_extends' z.1.2]
      rw [heq]
      exact (FloerCylinderMap.pathCylinder_continuous u.toLoopSpacePath).comp
        (continuous_snd.prod_mk ((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const))
    have hU_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
        U.toLoopSpacePath z.1.2 z.2) := by
      have heq : (fun z : (unitInterval × unitInterval) × FloerTime =>
          U.toLoopSpacePath z.1.2 z.2) =
          fun z => FloerCylinderMap.pathCylinder U.toLoopSpacePath (z.2, 2 * (z.1.2 : ℝ) - 1) := by
        funext z
        simp only [FloerCylinderMap.pathCylinder]
        rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring,
          U.toLoopSpacePath.extend_extends' z.1.2]
      rw [heq]
      exact (FloerCylinderMap.pathCylinder_continuous U.toLoopSpacePath).comp
        (continuous_snd.prod_mk ((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const))
    have ht_cont : Continuous (fun z : (unitInterval × unitInterval) × FloerTime => (z.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.sub ht_cont).smul (he.comp hu_cont)).add
      (ht_cont.smul (he.comp hU_cont))
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) :=
    ⟨fun z => r (H_eucl z), hr_cont.comp_continuous hH_eucl_cont hH_mem⟩
  refine ⟨{
    toContinuousMap := ContinuousMap.curry H_map
    map_zero_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (0 : ℝ)) • e (u.toLoopSpacePath s θ) + (0 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    map_one_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (1 : ℝ)) • e (u.toLoopSpacePath s θ) + (1 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 0 θ) + (t : ℝ) • e (U.toLoopSpacePath 0 θ)) =
          u.toLoopSpacePath 0 θ
        rw [u.toLoopSpacePath.source, U.toLoopSpacePath.source, ← add_smul, sub_add_cancel,
          one_smul, hr]
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 1 θ) + (t : ℝ) • e (U.toLoopSpacePath 1 θ)) =
          u.toLoopSpacePath 1 θ
        rw [u.toLoopSpacePath.target, U.toLoopSpacePath.target, ← add_smul, sub_add_cancel,
          one_smul, hr]
  }⟩

/-! ### Uniform finite-cover bound for `chartSobolevENorm` -/

theorem enorm_le_sum_cover {ι : Type*} [Fintype ι] {V : Set PlaneCoord} (hV : IsOpen V)
    {B : ι → Set PlaneCoord} (hB : ∀ j, IsOpen (B j)) (hcov : V ⊆ ⋃ j, B j)
    {k : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) :
    chartSobolevENorm V k 2 f ≤
      ((chartMultiIndices k).card : ℝ≥0∞) * ∑ j, chartSobolevENorm (B j) k 2 f := by
  obtain ⟨H, hH⟩ := hf
  have h1 := FloerModels.enorm_le_sum_eLpNorm hH
  refine h1.trans ?_
  have h2 : ∀ ab ∈ chartMultiIndices k,
      eLpNorm (H ab) 2 (volume.restrict V) ≤ ∑ j, chartSobolevENorm (B j) k 2 f := by
    intro ab hab
    have hVsub : V ⊆ ⋃ j, (V ∩ B j) := by
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hx)
      exact Set.mem_iUnion.2 ⟨j, hx, hj⟩
    have hsq : eLpNorm (H ab) 2 (volume.restrict V) ^ (2 : ℝ) ≤
        ∑ j, eLpNorm (H ab) 2 (volume.restrict (V ∩ B j)) ^ (2 : ℝ) := by
      have heq : ∀ S : Set PlaneCoord,
          eLpNorm (H ab) 2 (volume.restrict S) ^ (2 : ℝ) =
            ∫⁻ x in S, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := fun S => by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        rfl
      rw [heq V]
      simp_rw [heq]
      calc ∫⁻ x in V, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ x in ⋃ j ∈ (Finset.univ : Finset ι), (V ∩ B j), (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            refine lintegral_mono_set ?_
            intro x hx
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hVsub hx)
            exact Set.mem_biUnion (Finset.mem_univ j) hj
        _ ≤ ∑ j : ι, ∫⁻ x in V ∩ B j, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
            lintegral_biUnion_finset_le' _ _ _
    have hle_j : ∀ j, eLpNorm (H ab) 2 (volume.restrict (V ∩ B j)) ≤
        chartSobolevENorm (B j) k 2 f := by
      intro j
      have hHres := FloerLinearization.Continuity.Norms.TgtTail.jet_restrict
        (hV.inter (hB j)) hV Set.inter_subset_left hH
      have h3 := FloerModels.eLpNorm_jet_le_enorm (hV.inter (hB j))
        (fun cd hcd => (hHres cd hcd).1) hab
      exact h3.trans (FloerLinearization.Continuity.Norms.TgtTail.enorm_mono_set
        (hV.inter (hB j)) (hB j) Set.inter_subset_right f)
    have hsum_sq : ∑ j : ι, eLpNorm (H ab) 2 (volume.restrict (V ∩ B j)) ^ (2 : ℝ) ≤
        (∑ j : ι, chartSobolevENorm (B j) k 2 f) ^ (2 : ℝ) := by
      calc ∑ j : ι, eLpNorm (H ab) 2 (volume.restrict (V ∩ B j)) ^ (2 : ℝ)
          ≤ ∑ j : ι, chartSobolevENorm (B j) k 2 f ^ (2 : ℝ) :=
            Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hle_j j) (by norm_num)
        _ = ∑ j : ι, chartSobolevENorm (B j) k 2 f ^ (2 : ℕ) := by
            congr 1; ext j; exact ENNReal.rpow_two _
        _ ≤ (∑ j : ι, chartSobolevENorm (B j) k 2 f) ^ (2 : ℕ) := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [sq]
            exact mul_le_mul_left'
              (Finset.single_le_sum (f := fun i => chartSobolevENorm (B i) k 2 f)
                (fun _ _ => zero_le _) (Finset.mem_univ j)) _
        _ = (∑ j : ι, chartSobolevENorm (B j) k 2 f) ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
    have h4 := ENNReal.rpow_le_rpow (hsq.trans hsum_sq) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_one] at h4
  calc ∑ ab ∈ chartMultiIndices k, eLpNorm (H ab) 2 (volume.restrict V)
      ≤ ∑ _ab ∈ chartMultiIndices k, ∑ j, chartSobolevENorm (B j) k 2 f :=
        Finset.sum_le_sum h2
    _ = ((chartMultiIndices k).card : ℝ≥0∞) * ∑ j, chartSobolevENorm (B j) k 2 f := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Smooth composition continuity from `FloerLocalMultiplierContinuity` -/

theorem comp_enorm_tendsto {n m k : ℕ} (hk : 4 ≤ k)
    {U V : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    {W K : Set (ℝ × (Fin n → ℝ))} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (f₀ : PlaneCoord → Fin n → ℝ) (hf₀c : ContinuousOn f₀ U)
    (hf₀K : ∀ y ∈ U, (y 0, f₀ y) ∈ K)
    (hf₀s : ∀ i, IsChartSobolev U k 2 (fun y => f₀ y i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : PlaneCoord → Fin n → ℝ,
      ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i - f₀ y i)) ≤ ENNReal.ofReal η →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j - Φ (y 0, f₀ y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j - Φ (y 0, f₀ y) j)) <
        ENNReal.ofReal ε := by
  have hconst_sob : IsChartSobolev U k 2 (fun _ : PlaneCoord => (1 : ℝ)) :=
    Rows.Evaluations.isChartSobolev_of_smoothOn hU isOpen_univ hUc subset_closure
      (subset_univ _) (fun _ => contDiffOn_const) k
  have hconst_ne : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ)) ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU hconst_sob
  set M1 : ℝ := (chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ))).toReal + 1
  have hM1_pos : 0 < M1 := by dsimp [M1]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ)))]
  set R : ℝ≥0∞ := ∑ i, chartSobolevENorm U k 2 (fun y => f₀ y i)
  have hR_ne : R ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ =>
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU (hf₀s i)
  let Ψ : ℝ × (Fin n → ℝ) → (Fin 1 → ℝ) →L[ℝ] (Fin m → ℝ) :=
    fun z => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (Φ z)
  have hΨ : ContDiffOn ℝ ∞ Ψ W := by
    let B : (Fin m → ℝ) →L[ℝ] ((Fin 1 → ℝ) →L[ℝ] (Fin m → ℝ)) :=
      (ContinuousLinearMap.smulRightL ℝ (Fin 1 → ℝ) (Fin m → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
    exact B.contDiff.comp_contDiffOn hΦ
  obtain ⟨η, hη, hmult⟩ := FloerLinearization.Continuity.Norms.Mult.local_continuity
    n 1 m k hk U V hU hV hVU W K hW hK hKW Ψ hΨ R hR_ne (ε / (2 * M1)) (by positivity)
  refine ⟨η, hη, fun f hfc hfK hclose => ?_⟩
  obtain ⟨hsob, hbd⟩ := hmult f f₀ (fun _ _ => (1 : ℝ)) hfc hf₀c hfK hf₀K le_rfl hclose
    (fun _ => hconst_sob)
  have hval : ∀ y j, (Ψ (y 0, f y) - Ψ (y 0, f₀ y)) (fun _ => (1 : ℝ)) j =
      Φ (y 0, f y) j - Φ (y 0, f₀ y) j := fun y j => by
    simp [Ψ]
  simp_rw [hval] at hsob hbd
  refine ⟨hsob, lt_of_le_of_lt hbd ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h1le : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ)) ≤ ENNReal.ofReal M1 := by
    rw [← ENNReal.ofReal_toReal hconst_ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M1]; linarith)
  calc ENNReal.ofReal (ε / (2 * M1)) * chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ))
      ≤ ENNReal.ofReal (ε / (2 * M1)) * ENNReal.ofReal M1 := mul_le_mul_left' h1le _
    _ = ENNReal.ofReal (ε / (2 * M1) * M1) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (ε / 2) := by congr 1; field_simp [hM1_pos.ne']; ring
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

/-! ### Tail Sobolev helpers -/

theorem floerTailBound_mono_N {n k : ℕ} {δ N N' : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {B : ℝ≥0∞} (hNN' : N ≤ N') (h : FloerTailBound k δ N f B) :
    FloerTailBound k δ N' f B := by
  obtain ⟨G, hG, hlt⟩ := h
  have hstrip : endStrip N' ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNN' hy
  have hper : endPeriod N' ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNN'.trans hy.2.2⟩
  refine ⟨G, fun i ab hab => ?_, lt_of_le_of_lt ?_ hlt⟩
  · refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hstrip le_rfl)⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      hstrip (chartDirectionWord ab) _ _ (hG i ab hab).1
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ =>
      lintegral_mono_set hper

theorem floerTailBound_smul {n k : ℕ} {δ N : ℝ} {g : PlaneCoord → Fin n → ℝ}
    (hg : FloerTailBound k δ N g ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ, |c| < η →
      FloerTailBound k δ N (fun y => c • g y) (ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨G, hG, hlt⟩ := hg
  set I0 : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
  have hI0_ne : I0 ≠ ⊤ := hlt.ne
  set M : ℝ := I0.toReal + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := I0)]
  refine ⟨ε / Real.sqrt M, div_pos hε (Real.sqrt_pos.2 hM_pos), fun c hc => ?_⟩
  have hsmul_word : ∀ (w : List PlaneCoord) (f h : PlaneCoord → ℝ),
      chartWeakDerivWord (endStrip N) w f h →
      chartWeakDerivWord (endStrip N) w (fun y => c * f y) (fun y => c * h y) := by
    intro w
    induction w with
    | nil =>
      intro f h hfh
      filter_upwards [hfh] with y hy
      simp [hy]
    | cons v w ih =>
      intro f h ⟨h0, hw, hd⟩
      refine ⟨fun y => c * h0 y, ih f h0 hw, ?_⟩
      refine ⟨locallyIntegrableOn_const_mul c hd.1, locallyIntegrableOn_const_mul c hd.2.1, fun φ hφ => ?_⟩
      have h1 : (fun x => c * h0 x * fderiv ℝ φ x v) = fun x => c * (h0 x * fderiv ℝ φ x v) := by
        ext x; ring
      have h2 : (fun x => c * h x * φ x) = fun x => c * (h x * φ x) := by
        ext x; ring
      rw [h1, h2, integral_mul_left, integral_mul_left, hd.2.2 φ hφ, mul_neg]
  refine ⟨fun i ab y => c * G i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨hsmul_word _ _ _ (hG i ab hab).1, fun y => ?_, (hG i ab hab).2.2.const_mul c⟩
    show c * G i ab (y + planeDir 0) = c * G i ab y
    rw [(hG i ab hab).2.1 y]
  · have hsum_eq : (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((c * G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) =
        ENNReal.ofReal (c ^ 2) * I0 := by
      dsimp only [I0]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1; ring
    rw [hsum_eq, ← ENNReal.ofReal_toReal hI0_ne, ← ENNReal.ofReal_mul (sq_nonneg c)]
    refine (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 ?_
    have hc2 : c ^ 2 < ε ^ 2 / M := by
      have h1 : |c| ^ 2 < (ε / Real.sqrt M) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg c, div_pos hε (Real.sqrt_pos.2 hM_pos)]) hc
      rw [sq_abs, div_pow, Real.sq_sqrt hM_pos.le] at h1
      exact h1
    have hI0_lt : I0.toReal < M := by dsimp [M]; linarith
    calc c ^ 2 * I0.toReal ≤ c ^ 2 * M := mul_le_mul_of_nonneg_left hI0_lt.le (sq_nonneg c)
      _ < (ε ^ 2 / M) * M := mul_lt_mul_of_pos_right hc2 hM_pos
      _ = ε ^ 2 := div_mul_cancel₀ _ hM_pos.ne'

private theorem isChartTestFunction_mul_s {N : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction (endStrip N) φ) :
    IsChartTestFunction (endStrip N) (fun y => ψ (y 1) * φ y) := by
  have hcoord1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  refine ⟨fun m => ((hψ.comp hcoord1).of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
    hφ.2.1.mul_left, ?_⟩
  exact (tsupport_mul_subset_right (f := fun y : PlaneCoord => ψ (y 1)) (g := φ)).trans hφ.2.2

private theorem fderiv_s_apply {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : PlaneCoord) :
    fderiv ℝ (fun x : PlaneCoord => ψ (x 1)) y (planeDir 0) = 0 ∧
    fderiv ℝ (fun x : PlaneCoord => ψ (x 1)) y (planeDir 1) = deriv ψ (y 1) := by
  have h1 : HasFDerivAt (fun x : PlaneCoord => ψ (x 1))
      ((deriv ψ (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
    have hd : HasDerivAt ψ (deriv ψ (y 1)) (y 1) :=
      (hψ.differentiable (by simp)).differentiableAt.hasDerivAt
    have hproj : HasFDerivAt (fun x : PlaneCoord => x 1)
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    simpa [ContinuousLinearMap.smulRight_one_eq_iff] using hd.comp_hasFDerivAt y hproj
  rw [h1.fderiv]
  simp [planeDir]

private theorem chartWeakDeriv_mul_s_dir0 {N : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv (endStrip N) (planeDir 0) f g) :
    chartWeakDeriv (endStrip N) (planeDir 0) (fun y => ψ (y 1) * f y) (fun y => ψ (y 1) * g y) := by
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hψc : Continuous (fun y : PlaneCoord => ψ (y 1)) :=
    hψ.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  refine ⟨locallyIntegrableOn_continuousOn_mul_left hO hψc h.1,
    locallyIntegrableOn_continuousOn_mul_left hO hψc h.2.1, fun φ hφ => ?_⟩
  have htest := isChartTestFunction_mul_s hψ hφ
  have hstep := h.2.2 (fun y => ψ (y 1) * φ y) htest
  have hderiv : ∀ x, fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 0) =
      ψ (x 1) * fderiv ℝ φ x (planeDir 0) := by
    intro x
    have hψd : DifferentiableAt ℝ (fun y : PlaneCoord => ψ (y 1)) x :=
      ((hψ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).differentiable
        (by simp)).differentiableAt
    have hφd : DifferentiableAt ℝ φ x := ((hφ.1 1).differentiable le_rfl).differentiableAt
    rw [fderiv_mul hψd hφd]
    simp [(fderiv_s_apply hψ x).1]
  have heq1 : (∫ x in endStrip N, ψ (x 1) * f x * fderiv ℝ φ x (planeDir 0)) =
      ∫ x in endStrip N, f x * fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 0) := by
    refine setIntegral_congr_fun hO.measurableSet fun x _ => ?_
    rw [hderiv x]; ring
  have heq2 : (∫ x in endStrip N, ψ (x 1) * g x * φ x) =
      ∫ x in endStrip N, g x * (ψ (x 1) * φ x) := by
    refine setIntegral_congr_fun hO.measurableSet fun x _ => by ring
  rw [heq1, hstep, heq2]

private theorem chartWeakDeriv_mul_s_dir1 {N : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv (endStrip N) (planeDir 1) f g) :
    chartWeakDeriv (endStrip N) (planeDir 1)
      (fun y => ψ (y 1) * f y) (fun y => deriv ψ (y 1) * f y + ψ (y 1) * g y) := by
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hψc : Continuous (fun y : PlaneCoord => ψ (y 1)) :=
    hψ.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hdψc : Continuous (fun y : PlaneCoord => deriv ψ (y 1)) :=
    (contDiff_infty_iff_deriv.1 hψ).2.continuous.comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  refine ⟨locallyIntegrableOn_continuousOn_mul_left hO hψc h.1,
    (locallyIntegrableOn_continuousOn_mul_left hO hdψc h.1).add
      (locallyIntegrableOn_continuousOn_mul_left hO hψc h.2.1),
    fun φ hφ => ?_⟩
  have htest := isChartTestFunction_mul_s hψ hφ
  have hstep := h.2.2 (fun y => ψ (y 1) * φ y) htest
  have hderiv : ∀ x, fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1) =
      deriv ψ (x 1) * φ x + ψ (x 1) * fderiv ℝ φ x (planeDir 1) := by
    intro x
    have hψd : DifferentiableAt ℝ (fun y : PlaneCoord => ψ (y 1)) x :=
      ((hψ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).differentiable
        (by simp)).differentiableAt
    have hφd : DifferentiableAt ℝ φ x := ((hφ.1 1).differentiable le_rfl).differentiableAt
    rw [fderiv_mul hψd hφd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      (fderiv_s_apply hψ x).2]
    ring
  have hint_fφ : IntegrableOn (fun x => deriv ψ (x 1) * f x * φ x) (endStrip N) volume := by
    have h1 : IntegrableOn (fun x => f x * (deriv ψ (x 1) * φ x)) (endStrip N) volume := by
      have hK : IsCompact (tsupport (fun x => deriv ψ (x 1) * φ x)) :=
        hφ.2.1.mul_left.isCompact
      have hsub : tsupport (fun x => deriv ψ (x 1) * φ x) ⊆ endStrip N :=
        (tsupport_mul_subset_right (f := fun x : PlaneCoord => deriv ψ (x 1)) (g := φ)).trans hφ.2.2
      have hloc := h.1.mul_continuousOn (hdψc.mul (hφ.1 0).continuous).continuousOn hO.isLocallyClosed
      have hintK := hloc.integrableOn_compact_subset hsub hK
      refine (hintK.integrable_indicator hK.measurableSet).integrableOn.congr_fun ?_ hO.measurableSet
      intro x _
      by_cases hx : x ∈ tsupport (fun x => deriv ψ (x 1) * φ x)
      · simp [hx]
      · have h0 : deriv ψ (x 1) * φ x = 0 := by
          by_contra hne; exact hx (subset_closure hne)
        simp [hx, h0]
    refine h1.congr_fun (fun x _ => by ring) hO.measurableSet
  have hint_gφ : IntegrableOn (fun x => ψ (x 1) * g x * φ x) (endStrip N) volume := by
    have h1 : IntegrableOn (fun x => g x * (ψ (x 1) * φ x)) (endStrip N) volume := by
      have hK : IsCompact (tsupport (fun x => ψ (x 1) * φ x)) := htest.2.1.isCompact
      have hloc := h.2.1.mul_continuousOn (hψc.mul (hφ.1 0).continuous).continuousOn hO.isLocallyClosed
      have hintK := hloc.integrableOn_compact_subset htest.2.2 hK
      refine (hintK.integrable_indicator hK.measurableSet).integrableOn.congr_fun ?_ hO.measurableSet
      intro x _
      by_cases hx : x ∈ tsupport (fun x => ψ (x 1) * φ x)
      · simp [hx]
      · have h0 : ψ (x 1) * φ x = 0 := by
          by_contra hne; exact hx (subset_closure hne)
        simp [hx, h0]
    refine h1.congr_fun (fun x _ => by ring) hO.measurableSet
  have hint_fdφ : IntegrableOn (fun x => f x * fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1))
      (endStrip N) volume := by
    have hK : IsCompact (tsupport (fun x => fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1))) :=
      ((htest.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir 1)) rfl).isCompact
    have hsub : tsupport (fun x => fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1)) ⊆ endStrip N :=
      (tsupport_fderiv_apply_subset _ _).trans ((tsupport_fderiv_subset ℝ).trans htest.2.2)
    have hd_cont : Continuous (fun x => fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1)) :=
      (((htest.1 1).continuous_fderiv le_rfl).clm_apply continuous_const)
    have hloc := h.1.mul_continuousOn hd_cont.continuousOn hO.isLocallyClosed
    have hintK := hloc.integrableOn_compact_subset hsub hK
    refine (hintK.integrable_indicator hK.measurableSet).integrableOn.congr_fun ?_ hO.measurableSet
    intro x _
    by_cases hx : x ∈ tsupport (fun x => fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1))
    · simp [hx]
    · have h0 : fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1) = 0 := by
        by_contra hne; exact hx (subset_closure hne)
      simp [hx, h0]
  have heq_split : (∫ x in endStrip N, f x * fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1)) =
      (∫ x in endStrip N, deriv ψ (x 1) * f x * φ x) +
      (∫ x in endStrip N, ψ (x 1) * f x * fderiv ℝ φ x (planeDir 1)) := by
    have hcongr : (fun x => ψ (x 1) * f x * fderiv ℝ φ x (planeDir 1)) =
        fun x => f x * fderiv ℝ (fun y => ψ (y 1) * φ y) x (planeDir 1) -
          deriv ψ (x 1) * f x * φ x := by
      ext x; rw [hderiv x]; ring
    rw [hcongr, integral_sub hint_fdφ hint_fφ]
    ring
  have heq_rhs : (∫ x in endStrip N, (deriv ψ (x 1) * f x + ψ (x 1) * g x) * φ x) =
      (∫ x in endStrip N, deriv ψ (x 1) * f x * φ x) +
      (∫ x in endStrip N, g x * (ψ (x 1) * φ x)) := by
    have h1 : (fun x => (deriv ψ (x 1) * f x + ψ (x 1) * g x) * φ x) =
        fun x => deriv ψ (x 1) * f x * φ x + ψ (x 1) * g x * φ x := by ext x; ring
    rw [h1, integral_add hint_fφ hint_gφ]
    congr 1
    refine setIntegral_congr_fun hO.measurableSet fun x _ => by ring
  rw [heq_rhs]
  linarith

private theorem chartWeakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hK : IsCompact (tsupport φ) := hφ.2.1.isCompact
  have hKd : IsCompact (tsupport (fun x => fderiv ℝ φ x v)) :=
    ((hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl).isCompact
  have hsubd : tsupport (fun x => fderiv ℝ φ x v) ⊆ U :=
    (tsupport_fderiv_apply_subset φ v).trans ((tsupport_fderiv_subset ℝ).trans hφ.2.2)
  have hint : ∀ (h : PlaneCoord → ℝ) (hl : LocallyIntegrableOn h U volume)
      (χ : PlaneCoord → ℝ) (hχc : Continuous χ) (hχK : IsCompact (tsupport χ))
      (hχU : tsupport χ ⊆ U), IntegrableOn (fun x => h x * χ x) U volume := by
    intro h hl χ hχc hχK hχU
    have hintK := (hl.mul_continuousOn hχc.continuousOn hU.isLocallyClosed).integrableOn_compact_subset hχU hχK
    refine (hintK.integrable_indicator hχK.measurableSet).integrableOn.congr_fun ?_ hU.measurableSet
    intro x _
    by_cases hx : x ∈ tsupport χ
    · simp [hx]
    · simp [hx, image_eq_zero_of_nmem_tsupport hx]
  have hd_cont : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hi1 := hint f₁ h₁.1 _ hd_cont hKd hsubd
  have hi2 := hint f₂ h₂.1 _ hd_cont hKd hsubd
  have hj1 := hint g₁ h₁.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hj2 := hint g₂ h₂.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hlhs : (fun x => (f₁ x + f₂ x) * fderiv ℝ φ x v) =
      fun x => f₁ x * fderiv ℝ φ x v + f₂ x * fderiv ℝ φ x v := by ext x; ring
  have hrhs : (fun x => (g₁ x + g₂ x) * φ x) = fun x => g₁ x * φ x + g₂ x * φ x := by ext x; ring
  rw [hlhs, hrhs, integral_add hi1 hi2, integral_add hj1 hj2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

private theorem chartWeakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord}
    (c : ℝ) {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨locallyIntegrableOn_const_mul c h.1, locallyIntegrableOn_const_mul c h.2.1, fun φ hφ => ?_⟩
  have h1 : (fun x => c * f x * fderiv ℝ φ x v) = fun x => c * (f x * fderiv ℝ φ x v) := by
    ext x; ring
  have h2 : (fun x => c * g x * φ x) = fun x => c * (g x * φ x) := by ext x; ring
  rw [h1, h2, integral_mul_left, integral_mul_left, h.2.2 φ hφ, mul_neg]

private theorem chartWeakDeriv_zero_fun (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => 0) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

private theorem chartWeakDeriv_finset_sum {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) {v : PlaneCoord} {f g : ι → PlaneCoord → ℝ}
    (h : ∀ j ∈ s, chartWeakDeriv U v (f j) (g j)) :
    chartWeakDeriv U v (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, g j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using chartWeakDeriv_zero_fun U v
  | @insert a s ha ih =>
    have h1 : (fun y => ∑ j ∈ insert a s, f j y) = fun y => f a y + ∑ j ∈ s, f j y := by
      ext y; exact Finset.sum_insert ha
    have h2 : (fun y => ∑ j ∈ insert a s, g j y) = fun y => g a y + ∑ j ∈ s, g j y := by
      ext y; exact Finset.sum_insert ha
    rw [h1, h2]
    exact chartWeakDeriv_add hU (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem chartWeakDerivWord_unique_step {U : Set PlaneCoord} (hU : IsOpen U)
    {w : List PlaneCoord} {f g₁ g₂ : PlaneCoord → ℝ}
    (h1 : chartWeakDerivWord U w f g₁) (h2 : chartWeakDerivWord U w f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
    hU w f g₁ g₂ h1 h2

/-- Multiplying a `FloerTailBound` function by a smooth function `φ (y 1)` with bounded
derivatives of all orders preserves `FloerTailBound k δ N · ⊤`. -/
theorem floerTailBound_mul_smooth_s {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : FloerTailBound k δ N f ⊤)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m φ s‖ ≤ C) :
    FloerTailBound k δ N (fun y => φ (y 1) • f y) ⊤ := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G i (ab.1, ab.2 - j) y
  have hmem : ∀ a b : ℕ, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hab⟩
  have hstep1 : ∀ (i : Fin n) (b : ℕ), b + 1 ≤ k →
      chartWeakDeriv (endStrip N) (planeDir 1) (G i (0, b)) (G i (0, b + 1)) := by
    intro i b hb1
    have h1 := (hG i (0, b + 1) (hmem 0 (b + 1) (by omega))).1
    have h0 := (hG i (0, b) (hmem 0 b (by omega))).1
    change chartWeakDerivWord (endStrip N) (planeDir 1 :: List.replicate b (planeDir 1)) _ _ at h1
    obtain ⟨hmid, hw, hd⟩ := h1
    have hae : hmid =ᵐ[volume.restrict (endStrip N)] G i (0, b) :=
      chartWeakDerivWord_unique_step hO hw h0
    refine ⟨locallyIntegrableOn_congr_ae hd.1 hae, hd.2.1, fun ρ hρ => ?_⟩
    rw [← hd.2.2 ρ hρ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hstep0 : ∀ (i : Fin n) (a b : ℕ), a + 1 + b ≤ k →
      chartWeakDeriv (endStrip N) (planeDir 0) (G i (a, b)) (G i (a + 1, b)) := by
    intro i a b hab1
    have h1 := (hG i (a + 1, b) (hmem (a + 1) b (by omega))).1
    have h0 := (hG i (a, b) (hmem a b (by omega))).1
    change chartWeakDerivWord (endStrip N) (planeDir 0 :: chartDirectionWord (a, b)) _ _ at h1
    obtain ⟨hmid, hw, hd⟩ := h1
    have hae : hmid =ᵐ[volume.restrict (endStrip N)] G i (a, b) :=
      chartWeakDerivWord_unique_step hO hw h0
    refine ⟨locallyIntegrableOn_congr_ae hd.1 hae, hd.2.1, fun ρ hρ => ?_⟩
    rw [← hd.2.2 ρ hρ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hweak_b : ∀ (i : Fin n) (b : ℕ), b ≤ k →
      chartWeakDerivWord (endStrip N) (List.replicate b (planeDir 1))
        (fun y => φ (y 1) * f y i) (H i (0, b)) := by
    intro i b
    induction b with
    | zero =>
      intro _
      have h0 := (hG i (0, 0) (hmem 0 0 (Nat.zero_le k))).1
      filter_upwards [h0] with y hy
      simp [H, hy]
    | succ b ih =>
      intro hbk
      refine ⟨H i (0, b), ih (by omega), ?_⟩
      have hterm : ∀ j ∈ Finset.range (b + 1),
          chartWeakDeriv (endStrip N) (planeDir 1)
            (fun y => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j) y)
            (fun y => (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y +
              (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j + 1) y) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hψ : ContDiff ℝ ∞ (iteratedDeriv j φ) := contDiff_iteratedDeriv_infty hφ j
        have hd := chartWeakDeriv_const_mul (Nat.choose b j : ℝ)
          (chartWeakDeriv_mul_s_dir1 hψ (hstep1 i (b - j) (by omega)))
        have hderiv_eq : deriv (iteratedDeriv j φ) = iteratedDeriv (j + 1) φ :=
          iteratedDeriv_succ.symm
        have hl : (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G i (0, b - j) y)) =
            fun y => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j) y := by
          ext y; ring
        have hr : (fun y => (Nat.choose b j : ℝ) *
            (deriv (iteratedDeriv j φ) (y 1) * G i (0, b - j) y +
              iteratedDeriv j φ (y 1) * G i (0, b - j + 1) y)) =
            fun y => (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y +
              (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j + 1) y := by
          ext y; rw [hderiv_eq]; ring
        rw [← hl, ← hr]
        exact hd
      have hsum := chartWeakDeriv_finset_sum (Finset.range (b + 1)) hO hterm
      have heq : (fun y => ∑ j ∈ Finset.range (b + 1),
          ((Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y +
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j + 1) y)) =
          H i (0, b + 1) := by
        ext y
        simp only [H, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ' (f := fun j =>
          (Nat.choose (b + 1) j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b + 1 - j) y)]
        rw [Finset.sum_range_succ' (f := fun j =>
          (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (0, b - j + 1) y)]
        rw [Finset.sum_range_succ (f := fun j =>
          (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y)]
        have hsum_mid : (∑ j ∈ Finset.range b,
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y) +
          (∑ j ∈ Finset.range b,
            (Nat.choose b (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - (j + 1) + 1) y) =
          ∑ j ∈ Finset.range b,
            (Nat.choose (b + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b - j) y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j < b := Finset.mem_range.1 hj
          have hsub : b - (j + 1) + 1 = b - j := by omega
          rw [hsub, Nat.choose_succ_succ]
          push_cast; ring
        rw [Finset.sum_range_succ (f := fun j =>
          (Nat.choose (b + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G i (0, b + 1 - (j + 1)) y)]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero,
          Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
        linarith
      rwa [heq] at hsum
  have hweak_ab : ∀ (i : Fin n) (a b : ℕ), a + b ≤ k →
      chartWeakDerivWord (endStrip N) (chartDirectionWord (a, b))
        (fun y => φ (y 1) * f y i) (H i (a, b)) := by
    intro i a b
    induction a with
    | zero => exact fun hbk => hweak_b i b (by omega)
    | succ a ih =>
      intro hab
      change chartWeakDerivWord (endStrip N) (planeDir 0 :: chartDirectionWord (a, b)) _ _
      refine ⟨H i (a, b), ih (by omega), ?_⟩
      refine chartWeakDeriv_finset_sum (Finset.range (b + 1)) hO fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hψ : ContDiff ℝ ∞ (iteratedDeriv j φ) := contDiff_iteratedDeriv_infty hφ j
      have hd := chartWeakDeriv_const_mul (Nat.choose b j : ℝ)
        (chartWeakDeriv_mul_s_dir0 hψ (hstep0 i a (b - j) (by omega)))
      have hl : (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G i (a, b - j) y)) =
          fun y => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y := by
        ext y; ring
      have hr : (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G i (a + 1, b - j) y)) =
          fun y => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a + 1, b - j) y := by
        ext y; ring
      rwa [hl, hr] at hd
  refine ⟨H, fun i ab hab => ?_, ?_⟩
  · have hab_le : ab.1 + ab.2 ≤ k := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab; exact hab.2
    refine ⟨hweak_ab i ab.1 ab.2 hab_le, fun y => ?_, ?_⟩
    · have hy1 : (y + planeDir 0) 1 = y 1 := by
        simp [planeDir]
      simp only [H, hy1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [(hG i (ab.1, ab.2 - j) (hmem ab.1 (ab.2 - j) (by omega))).2.1 y]
    · refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hψc : Continuous (fun y : PlaneCoord =>
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1)) :=
        continuous_const.mul ((contDiff_iteratedDeriv_infty hφ j).continuous.comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      exact hψc.aestronglyMeasurable.mul (hG i (ab.1, ab.2 - j) (hmem ab.1 (ab.2 - j) (by omega))).2.2
  · choose C hC using hb
    have hfin_G : ∀ i ab, ab ∈ chartMultiIndices k →
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      intro i ab hab
      have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ ab' ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hlt
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hab_le : ab.1 + ab.2 ≤ k := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab; exact hab.2
    let M : ℝ := (ab.2 + 1 : ℝ) *
      ∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2
    have hM_nn : 0 ≤ M := by
      dsimp [M]; positivity
    have hpw : ∀ y : PlaneCoord,
        ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ∑ j ∈ Finset.range (ab.2 + 1),
            ENNReal.ofReal (((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2)) *
              ENNReal.ofReal ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
        (f := fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G i (ab.1, ab.2 - j) y)
      rw [Finset.card_range] at hcs
      have hexp : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
      have h1 : (H i ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
          ∑ j ∈ Finset.range (ab.2 + 1),
            ((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2) *
              ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        calc (H i ab y) ^ 2 * Real.exp (2 * δ * y 1)
            ≤ ((ab.2 + 1 : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
                ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G i (ab.1, ab.2 - j) y) ^ 2) *
                Real.exp (2 * δ * y 1) := by
              exact mul_le_mul_of_nonneg_right (by simpa [H] using hcs) hexp
          _ = ∑ j ∈ Finset.range (ab.2 + 1),
                ((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2) *
                  ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j ∈ Finset.range (ab.2 + 1),
                ((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2) *
                  ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hCj : |iteratedDeriv j φ (y 1)| ≤ max (C j) 0 :=
                (hC j (y 1)).trans (le_max_left _ _)
              have hsq_le : ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 ≤
                  ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2 := by
                rw [mul_pow, mul_pow]
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (iteratedDeriv j φ (y 1)), le_max_right (C j) 0]) hCj
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_le (by positivity))
                (mul_nonneg (sq_nonneg _) hexp)
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (ab.2 + 1),
            ENNReal.ofReal (((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2)) *
              ENNReal.ofReal ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          lintegral_mono hpw
      _ = ∑ j ∈ Finset.range (ab.2 + 1),
            ENNReal.ofReal (((ab.2 + 1 : ℝ) * ((Nat.choose ab.2 j : ℝ) * max (C j) 0) ^ 2)) *
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, ab.2 - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [lintegral_finset_sum']
          · refine Finset.sum_congr rfl fun j _ =>
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · intro j hj
            have hjb : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have hae_sub : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
              refine Measure.restrict_mono_ae ?_
              have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
                have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
                    (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -N]) ⁻¹'
                      (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
                  ext y; simp [add_neg_eq_zero]
                rw [htr, measure_preimage_add_right]
                refine Measure.addHaar_submodule volume _ fun htop => ?_
                have hmem1 : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
                  rw [htop]; trivial
                simp [planeDir] at hmem1
              filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyP
              exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)
            have hgm := (hG i (ab.1, ab.2 - j) (hmem ab.1 (ab.2 - j) (by omega))).2.2.mono_measure hae_sub
            have hexpm : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
              Real.continuous_exp.comp (continuous_const.mul
                (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
            exact (((hgm.pow 2).mul hexpm.aestronglyMeasurable).aemeasurable.ennreal_ofReal).const_mul _
      _ < ⊤ := by
          refine ENNReal.sum_lt_top.2 fun j hj => ?_
          have hjb : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (hfin_G i (ab.1, ab.2 - j) (hmem ab.1 (ab.2 - j) (by omega)))

/-- Any function satisfying `FloerTailBound k δ N f ⊤` with `0 ≤ δ, 0 ≤ N` belongs to
`W^{k,2}(U)` on every bounded open set `U` whose closure lies in `endStrip N`. -/
theorem isChartSobolev_of_tail {n k : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : FloerTailBound k δ N f ⊤)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUN : closure U ⊆ endStrip N) (i : Fin n) :
    IsChartSobolev U k 2 (fun y => f y i) := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hUU : U ⊆ endStrip N := subset_closure.trans hUN
  -- Bound `y 0` on `closure U` by `[-M, M]` for a natural number `M`.
  obtain ⟨B, hB⟩ := hUc.isBounded.subset_closedBall (0 : PlaneCoord)
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 1)
  have hcov : U ⊆ ⋃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N := by
    intro y hy
    have hyB : ‖y‖ ≤ B := mem_closedBall_zero_iff.1 (hB (subset_closure hy))
    have hy0 : |y 0| ≤ B := by
      have := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y
      simpa [EuclideanSpace.inner_single_left] using this.trans (by simpa using hyB)
    have hyN : N ≤ y 1 := (hUU hy).le
    set m : ℤ := ⌊y 0⌋
    have hm_le : (m : ℝ) ≤ y 0 := Int.floor_le (y 0)
    have hm_lt : y 0 < (m : ℝ) + 1 := Int.lt_floor_add_one (y 0)
    have hm_mem : m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]
      have hB1 : B ≤ (M : ℝ) := (le_max_left B 1).trans hM
      have h1 : -(M : ℝ) ≤ y 0 := by linarith [(abs_le.1 hy0).1]
      have h2 : y 0 ≤ (M : ℝ) := by linarith [(abs_le.1 hy0).2]
      constructor
      · exact Int.le_floor.2 (by exact_mod_cast h1)
      · exact_mod_cast (show (m : ℝ) ≤ (M : ℝ) by linarith)
    refine Set.mem_biUnion hm_mem ?_
    refine ⟨y - (m : ℝ) • planeDir 0, ?_, sub_add_cancel _ _⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.sub_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one]; linarith
    · simp only [PiLp.sub_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one]; linarith
    · simp only [PiLp.sub_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
        Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]; exact hyN
  refine ⟨G i, fun ab hab => ?_⟩
  refine ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
    hU hO hUU (chartDirectionWord ab) _ _ (hG i ab hab).1, ?_⟩
  have hmeas : AEStronglyMeasurable (G i ab) (volume.restrict U) :=
    (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hUU le_rfl)
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hper_fin : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
    have h1 := Finset.single_le_sum
      (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) hab
    have h2 := Finset.single_le_sum
      (f := fun i' => ∑ ab' ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (h1.trans h2) hlt
  have hper_sq : ∀ m : ℤ,
      ∫⁻ y in (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
        (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro m
    have hadd : (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N =
        (fun y : PlaneCoord => y + (-(m : ℝ)) • planeDir 0) ⁻¹' endPeriod N := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [add_assoc, ← add_smul] using hx
      · intro hy
        exact ⟨y + (-(m : ℝ)) • planeDir 0, hy, by simp [add_assoc, ← add_smul]⟩
    rw [hadd]
    have hshift : ∫⁻ y in (fun y : PlaneCoord => y + (-(m : ℝ)) • planeDir 0) ⁻¹' endPeriod N,
        (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
        ∫⁻ y in endPeriod N, (‖G i ab (y + (m : ℝ) • planeDir 0)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      have := lintegral_add_right_eq_self (μ := volume)
        (f := (endPeriod N).indicator fun y => (‖G i ab (y + (m : ℝ) • planeDir 0)‖₊ : ℝ≥0∞) ^ (2 : ℝ))
        ((-(m : ℝ)) • planeDir 0)
      rw [← lintegral_indicator, ← lintegral_indicator]
      · rw [← this]
        refine lintegral_congr fun y => ?_
        have hsub : y + (-(m : ℝ)) • planeDir 0 + (m : ℝ) • planeDir 0 = y := by
          simp [add_assoc, ← add_smul]
        simp only [Set.indicator, hsub]
        rfl
      · exact ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet))
      · exact ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet)).preimage
          (measurable_id.add_const _)
    rw [hshift]
    have hper_m : ∀ y, G i ab (y + (m : ℝ) • planeDir 0) = G i ab y := by
      intro y
      rw [Int.cast_smul_eq_zsmul ℝ m (planeDir 0)]
      exact (hG i ab hab).2.1.zsmul m y
    refine setLIntegral_mono'
      ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet))
      fun y hy => ?_
    rw [hper_m y]
    rw [show (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((G i ab y) ^ 2) by
      rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      congr 1; simp [sq_abs]]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp1 : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
    nlinarith [sq_nonneg (G i ab y)]
  refine ne_of_lt ?_
  calc ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
      ≤ ∫⁻ y in ⋃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
          (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_set hcov
    _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∫⁻ y in (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
            (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_biUnion_finset_le' _ _ _
    _ ≤ ∑ _m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.sum_le_sum fun m _ => hper_sq m
    _ < ⊤ := ENNReal.sum_lt_top.2 fun _ _ => hper_fin

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
