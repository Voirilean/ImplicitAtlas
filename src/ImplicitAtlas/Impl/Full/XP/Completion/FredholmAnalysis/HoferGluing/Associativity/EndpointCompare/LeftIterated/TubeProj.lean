import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order

/-!
# Tube Projection and Weighted Tail Estimates for Left-Iterated Gluing

Proves `ImplicitAtlas.Full.EL.FloerGluingAssoc.EndpointLeftIterTubeProjBundle`
(`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L_ITER_TUBE`):
1. `crossProjDs_neg_to_pos`: bounded cross-neck projection operator `K : m₁.W →L[ℝ] m₂.Y`
   with exponential decay `‖K‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S))`.
2. `crossProjDs_pos_to_neg`: symmetric cross-neck projection operator `K : m₂.W →L[ℝ] m₁.Y`
   with the same exponential decay.
3. `selfTailProjDs_tendsto_zero`: vanishing of the self-tail `endpointProjDs` cutoff in `m.Y`
   as the axial cutoff position `c → ∞`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.TubeProj

open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime AlmostComplexStructure)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge (jField jField_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (isLocalSobolev_shiftCutoff isLocalSobolev_neg)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (isChartSobolev_mono_order)

attribute [-instance]
  TopologicalSpace.NoetherianSpace.compactSpace
  AlexandrovDiscrete.toLocallyCompactSpace
  Scott.topologicalSpace
  FloerTransport.instW FloerTransport.instSW
  FloerTransport.instY FloerTransport.instSY
  FloerTransport.completeW FloerTransport.completeY

/-! ### Section 1: Pure `endpointProjDs` Algebra -/

section EndpointProjDsAlg

private lemma endpointProjDs_apply {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord)
    (ξ : TangentSpace T.I (q.loop (y 0 : FloerTime))) (v : PlaneCoord) :
    endpointProjDs q Jq y ξ v =
      (1 / 2 : ℝ) • (v 1 • ξ - v 0 • Jq.endo (q.loop (y 0 : FloerTime)) ξ) := by
  simp [endpointProjDs]

private lemma endpointProjDs_dir1 {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (ξ : T.E) :
    endpointProjDs q Jq y ξ (planeDir 1) = (1 / 2 : ℝ) • ξ := by
  rw [endpointProjDs_apply]
  simp [planeDir]

private lemma endpointProjDs_dir0 {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (ξ : T.E) :
    endpointProjDs q Jq y ξ (planeDir 0) =
      (-(1 / 2 : ℝ)) • Jq.endo (q.loop (y 0 : FloerTime)) ξ := by
  rw [endpointProjDs_apply]
  simp [planeDir, neg_smul]

private lemma endpointProjDs_add {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (ξ₁ ξ₂ : T.E) :
    endpointProjDs q Jq y (ξ₁ + ξ₂) =
      endpointProjDs q Jq y ξ₁ + endpointProjDs q Jq y ξ₂ := by
  ext v
  simp only [ContinuousLinearMap.add_apply, endpointProjDs_apply, map_add, smul_add]
  module

private lemma endpointProjDs_smul {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (a : ℝ) (ξ : T.E) :
    endpointProjDs q Jq y (a • ξ) = a • endpointProjDs q Jq y ξ := by
  ext v
  simp only [ContinuousLinearMap.smul_apply, endpointProjDs_apply, _root_.map_smul,
    smul_sub, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma endpointProjDs_antiLinear_pt {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (ξ : T.E) (v : PlaneCoord) :
    endpointProjDs q Jq y ξ (planeRot v) =
      -Jq.endo (q.loop (y 0 : FloerTime)) (endpointProjDs q Jq y ξ v) := by
  have hr0 : (planeRot v) 0 = v 1 := by simp [planeRot, planeDir]
  have hr1 : (planeRot v) 1 = -(v 0) := by simp [planeRot, planeDir]
  rw [endpointProjDs_apply, endpointProjDs_apply, hr0, hr1]
  simp only [_root_.map_smul, map_sub, Jq.sq, neg_smul, smul_neg]
  module

private lemma floerTime_add_one (t : ℝ) : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) := by
  rw [QuotientAddGroup.eq]
  change -(t + 1) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
  exact ⟨-1, by simp⟩

private lemma endpointProjDs_add_planeDir0 {T : FloerTarget} (q : FloerEnd T)
    (Jq : AlmostComplexStructure T.I T.M) (y : PlaneCoord) (ξ : T.E) :
    endpointProjDs q Jq (y + planeDir 0) ξ = endpointProjDs q Jq y ξ := by
  ext v
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  rw [endpointProjDs_apply, endpointProjDs_apply, h0, floerTime_add_one]

private def projDsFiberCLM {T : FloerTarget} (r : FloerEnd T)
    (Jr : AlmostComplexStructure T.I T.M) (t : FloerTime) (d : Fin 2) :
    TangentSpace T.I (r.loop t) →L[ℝ] TangentSpace T.I (r.loop t) :=
  if d = 1 then
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace T.I (r.loop t))
  else
    (-(1 / 2 : ℝ)) • Jr.endo (r.loop t)

private lemma endpointProjDs_eq_fiberCLM {T : FloerTarget} (r : FloerEnd T)
    (Jr : AlmostComplexStructure T.I T.M) (y : PlaneCoord)
    (v : TangentSpace T.I (r.loop (y 0 : FloerTime))) (d : Fin 2) :
    endpointProjDs r Jr y v (planeDir d) = projDsFiberCLM r Jr (y 0 : FloerTime) d v := by
  fin_cases d <;> dsimp
  · rw [endpointProjDs_dir0]; simp [projDsFiberCLM]
  · rw [endpointProjDs_dir1]; simp [projDsFiberCLM]

end EndpointProjDsAlg

/-! ### Section 2: Smooth Cutoff & Derivative Bounds -/

section CutoffHelpers

private lemma contDiff_iteratedDeriv_infty'' {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (iteratedDeriv j φ)
  | 0 => by simpa [iteratedDeriv_zero] using hφ
  | j + 1 => by
    rw [iteratedDeriv_succ]
    have h1 := contDiff_iteratedDeriv_infty'' hφ j
    exact (contDiff_infty_iff_deriv.mp h1).2

private lemma iterDeriv_eq_zero_of_eq_zero_on {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h0 : ∀ t ∈ S, φ t = 0) : ∀ (j : ℕ) (t : ℝ), t ∈ S → iteratedDeriv j φ t = 0
  | 0, t, ht => by simpa [iteratedDeriv_zero] using h0 t ht
  | j + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hS.mem_nhds ht) fun s hs =>
        iterDeriv_eq_zero_of_eq_zero_on hS h0 j s hs
    rw [hev.deriv_eq, deriv_const]

private lemma psi_eq_zero_of_not_Ioo {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0) {s : ℝ}
    (hs : s ≤ 0 ∨ 1 ≤ s) : ψ s = 0 := by
  rcases hs with hle | hge
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hψ_supp s (fun h => not_lt.mpr h.1 hlt)
    · have hlim : Tendsto (fun n : ℕ => ψ (-((n : ℝ) + 1)⁻¹)) atTop (𝓝 (ψ 0)) := by
        have h1 : Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.neg
        exact hψ.continuous.continuousAt.tendsto.comp h1
      have hconst : (fun n : ℕ => ψ (-((n : ℝ) + 1)⁻¹)) = fun _ => (0 : ℝ) := by
        ext n
        exact hψ_supp _ (fun h => by
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith [h.1])
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rcases lt_or_eq_of_le hge with hlt | rfl
    · exact hψ_supp s (fun h => not_lt.mpr h.2 hlt)
    · have hlim : Tendsto (fun n : ℕ => ψ (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (ψ 1)) := by
        have h1 : Tendsto (fun n : ℕ => 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        exact hψ.continuous.continuousAt.tendsto.comp h1
      have hconst : (fun n : ℕ => ψ (1 + ((n : ℝ) + 1)⁻¹)) = fun _ => (0 : ℝ) := by
        ext n
        exact hψ_supp _ (fun h => by
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith [h.2])
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma exists_psi_deriv_bound (m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j ψ t| ≤ B := by
  have hbd : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ t : ℝ, |iteratedDeriv j ψ t| ≤ Bj := by
    intro j
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (contDiff_iteratedDeriv_infty'' hψ j).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have h1 : |iteratedDeriv j ψ t| ≤ B := by
        simpa only [Real.norm_eq_abs] using hB t ht
      exact h1.trans (le_max_left _ _)
    · have hout : t ∈ {s : ℝ | s < 0 ∨ 1 < s} := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        exact ht
      have h0 := iterDeriv_eq_zero_of_eq_zero_on (isOpen_Iio.union isOpen_Ioi)
        (fun s hs => hψ_supp s (fun h => by
          rcases hs with h1 | h2
          · exact absurd h.1 (not_le.mpr h1)
          · exact absurd h.2 (not_le.mpr h2))) j t hout
      rw [h0, abs_zero]; exact le_max_right _ _
  choose Bj hBj_nn hBj using hbd
  refine ⟨∑ j ∈ Finset.range (m + 1), Bj j, Finset.sum_nonneg fun j _ => hBj_nn j, fun j hj t => ?_⟩
  exact (hBj j t).trans
    (Finset.single_le_sum (fun i _ => hBj_nn i) (Finset.mem_range.mpr (by omega)))

private lemma iteratedDeriv_comp_add (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun s => f (s + c)) t = iteratedDeriv j f (t + c)
  | 0, t => by simp [iteratedDeriv_zero]
  | j + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s => f (s + c)) = fun s => iteratedDeriv j f (s + c) :=
      funext (iteratedDeriv_comp_add f hf c j)
    rw [hfun]
    have h1 : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) (t + c)) (t + c) :=
      ((contDiff_iteratedDeriv_infty'' hf j).differentiable (by simp) (t + c)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
    simpa only [mul_one] using (h1.comp t h2).deriv

end CutoffHelpers

/-! ### Section 3: Pure Weak-Derivative and Weighted Tail Norm Estimates -/

section PureTail

attribute [-instance]
  FloerModelledDatum.instW FloerModelledDatum.instSW
  FloerModelledDatum.instY FloerModelledDatum.instSY
  FloerModelledDatum.completeW FloerModelledDatum.completeY
  FloerTarget.group FloerTarget.space FloerTarget.topB
  FloerTarget.top FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

private lemma weakDeriv_congr_both'' {U : Set PlaneCoord} {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  have loc_congr : ∀ {a b : PlaneCoord → ℝ}, a =ᵐ[volume.restrict U] b →
      LocallyIntegrableOn a U volume → LocallyIntegrableOn b U volume := fun hab ha x hx => by
    obtain ⟨s, hs, hint⟩ := ha x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr_fun_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hab)⟩
  refine ⟨loc_congr hf h.1, loc_congr hg h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, f' y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    integral_congr_ae (hf.mono fun y hy => by dsimp only; rw [hy])
  have e2 : (∫ y in U, g' y * φ y) = ∫ y in U, g y * φ y :=
    integral_congr_ae (hg.mono fun y hy => by dsimp only; rw [hy])
  rw [e1, e2]
  exact h.2.2 φ hφ

private lemma weakDeriv_zero' (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

private lemma weakDeriv_mul_smooth_axis' {U : Set PlaneCoord} (hU : IsOpen U) (d : Fin 2)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have loc_mul : ∀ {c : PlaneCoord → ℝ} {h : PlaneCoord → ℝ}, Continuous c →
      LocallyIntegrableOn h U volume → LocallyIntegrableOn (fun y => c y * h y) U volume := by
    intro c h hc hh
    exact (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc =>
      (hh.integrableOn_compact_subset hK hKc).continuousOn_mul hc.continuousOn hKc
  have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
    intro y
    have h1 : HasDerivAt a (deriv a (y 1)) (y 1) :=
      (ha.differentiable (by simp) (y 1)).hasDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have hc := h1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      convert hc using 1
      ext v; simp [mul_comm]
    rw [h2.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume :=
    loc_mul ha_pl.continuous hfg.1
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) else 0) * f y) U volume := by
    split_ifs
    · exact loc_mul hda_c hfg.1
    · simp only [zero_mul]; exact locallyIntegrableOn_zero
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (loc_mul ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact loc_mul hda_c hfg.1
    · exact locallyIntegrableOn_zero
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) :=
    ⟨fun m => (ha_pl.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => a (y 1)) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
      (if d = 1 then deriv a (y 1) else 0) * φ y := by
    intro y
    have hda' : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        (fderiv ℝ (fun z : PlaneCoord => a (z 1)) y) y :=
      (ha_pl.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := congrArg (fun L => L (planeDir d)) (hda'.mul hdφ').fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfd y] at hmul
    linarith
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU (loc_mul ha_pl.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i3 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    split_ifs <;> ring
  rw [hadd]
  linarith

private lemma volume_line_eq_zero (c : ℝ) : volume ({y : PlaneCoord | y 1 = c} : Set PlaneCoord) = 0 := by
  have htr : ({y : PlaneCoord | y 1 = c} : Set PlaneCoord) =
      (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -c]) ⁻¹'
        (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
    ext y; simp [add_neg_eq_zero]
  rw [htr, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hmem1 : planeDir 1 ∈
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
    rw [htop]; trivial
  simp [planeDir] at hmem1

private lemma isOpen_endStrip' (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous

private lemma measurableSet_endPeriod' (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet)

private lemma endPeriod_ae_le_endStrip (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.restrict_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero N)] with y hy hyP
  exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)

private lemma chartWeakDerivWord_congr_left {U : Set PlaneCoord} :
    ∀ (w : List PlaneCoord) {f f' g : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] f' → chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, _, _, hff', h => hff'.symm.trans h
  | _ :: w, _, _, _, hff', ⟨k, hk, hd⟩ => ⟨k, chartWeakDerivWord_congr_left w hff' hk, hd⟩

private lemma chartWeakDeriv_smul' {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  have hcm : ∀ {a : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      LocallyIntegrableOn (fun y => c * a y) U volume := fun ha x hx =>
    let ⟨s, hs, hint⟩ := ha x hx
    ⟨s, hs, hint.const_mul c⟩
  refine ⟨hcm h.1, hcm h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, (c * f y) * fderiv ℝ φ y v) = c * ∫ y in U, f y * fderiv ℝ φ y v := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  have e2 : (∫ y in U, (c * g y) * φ y) = c * ∫ y in U, g y * φ y := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  rw [e1, e2, h.2.2 φ hφ, mul_neg]

private lemma chartWeakDeriv_add' {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hts_c : IsCompact (tsupport φ) := hφ.2.1
  have hts_sub : tsupport φ ⊆ U := hφ.2.2
  have hφ_c : Continuous φ := (hφ.1 0).continuous
  have hdφ_c : Continuous (fun y => fderiv ℝ φ y v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have int_mul_supp : ∀ {a b : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      Continuous b → (∀ y, y ∉ tsupport φ → b y = 0) →
      IntegrableOn (fun y => a y * b y) U volume := by
    intro a b ha hb h0
    have hint_ts : IntegrableOn (fun y => a y * b y) (tsupport φ) volume :=
      (ha.integrableOn_compact_subset hts_sub hts_c).mul_continuousOn hb.continuousOn hts_c
    have hint_c : IntegrableOn (fun y => a y * b y) (tsupport φ)ᶜ volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun y hy => by simp [h0 y hy]) (isClosed_tsupport φ).isOpen_compl.measurableSet
    exact (hint_ts.union hint_c).mono_set fun y _ => by
      by_cases hy : y ∈ tsupport φ
      · exact Or.inl hy
      · exact Or.inr hy
  have h0φ : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have h0dφ : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := fun y hy => by
    have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isClosed_tsupport φ |>.isOpen_compl.mem_nhds hy) fun z hz =>
        image_eq_zero_of_nmem_tsupport hz
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hi1 := int_mul_supp h₁.1 hdφ_c h0dφ
  have hi2 := int_mul_supp h₂.1 hdφ_c h0dφ
  have hj1 := int_mul_supp h₁.2.1 hφ_c h0φ
  have hj2 := int_mul_supp h₂.2.1 hφ_c h0φ
  have e1 : (∫ y in U, (f₁ y + f₂ y) * fderiv ℝ φ y v) =
      (∫ y in U, f₁ y * fderiv ℝ φ y v) + ∫ y in U, f₂ y * fderiv ℝ φ y v := by
    simp_rw [add_mul]; exact integral_add hi1 hi2
  have e2 : (∫ y in U, (g₁ y + g₂ y) * φ y) =
      (∫ y in U, g₁ y * φ y) + ∫ y in U, g₂ y * φ y := by
    simp_rw [add_mul]; exact integral_add hj1 hj2
  rw [e1, e2, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

private lemma chartWeakDeriv_finset_sum {U : Set PlaneCoord} {v : PlaneCoord}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using weakDeriv_zero' U v
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using chartWeakDeriv_add' h1 h2

private lemma floerTailJet_unique {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) (hG' : FloerTailJet k N f G') :
    floerTailJetPow k δ N G = floerTailJetPow k δ N G' := by
  unfold floerTailJetPow
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab hab => ?_
  have hae_s : G i ab =ᵐ[volume.restrict (endStrip N)] G' i ab :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      (isOpen_endStrip' N) (chartDirectionWord ab) _ _ _ (hG i ab hab).1 (hG' i ab hab).1
  have hae_p : G i ab =ᵐ[volume.restrict (endPeriod N)] G' i ab :=
    ae_mono (endPeriod_ae_le_endStrip N) hae_s
  refine lintegral_congr_ae ?_
  filter_upwards [hae_p] with y hy
  rw [hy]

private lemma floerTailNorm_eq_jet {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet k N f G) :
    floerTailNorm k δ N f = ((floerTailJetPow k δ N G) ^ (1 / 2 : ℝ)).toReal := by
  unfold floerTailNorm
  have hinf : (⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet k N f G'),
      floerTailJetPow k δ N G') = floerTailJetPow k δ N G := by
    refine le_antisymm (iInf₂_le G hG) ?_
    refine le_iInf₂ fun G' hG' => (floerTailJet_unique hG hG').le
  rw [hinf]

private lemma floerTailNorm_nonneg {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ} :
    0 ≤ floerTailNorm k δ N f :=
  ENNReal.toReal_nonneg

private lemma isFloerTail_zero' {n : ℕ} (k : ℕ) (δ N : ℝ) :
    IsFloerTail k δ N (fun _ => (0 : Fin n → ℝ)) := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ?_, by simp [floerTailJetPow]⟩
  have hw : ∀ w : List PlaneCoord,
      chartWeakDerivWord (endStrip N) w (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
    intro w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons v w ih => exact ⟨fun _ => 0, ih, weakDeriv_zero' _ v⟩
  exact ⟨hw _, fun _ => rfl, aestronglyMeasurable_const⟩

private lemma floerTailNorm_zero' {n : ℕ} (k : ℕ) (δ N : ℝ) :
    floerTailNorm k δ N (fun _ => (0 : Fin n → ℝ)) = 0 := by
  obtain ⟨G, hG, _⟩ := isFloerTail_zero' (n := n) k δ N
  have hG0 : FloerTailJet k N (fun _ => (0 : Fin n → ℝ)) (fun _ _ _ => 0) := by
    intro i ab _
    have hw : ∀ w : List PlaneCoord,
        chartWeakDerivWord (endStrip N) w (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
      intro w
      induction w with
      | nil => exact EventuallyEq.rfl
      | cons v w ih => exact ⟨fun _ => 0, ih, weakDeriv_zero' _ v⟩
    exact ⟨hw _, fun _ => rfl, aestronglyMeasurable_const⟩
  rw [floerTailNorm_eq_jet hG0]
  have hpow : floerTailJetPow (n := n) k δ N (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [floerTailJetPow]
  rw [hpow]
  simp

private lemma floerTailNorm_congr_ae {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g) :
    (IsFloerTail k δ N f ↔ IsFloerTail k δ N g) ∧
      floerTailNorm k δ N f = floerTailNorm k δ N g := by
  have hjet : ∀ G, FloerTailJet k N f G ↔ FloerTailJet k N g G := fun G => by
    constructor <;> intro h i ab hab
    · exact ⟨chartWeakDerivWord_congr_left _ (hfg.mono fun y hy => congrFun hy i) (h i ab hab).1,
        (h i ab hab).2.1, (h i ab hab).2.2⟩
    · exact ⟨chartWeakDerivWord_congr_left _ (hfg.symm.mono fun y hy => congrFun hy i) (h i ab hab).1,
        (h i ab hab).2.1, (h i ab hab).2.2⟩
  refine ⟨⟨fun ⟨G, hG, hfin⟩ => ⟨G, (hjet G).1 hG, hfin⟩,
           fun ⟨G, hG, hfin⟩ => ⟨G, (hjet G).2 hG, hfin⟩⟩, ?_⟩
  unfold floerTailNorm
  congr 1; congr 1
  refine iInf_congr fun G => ?_
  exact iInf_congr_Prop (hjet G) fun _ => rfl

private lemma floerTailNorm_mono_cut {n k : ℕ} {δ N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N₁ f) :
    IsFloerTail k δ N₂ f ∧ floerTailNorm k δ N₂ f ≤ floerTailNorm k δ N₁ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsubS : endStrip N₂ ⊆ endStrip N₁ := fun y hy => lt_of_le_of_lt hN hy
  have hsubP : endPeriod N₂ ⊆ endPeriod N₁ := fun y hy => ⟨hy.1, hy.2.1, hN.trans hy.2.2⟩
  have hG2 : FloerTailJet k N₂ f G := fun i ab hab =>
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        (isOpen_endStrip' N₂) (isOpen_endStrip' N₁) hsubS _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsubS le_rfl)⟩
  have hle : floerTailJetPow k δ N₂ G ≤ floerTailJetPow k δ N₁ G :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => lintegral_mono_set hsubP
  refine ⟨⟨G, hG2, lt_of_le_of_lt hle hfin⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG2, floerTailNorm_eq_jet hG]
  exact ENNReal.toReal_mono
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
    (ENNReal.rpow_le_rpow hle (by norm_num))

private lemma floerTailNorm_mono_order {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k₂ δ N f) :
    IsFloerTail k₁ δ N f ∧ floerTailNorm k₁ δ N f ≤ floerTailNorm k₂ δ N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsub : chartMultiIndices k₁ ⊆ chartMultiIndices k₂ := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have hG1 : FloerTailJet k₁ N f G := fun i ab hab => hG i ab (hsub hab)
  have hle : floerTailJetPow k₁ δ N G ≤ floerTailJetPow k₂ δ N G :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hsub
  refine ⟨⟨G, hG1, lt_of_le_of_lt hle hfin⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG1, floerTailNorm_eq_jet hG]
  exact ENNReal.toReal_mono
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
    (ENNReal.rpow_le_rpow hle (by norm_num))

private lemma floerTailNorm_shift {n k : ℕ} {δ N c : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ (N + c) f) :
    IsFloerTail k δ N (fun y => f (y + !₂[0, c])) ∧
      floerTailNorm k δ N (fun y => f (y + !₂[0, c])) =
        Real.exp (-δ * c) * floerTailNorm k δ (N + c) f := by
  obtain ⟨G, hG, hfin⟩ := hf
  set v : PlaneCoord := !₂[0, c]
  have himgS : (fun y : PlaneCoord => y + v) '' endStrip N = endStrip (N + c) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      show N + c < (y + v) 1
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [h1]; linarith [show N < y 1 from hy]
    · intro hz
      refine ⟨z - v, ?_, sub_add_cancel z v⟩
      show N < (z - v) 1
      have h1 : (z - v) 1 = z 1 - c := by simp [v]
      rw [h1]; linarith [show N + c < z 1 from hz]
  have himgP : (fun y : PlaneCoord => y + v) '' endPeriod N = endPeriod (N + c) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 : (y + v) 0 = y 0 := by simp [v]
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      exact ⟨by dsimp only; rw [h0]; exact hy.1,
             by dsimp only; rw [h0]; exact hy.2.1,
             by dsimp only; rw [h1]; linarith [hy.2.2]⟩
    · intro hz
      refine ⟨z - v, ?_, sub_add_cancel z v⟩
      have h0 : (z - v) 0 = z 0 := by simp [v]
      have h1 : (z - v) 1 = z 1 - c := by simp [v]
      exact ⟨by rw [h0]; exact hz.1, by rw [h0]; exact hz.2.1, by rw [h1]; linarith [hz.2.2]⟩
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hresS : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endStrip N)) (volume.restrict (endStrip (N + c))) := by
    have h1 := hmp.restrict_preimage_emb hme (endStrip (N + c))
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endStrip (N + c) = endStrip N := by
      rw [← himgS]; exact Set.preimage_image_eq _ (add_left_injective v)
    rwa [hpre] at h1
  have hresP : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endPeriod N)) (volume.restrict (endPeriod (N + c))) := by
    have h1 := hmp.restrict_preimage_emb hme (endPeriod (N + c))
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (N + c) = endPeriod N := by
      rw [← himgP]; exact Set.preimage_image_eq _ (add_left_injective v)
    rwa [hpre] at h1
  let G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => G i ab (y + v)
  have hG' : FloerTailJet k N (fun y => f (y + v)) G' := by
    intro i ab hab
    refine ⟨?_, ?_, ?_⟩
    · exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.chartWeakDerivWord_comp_add_right
        (U := endStrip N) (v := v) (chartDirectionWord ab)
        (by rw [himgS]; exact (hG i ab hab).1)
    · intro y
      have hcomm : y + planeDir 0 + v = (y + v) + planeDir 0 := by abel
      dsimp only [G']; rw [hcomm]; exact (hG i ab hab).2.1 (y + v)
    · exact (hG i ab hab).2.2.comp_measurePreserving hresS
  have hpow : floerTailJetPow k δ N G' =
      ENNReal.ofReal (Real.exp (-2 * δ * c)) * floerTailJetPow k δ (N + c) G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hchg := hresP.lintegral_comp_emb hme
      (fun z => ENNReal.ofReal (Real.exp (-2 * δ * c)) *
        ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
    rw [← hchg]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h1 : (y + v) 1 = y 1 + c := by simp [v]
    dsimp only [G']
    rw [h1]
    have hexp : Real.exp (-2 * δ * c) * Real.exp (2 * δ * (y 1 + c)) = Real.exp (2 * δ * y 1) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)
        = (G i ab (y + v)) ^ 2 * (Real.exp (-2 * δ * c) * Real.exp (2 * δ * (y 1 + c))) := by
          rw [hexp]
      _ = Real.exp (-2 * δ * c) * ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y 1 + c))) := by ring
  have hfin' : floerTailJetPow k δ N G' < ⊤ := by
    rw [hpow]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨⟨G', hG', hfin'⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG', floerTailNorm_eq_jet hG, hpow,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ← Real.exp_mul]
  congr 1; ring

private lemma chartWeakDerivMulti_leibniz_1d {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G (ab.1, ab.2 - j) y
    ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f y) (H ab) := by
  intro H
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := by
    intro a b hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hstep1 : ∀ b : ℕ, b + 1 ≤ m → chartWeakDeriv U (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
    intro b hb
    have hw := hG (0, b + 1) (hmem 0 (b + 1) (by omega))
    change chartWeakDerivWord U (planeDir 1 :: chartDirectionWord (0, b)) f (G (0, b + 1)) at hw
    obtain ⟨k, hk, hd⟩ := hw
    have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hU (chartDirectionWord (0, b)) f k (G (0, b)) hk (hG (0, b) (hmem 0 b (by omega)))
    exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
  have hstep0 : ∀ a b : ℕ, a + 1 + b ≤ m →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
    intro a b hab
    have hw := hG (a + 1, b) (hmem (a + 1) b hab)
    change chartWeakDerivWord U (planeDir 0 :: chartDirectionWord (a, b)) f (G (a + 1, b)) at hw
    obtain ⟨k, hk, hd⟩ := hw
    have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hU (chartDirectionWord (a, b)) f k (G (a, b)) hk (hG (a, b) (hmem a b (by omega)))
    exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
  have hzero : ∀ b : ℕ, b ≤ m → chartWeakDerivMulti U (0, b) (fun y => φ (y 1) * f y) (H (0, b)) := by
    intro b
    induction b with
    | zero =>
      intro _
      have h00 : f =ᵐ[volume.restrict U] G (0, 0) := hG (0, 0) (hmem 0 0 (Nat.zero_le m))
      filter_upwards [h00] with y hy
      simp [H, iteratedDeriv_zero, hy]
    | succ b ih =>
      intro hb
      change ∃ k, chartWeakDerivMulti U (0, b) (fun y => φ (y 1) * f y) k ∧
        chartWeakDeriv U (planeDir 1) k (H (0, b + 1))
      refine ⟨H (0, b), ih (by omega), ?_⟩
      have hterm : ∀ j ∈ Finset.range (b + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (0, b - j) y))
            (fun y => (Nat.choose b j : ℝ) *
              (iteratedDeriv j φ (y 1) * G (0, b - j + 1) y +
                iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := weakDeriv_mul_smooth_axis' hU 1 (contDiff_iteratedDeriv_infty'' hφ j)
          (hstep1 (b - j) (by omega))
        have hsucc : deriv (iteratedDeriv j φ) = iteratedDeriv (j + 1) φ := by
          rw [iteratedDeriv_succ]
        simp only [↓reduceIte, hsucc] at hd
        exact chartWeakDeriv_smul' (Nat.choose b j : ℝ) hd
      have hsum := chartWeakDeriv_finset_sum (Finset.range (b + 1)) _ _ hterm
      refine weakDeriv_congr_both''
        (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
        (Filter.EventuallyEq.of_eq (funext fun y => ?_)) hsum
      have hsplit : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (0, b - j + 1) y +
            iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y)) =
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G (0, b + 1 - j) y) +
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : b - j + 1 = b + 1 - j := by omega
        rw [hsub]; ring
      rw [hsplit]
      have hS1 : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G (0, b + 1 - j) y) =
          iteratedDeriv 0 φ (y 1) * G (0, b + 1) y +
          ∑ j ∈ Finset.range b,
            (Nat.choose b (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        ring
      have hS2 : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) =
          (∑ j ∈ Finset.range b,
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          iteratedDeriv (b + 1) φ (y 1) * G (0, 0) y := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have hRHS : H (0, b + 1) y =
          iteratedDeriv 0 φ (y 1) * G (0, b + 1) y +
          (∑ j ∈ Finset.range b,
            ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
              iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          iteratedDeriv (b + 1) φ (y 1) * G (0, 0) y := by
        dsimp only [H]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
        have hp : ∀ j ∈ Finset.range b,
            (Nat.choose (b + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y =
            ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
              iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y := by
          intro j _
          rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        rw [Finset.sum_congr rfl hp]; ring
      rw [hS1, hS2, hRHS]
      have hcomb : (∑ j ∈ Finset.range b,
          ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
            iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) =
          (∑ j ∈ Finset.range b,
            (Nat.choose b (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          (∑ j ∈ Finset.range b,
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hcomb]; ring
  intro ab hab
  rcases ab with ⟨a, b⟩
  have hab_le : a + b ≤ m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    exact hab.2
  induction a with
  | zero => exact hzero b (by omega)
  | succ a ih =>
    change ∃ k, chartWeakDerivMulti U (a, b) (fun y => φ (y 1) * f y) k ∧
      chartWeakDeriv U (planeDir 0) k (H (a + 1, b))
    refine ⟨H (a, b), ih (hmem a b (by omega)) (by omega), ?_⟩
    have hterm : ∀ j ∈ Finset.range (b + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (a, b - j) y))
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (a + 1, b - j) y)) := by
      intro j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth_axis' hU 0 (contDiff_iteratedDeriv_infty'' hφ j)
        (hstep0 a (b - j) (by omega))
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero] at hd
      exact chartWeakDeriv_smul' (Nat.choose b j : ℝ) hd
    have hsum := chartWeakDeriv_finset_sum (Finset.range (b + 1)) _ _ hterm
    exact weakDeriv_congr_both''
      (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
      (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
      hsum

private lemma chartWeakDeriv_extend_zero_band {N M₁ M₂ : ℝ} (hNM₁ : N < M₁) (_hM : M₁ + 1 ≤ M₂)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1} v f g)
    (hzero : ∀ y : PlaneCoord, y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 → f y = 0 ∧ g y = 0) :
    chartWeakDeriv (endStrip N) v f g := by
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hloc_ext : ∀ {a : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      (∀ y : PlaneCoord, y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 → a y = 0) →
      LocallyIntegrableOn a (endStrip N) volume := by
    intro a ha ha0 x hx
    by_cases hxU : x ∈ U
    · obtain ⟨s, hs, hint⟩ := ha x hxU
      have hs' : s ∈ 𝓝[endStrip N] x :=
        mem_nhdsWithin_of_mem_nhds (by rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxU)] at hs)
      exact ⟨s, hs', hint⟩
    · have hopen_out : IsOpen {y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1} :=
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).union
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      have hx_out : x ∈ {y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1} := by
        simp only [U, Set.mem_setOf_eq, not_and_or, not_lt] at hxU
        rcases hxU with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨{y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1},
        mem_nhdsWithin_of_mem_nhds (hopen_out.mem_nhds hx_out), ?_⟩
      exact (integrableOn_zero (μ := volume)).congr_fun (fun y hy => (ha0 y hy).symm)
        hopen_out.measurableSet
  refine ⟨hloc_ext hfg.1 (fun y hy => (hzero y hy).1),
          hloc_ext hfg.2.1 (fun y hy => (hzero y hy).2), fun φ hφ => ?_⟩
  let χ : PlaneCoord → ℝ := fun y =>
    floerCut (4 * (y 1 - M₁)) * floerCut (4 * (M₂ + 1 - y 1))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hfc : ContDiff ℝ ∞ floerCut :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (hfc.comp (contDiff_const.mul
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))).mul
      (hfc.comp (contDiff_const.mul
        (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)))
  let ψ : PlaneCoord → ℝ := fun y => χ y * φ y
  have hψ_supp : tsupport ψ ⊆ tsupport φ ∩ {y : PlaneCoord | M₁ + 1 / 4 ≤ y 1 ∧ y 1 ≤ M₂ + 3 / 4} := by
    have hcl : IsClosed (tsupport φ ∩ {y : PlaneCoord | M₁ + 1 / 4 ≤ y 1 ∧ y 1 ≤ M₂ + 3 / 4}) :=
      (isClosed_tsupport φ).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const))
    refine closure_minimal (fun y hy => ?_) hcl
    simp only [Function.mem_support, ψ, ne_eq, mul_eq_zero, not_or] at hy
    refine ⟨subset_tsupport φ hy.2, ?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      have h0 : floerCut (4 * (y 1 - M₁)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hy.1 (by simp [χ, h0])
    · by_contra hgt; push_neg at hgt
      have h0 : floerCut (4 * (M₂ + 1 - y 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hy.1 (by simp [χ, h0])
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hχ_cd.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.of_isClosed_subset isClosed_closure (hψ_supp.trans inter_subset_left),
      hψ_supp.trans (fun y hy => ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩)⟩
  have hχ_one : ∀ y : PlaneCoord, M₁ + 1 / 2 < y 1 → y 1 < M₂ + 1 / 2 → χ y = 1 := fun y h1 h2 => by
    have h1' : floerCut (4 * (y 1 - M₁)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2' : floerCut (4 * (M₂ + 1 - y 1)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [χ, h1', h2', mul_one]
  have hψ_eq_ae : ∀ᵐ y : PlaneCoord,
      f y * fderiv ℝ φ y v = U.indicator (fun z => f z * fderiv ℝ ψ z v) y ∧
      g y * φ y = U.indicator (fun z => g z * ψ z) y := by
    have h1 := compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))
    have h2 := compl_mem_ae_iff.2 (volume_line_eq_zero M₂)
    filter_upwards [h1, h2] with y hy1 hy2
    have hy1' : y 1 ≠ M₁ + 1 / 2 := hy1
    have hy2' : y 1 ≠ M₂ := hy2
    by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
    · have hyU : y ∈ U := ⟨by linarith, by linarith⟩
      have hopen_in : IsOpen {z : PlaneCoord | M₁ + 1 / 2 < z 1 ∧ z 1 < M₂ + 1 / 2} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
      have hev : ψ =ᶠ[𝓝 y] φ :=
        Filter.eventually_of_mem (hopen_in.mem_nhds ⟨hin.1, by linarith⟩) fun z hz => by
          simp [ψ, hχ_one z hz.1 hz.2]
      rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, hev.fderiv_eq, hev.eq_of_nhds]
      exact ⟨rfl, rfl⟩
    · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
        rcases lt_or_gt_of_ne hy1' with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hy2' with h' | h'
          · exact False.elim (hin ⟨h, h'⟩)
          · exact Or.inr h'
      have h0 := hzero y hout
      rw [h0.1, h0.2, zero_mul, zero_mul]
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, h0.1, h0.2, zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
      · rw [Set.indicator_of_not_mem hyU, Set.indicator_of_not_mem hyU]
        exact ⟨rfl, rfl⟩
  have hsubU : U ⊆ endStrip N := fun y hy => lt_trans hNM₁ hy.1
  have e1 : (∫ y in endStrip N, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ ψ y v := by
    rw [integral_congr_ae (ae_restrict_of_ae (hψ_eq_ae.mono fun y hy => hy.1)),
      setIntegral_indicator hU_open.measurableSet, Set.inter_eq_right.mpr hsubU]
  have e2 : (∫ y in endStrip N, g y * φ y) = ∫ y in U, g y * ψ y := by
    rw [integral_congr_ae (ae_restrict_of_ae (hψ_eq_ae.mono fun y hy => hy.2)),
      setIntegral_indicator hU_open.measurableSet, Set.inter_eq_right.mpr hsubU]
  rw [e1, e2]
  exact hfg.2.2 ψ hψ_test

private def tailCutoffConst (m : ℕ) (B : ℝ) : ℝ :=
  (m + 1 : ℝ) * ((chartMultiIndices m).card : ℝ) * (2 ^ m : ℝ) * B

private lemma tailCutoffConst_nonneg (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ tailCutoffConst m B := by
  unfold tailCutoffConst; positivity

private lemma finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  simpa using h

private lemma floerTailNorm_mul_cutoff_le {n m : ℕ} {δ N M₁ M₂ B : ℝ}
    (hNM₁ : N < M₁) (hM : M₁ + 1 ≤ M₂) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ t : ℝ, t ≤ M₁ + 1 / 2 ∨ M₂ ≤ t → φ t = 0)
    (hφB : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ M₁ f) :
    IsFloerTail m δ N (fun y => φ (y 1) • f y) ∧
      floerTailNorm m δ N (fun y => φ (y 1) • f y) ≤
        tailCutoffConst m B * floerTailNorm m δ M₁ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hU_sub : U ⊆ endStrip M₁ := fun y hy => hy.1
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G i (ab.1, ab.2 - j) y
  have hS0_open : IsOpen {t : ℝ | t < M₁ + 1 / 2 ∨ M₂ < t} :=
    isOpen_Iio.union isOpen_Ioi
  have hφ_iter0 : ∀ j t, (t < M₁ + 1 / 2 ∨ M₂ < t) → iteratedDeriv j φ t = 0 := fun j t ht =>
    iterDeriv_eq_zero_of_eq_zero_on hS0_open
      (fun s hs => hφ0 s (hs.imp le_of_lt le_of_lt)) j t ht
  have hH_zero : ∀ i ab y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → H i ab y = 0 := fun i ab y hy =>
    Finset.sum_eq_zero fun j _ => by rw [hφ_iter0 j (y 1) hy, mul_zero, zero_mul]
  have hq_zero : ∀ i y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → φ (y 1) * f y i = 0 := fun i y hy => by
    rw [hφ0 (y 1) (hy.imp le_of_lt le_of_lt), zero_mul]
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hHU : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f y i) (H i ab) := by
    intro i
    exact chartWeakDerivMulti_leibniz_1d hU_open
      (fun ab hab => ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        hU_open (isOpen_endStrip' M₁) hU_sub _ _ _ (hG i ab hab).1)
      hφ
  have hH_jet : FloerTailJet m N (fun y => φ (y 1) • f y) H := by
    intro i ab hab
    rcases ab with ⟨a, b⟩
    have hab_le : a + b ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact hab.2
    refine ⟨?_, ?_, ?_⟩
    · have hwd : ∀ a' b' : ℕ, a' + b' ≤ m →
          chartWeakDerivMulti (endStrip N) (a', b') (fun y => φ (y 1) * f y i) (H i (a', b')) := by
        intro a'
        induction a' with
        | zero =>
          intro b'
          induction b' with
          | zero =>
            intro _
            have h00U : (fun y => φ (y 1) * f y i) =ᵐ[volume.restrict U] H i (0, 0) :=
              hHU i (0, 0) (hmem 0 0 (Nat.zero_le m))
            have h00_ae := (ae_restrict_iff' hU_open.measurableSet).1 h00U
            refine (ae_restrict_iff' (isOpen_endStrip' N).measurableSet).2 ?_
            filter_upwards [h00_ae, compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
              compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy hy1 hy2 _
            by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
            · exact hy ⟨by linarith, by linarith⟩
            · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
                rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
                · exact Or.inl h
                · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
                  · exact False.elim (hin ⟨h, h'⟩)
                  · exact Or.inr h'
              rw [hq_zero i y hout, hH_zero i (0, 0) y hout]
          | succ b' ihb =>
            intro hb'
            change ∃ k, chartWeakDerivMulti (endStrip N) (0, b') (fun y => φ (y 1) * f y i) k ∧
              chartWeakDeriv (endStrip N) (planeDir 1) k (H i (0, b' + 1))
            refine ⟨H i (0, b'), ihb (by omega), ?_⟩
            have hstepU : chartWeakDeriv U (planeDir 1) (H i (0, b')) (H i (0, b' + 1)) := by
              obtain ⟨k, hk, hd⟩ := hHU i (0, b' + 1) (hmem 0 (b' + 1) hb')
              have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                hU_open (chartDirectionWord (0, b')) _ k (H i (0, b')) hk (hHU i (0, b') (hmem 0 b' (by omega)))
              exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
            exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
              ⟨hH_zero i (0, b') y hy, hH_zero i (0, b' + 1) y hy⟩
        | succ a' iha =>
          intro b' hab'
          change ∃ k, chartWeakDerivMulti (endStrip N) (a', b') (fun y => φ (y 1) * f y i) k ∧
            chartWeakDeriv (endStrip N) (planeDir 0) k (H i (a' + 1, b'))
          refine ⟨H i (a', b'), iha b' (by omega), ?_⟩
          have hstepU : chartWeakDeriv U (planeDir 0) (H i (a', b')) (H i (a' + 1, b')) := by
            obtain ⟨k, hk, hd⟩ := hHU i (a' + 1, b') (hmem (a' + 1) b' hab')
            have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
              hU_open (chartDirectionWord (a', b')) _ k (H i (a', b')) hk (hHU i (a', b') (hmem a' b' (by omega)))
            exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
          exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
            ⟨hH_zero i (a', b') y hy, hH_zero i (a' + 1, b') y hy⟩
      exact hwd a b hab_le
    · intro y
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      dsimp only [H]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1, (hG i (a, b - j) (hmem a (b - j) (by omega))).2.1 y]
    · have hmU : AEStronglyMeasurable (H i (a, b)) (volume.restrict U) := by
        refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : Continuous (fun y : PlaneCoord =>
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) :=
          continuous_const.mul ((contDiff_iteratedDeriv_infty'' hφ j).continuous.comp
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
        exact hc.aestronglyMeasurable.mul
          ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
            (Measure.restrict_mono hU_sub le_rfl))
      have hm_ind : AEStronglyMeasurable (U.indicator (H i (a, b))) (volume.restrict (endStrip N)) :=
        (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hmU.mono_measure (by
            rw [Measure.restrict_restrict hU_open.measurableSet]
            exact Measure.restrict_mono Set.inter_subset_left le_rfl))
      refine hm_ind.congr ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
        compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy1 hy2
      by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
      · exact Set.indicator_of_mem (s := U) ⟨by linarith, by linarith⟩ _
      · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
          rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
          · exact Or.inl h
          · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
            · exact False.elim (hin ⟨h, h'⟩)
            · exact Or.inr h'
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
        · rw [Set.indicator_of_not_mem hyU, hH_zero i (a, b) y hout]
  have hC_nn : 0 ≤ tailCutoffConst m B := tailCutoffConst_nonneg m hB
  have hpow_le : floerTailJetPow m δ N H ≤
      ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * floerTailJetPow m δ M₁ G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set S_i : ℝ≥0∞ := ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod M₁, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
      intro ab hab
      rcases ab with ⟨a, b⟩
      have hab_le : a + b ≤ m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hpw : ∀ᵐ y ∂(volume.restrict (endPeriod N)),
          ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                (endPeriod M₁).indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y := by
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod' N),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero M₂))] with y hyP hy1 hy2
        by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
        · have hyM₁ : y ∈ endPeriod M₁ := ⟨hyP.1, hyP.2.1, by linarith⟩
          have hcs := finset_sum_sq_le_card_mul_sum_sq (Finset.range (b + 1))
            (fun j => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y)
          rw [Finset.card_range] at hcs
          have hstep : (H i (a, b) y) ^ 2 ≤
              (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            have hsum_le : ∑ j ∈ Finset.range (b + 1),
                ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 ≤
                ((2 ^ m : ℝ) * B) ^ 2 * ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch : (Nat.choose b j : ℝ) ≤ (2 ^ m : ℝ) := by
                have h1 : Nat.choose b j ≤ 2 ^ b := by
                  calc Nat.choose b j ≤ ∑ k ∈ Finset.range (b + 1), Nat.choose b k :=
                        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                    _ = 2 ^ b := Nat.sum_range_choose b
                have h2 : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact_mod_cast h1.trans h2
              have hder : |iteratedDeriv j φ (y 1)| ≤ B := hφB j (by omega) (y 1)
              have hprod : |(Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)| ≤ (2 ^ m : ℝ) * B := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul hch hder (abs_nonneg _) (by positivity)
              have hsq : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 ≤
                  ((2 ^ m : ℝ) * B) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
              have hmul : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 =
                  ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 * (G i (a, b - j) y) ^ 2 := by ring
              rw [hmul]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            calc (H i (a, b) y) ^ 2
                ≤ ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
                    ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 := hcs
              _ ≤ (m + 1 : ℝ) * (((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2) :=
                  mul_le_mul hb_le hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by ring
          have hreal : (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1) ≤
              ∑ j ∈ Finset.range (b + 1),
                ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                  ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            have hexp_nn : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
            calc (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)
                ≤ ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2) *
                    Real.exp (2 * δ * y 1) := mul_le_mul_of_nonneg_right hstep hexp_nn
              _ = ∑ j ∈ Finset.range (b + 1),
                    ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                      ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          calc ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
              ≤ ENNReal.ofReal (∑ j ∈ Finset.range (b + 1),
                  ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1))) := ENNReal.ofReal_le_ofReal hreal
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal (((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1))) :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    (endPeriod M₁).indicator
                      (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Set.indicator_of_mem hyM₁, ENNReal.ofReal_mul (by positivity)]
        · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
            rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
            · exact Or.inl h
            · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
              · exact False.elim (hin ⟨h, h'⟩)
              · exact Or.inr h'
          rw [hH_zero i (a, b) y hout, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
          exact zero_le _
      have hsubP : endPeriod M₁ ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, (le_of_lt hNM₁).trans hy.2.2⟩
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                (endPeriod M₁).indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y :=
            lintegral_mono_ae hpw
        _ = ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                ∫⁻ y in endPeriod M₁,
                  ENNReal.ofReal ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [lintegral_finset_sum' _ (fun j hj => ?_)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator (measurableSet_endPeriod' M₁),
                Measure.restrict_restrict (measurableSet_endPeriod' M₁),
                Set.inter_eq_self_of_subset_left hsubP]
            · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmG : AEMeasurable (G i (a, b - j)) (volume.restrict (endPeriod M₁)) :=
                ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
                  (endPeriod_ae_le_endStrip M₁)).aemeasurable
              have hm_in : AEMeasurable
                  (fun z : PlaneCoord => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1)))
                  (volume.restrict (endPeriod M₁)) :=
                ((hmG.pow_const 2).mul
                  ((Real.continuous_exp.comp (continuous_const.mul
                    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurable.aemeasurable)).ennreal_ofReal
              exact ((aemeasurable_indicator_iff (measurableSet_endPeriod' M₁)).mpr
                (hm_in.mono_measure (by
                  rw [Measure.restrict_restrict (measurableSet_endPeriod' M₁)]
                  exact Measure.restrict_mono Set.inter_subset_left le_rfl))).const_mul _
        _ ≤ ∑ _j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mul_le_mul_left'
              (Finset.single_le_sum
                (f := fun ab' => ∫⁻ y in endPeriod M₁, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
                (fun _ _ => zero_le _) (hmem a (b - j) (by omega))) _
        _ = ((b + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) * S_i) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
            rw [← mul_assoc]
            refine mul_le_mul_right' ?_ S_i
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            calc ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2)
                ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) :=
                  mul_le_mul_of_nonneg_right hb_le (by positivity)
              _ = ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 := by ring
    calc ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i :=
          Finset.sum_le_sum hterm_le
      _ = ((chartMultiIndices m).card : ℝ≥0∞) *
            (ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * S_i := by
          rw [← mul_assoc]
          refine mul_le_mul_right' ?_ S_i
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (1 : ℝ) ≤ ((chartMultiIndices m).card : ℝ) := by
            have hne : (0, 0) ∈ chartMultiIndices m := hmem 0 0 (Nat.zero_le m)
            exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), hne⟩
          unfold tailCutoffConst
          have hsq_pos : 0 ≤ ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 := by positivity
          nlinarith [sq_nonneg ((chartMultiIndices m).card : ℝ)]
  have hfinH : floerTailJetPow m δ N H < ⊤ :=
    lt_of_le_of_lt hpow_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨⟨H, hH_jet, hfinH⟩, ?_⟩
  rw [floerTailNorm_eq_jet hH_jet, floerTailNorm_eq_jet hG]
  have hrpow : (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) := by
    calc (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hpow_le (by norm_num)
      _ = (ENNReal.ofReal ((tailCutoffConst m B) ^ 2)) ^ (1 / 2 : ℝ) *
            (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hC_nn]
          norm_num
  have hne : ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  calc ((floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hne hrpow
    _ = tailCutoffConst m B * ((floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn]

private def reflectShift (L : ℝ) (y : PlaneCoord) : PlaneCoord := !₂[y 0, 2 * L - y 1]

private lemma reflectShift_zero (L : ℝ) (y : PlaneCoord) : (reflectShift L y) 0 = y 0 := by
  simp [reflectShift]

private lemma reflectShift_one (L : ℝ) (y : PlaneCoord) : (reflectShift L y) 1 = 2 * L - y 1 := by
  simp [reflectShift]

private lemma reflectShift_invol (L : ℝ) (y : PlaneCoord) : reflectShift L (reflectShift L y) = y := by
  ext i; fin_cases i <;> simp [reflectShift]

private lemma reflectShift_eq_comp (L : ℝ) :
    reflectShift L = (fun y : PlaneCoord => y + !₂[0, 2 * L]) ∘
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) := by
  ext y i
  fin_cases i
  · simp [reflectShift, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
      Tube.refl1]
  · simp [reflectShift, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
      Tube.refl1]; ring

private lemma reflectShift_measurePreserving (L : ℝ) :
    MeasurePreserving (reflectShift L) volume volume := by
  rw [reflectShift_eq_comp]
  exact (measurePreserving_add_right volume !₂[0, 2 * L]).comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving

private lemma reflectShift_measurableEmbedding (L : ℝ) :
    MeasurableEmbedding (reflectShift L) := by
  rw [reflectShift_eq_comp]
  exact (Homeomorph.addRight (!₂[0, 2 * L] : PlaneCoord)).measurableEmbedding.comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).toHomeomorph.measurableEmbedding

private lemma reflectShift_continuous (L : ℝ) : Continuous (reflectShift L) := by
  rw [reflectShift_eq_comp]
  exact (continuous_id.add continuous_const).comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).continuous

private lemma chartWeakDeriv_comp_reflectShift (L : ℝ) {U : Set PlaneCoord} (d : Fin 2)
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv (reflectShift L '' U) (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => f (reflectShift L y))
      (fun y => (if d = 1 then -1 else 1) * g (reflectShift L y)) := by
  have hmp := reflectShift_measurePreserving L
  have hme := reflectShift_measurableEmbedding L
  have hinj : Function.Injective (reflectShift L) :=
    Function.LeftInverse.injective (reflectShift_invol L)
  have hpre : reflectShift L ⁻¹' (reflectShift L '' U) = U := Set.preimage_image_eq U hinj
  have hres : MeasurePreserving (reflectShift L) (volume.restrict U)
      (volume.restrict (reflectShift L '' U)) := by
    have h1 := hmp.restrict_preimage_emb hme (reflectShift L '' U)
    rwa [hpre] at h1
  have hloc : ∀ {hfn : PlaneCoord → ℝ}, LocallyIntegrableOn hfn (reflectShift L '' U) volume →
      LocallyIntegrableOn (fun y => hfn (reflectShift L y)) U volume := by
    intro hfn hfn_loc x hx
    obtain ⟨s, hs, hsint⟩ := hfn_loc (reflectShift L x) (Set.mem_image_of_mem _ hx)
    refine ⟨reflectShift L ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage hme).2 hsint⟩
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((reflectShift_continuous L).continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy => Set.mem_image_of_mem _ hy)) hs
  have hloc_f := hloc h.1
  have hloc_g : LocallyIntegrableOn
      (fun y => (if d = 1 then -1 else 1) * g (reflectShift L y)) U volume := fun x hx =>
    let ⟨s, hs, hint⟩ := hloc h.2.1 x hx
    ⟨s, hs, hint.const_mul _⟩
  refine ⟨hloc_f, hloc_g, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (reflectShift L z)
  have hR_cd : ContDiff ℝ ∞ (reflectShift L) := by
    rw [reflectShift_eq_comp]
    exact (contDiff_id.add contDiff_const).comp
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).contDiff
  let hR_homeo : Homeomorph PlaneCoord PlaneCoord :=
    { toFun := reflectShift L
      invFun := reflectShift L
      left_inv := reflectShift_invol L
      right_inv := reflectShift_invol L
      continuous_toFun := reflectShift_continuous L
      continuous_invFun := reflectShift_continuous L }
  have hts : tsupport ψ ⊆ reflectShift L '' tsupport φ := by
    have hsub : Function.support ψ ⊆ reflectShift L '' Function.support φ := by
      intro z hz
      exact ⟨reflectShift L z, hz, reflectShift_invol L z⟩
    have hcl : IsClosed (reflectShift L '' tsupport φ) := by
      have hcoe : (hR_homeo : PlaneCoord → PlaneCoord) = reflectShift L := rfl
      rw [← hcoe]
      exact hR_homeo.isClosedMap (tsupport φ) isClosed_closure
    exact closure_minimal (hsub.trans (Set.image_subset _ subset_closure)) hcl
  have hψ : IsChartTestFunction (reflectShift L '' U) ψ :=
    ⟨fun m => (hφ.1 m).comp (hR_cd.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))),
      (hφ.2.1.image (reflectShift_continuous L)).of_isClosed_subset isClosed_closure hts,
      hts.trans (Set.image_subset _ hφ.2.2)⟩
  have hfd_R : ∀ z : PlaneCoord,
      fderiv ℝ (reflectShift L) z (planeDir d) = (if d = 1 then (-1 : ℝ) else 1) • planeDir d := by
    intro z
    let reflLin : PlaneCoord →L[ℝ] PlaneCoord :=
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).toContinuousLinearMap
    have hhas : HasFDerivAt (reflectShift L) reflLin z := by
      rw [reflectShift_eq_comp]
      exact ((hasFDerivAt_id _).add_const (!₂[0, 2 * L] : PlaneCoord)).comp z reflLin.hasFDerivAt
    rw [hhas.fderiv]
    fin_cases d
    · ext i; fin_cases i <;>
        simp [reflLin, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, planeDir]
    · ext i; fin_cases i <;>
        simp [reflLin, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, planeDir]
  have hderiv : ∀ y : PlaneCoord,
      fderiv ℝ ψ (reflectShift L y) (planeDir d) =
        (if d = 1 then (-1 : ℝ) else 1) * fderiv ℝ φ y (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (reflectShift L) (fderiv ℝ (reflectShift L) (reflectShift L y)) (reflectShift L y) :=
      (hR_cd.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) (reflectShift L (reflectShift L y)) := by
      rw [reflectShift_invol L y]
      exact ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    change fderiv ℝ (φ ∘ reflectShift L) (reflectShift L y) (planeDir d) = _
    rw [(h2.comp (reflectShift L y) h1).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hfd_R, _root_.map_smul, smul_eq_mul]
  have h1 := hres.integral_comp hme (fun z => f z * fderiv ℝ ψ z (planeDir d))
  have h2 := hres.integral_comp hme (fun z => g z * ψ z)
  simp only [Function.comp_apply] at h1 h2
  have hψ_val : ∀ y, ψ (reflectShift L y) = φ y := fun y => by
    dsimp only [ψ]; rw [reflectShift_invol L y]
  have hlhs : (∫ y in U, f (reflectShift L y) * fderiv ℝ φ y (planeDir d)) =
      (if d = 1 then (-1 : ℝ) else 1) * ∫ z in reflectShift L '' U, f z * fderiv ℝ ψ z (planeDir d) := by
    rw [← h1, ← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hderiv y]
    split_ifs <;> ring
  have hrhs : (∫ y in U, ((if d = 1 then (-1 : ℝ) else 1) * g (reflectShift L y)) * φ y) =
      (if d = 1 then (-1 : ℝ) else 1) * ∫ z in reflectShift L '' U, g z * ψ z := by
    rw [← h2, ← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hψ_val y]; ring
  rw [hlhs, hrhs, h.2.2 ψ hψ, mul_neg]

private lemma chartWeakDerivMulti_comp_reflectShift (L : ℝ) {U : Set PlaneCoord} :
    ∀ (a b : ℕ) {f g : PlaneCoord → ℝ},
      chartWeakDerivMulti (reflectShift L '' U) (a, b) f g →
      chartWeakDerivMulti U (a, b) (fun y => f (reflectShift L y))
        (fun y => (-1 : ℝ) ^ b * g (reflectShift L y))
  | 0, 0, f, g, h => by
    have hmp := reflectShift_measurePreserving L
    have hme := reflectShift_measurableEmbedding L
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have hres : MeasurePreserving (reflectShift L) (volume.restrict U)
        (volume.restrict (reflectShift L '' U)) := by
      have h1 := hmp.restrict_preimage_emb hme (reflectShift L '' U)
      rwa [Set.preimage_image_eq U hinj] at h1
    filter_upwards [hres.quasiMeasurePreserving.ae h] with y hy
    simp [hy]
  | 0, b + 1, f, g, ⟨k, hk, hd⟩ => by
    refine ⟨fun y => (-1 : ℝ) ^ b * k (reflectShift L y),
      chartWeakDerivMulti_comp_reflectShift L 0 b hk, ?_⟩
    have hd1 := chartWeakDeriv_comp_reflectShift L 1 hd
    simp only [↓reduceIte] at hd1
    have hd2 := chartWeakDeriv_smul' ((-1 : ℝ) ^ b) hd1
    refine weakDeriv_congr_both'' EventuallyEq.rfl
      (Filter.EventuallyEq.of_eq (funext fun y => by rw [pow_succ]; ring)) hd2
  | a + 1, b, f, g, ⟨k, hk, hd⟩ => by
    refine ⟨fun y => (-1 : ℝ) ^ b * k (reflectShift L y),
      chartWeakDerivMulti_comp_reflectShift L a b hk, ?_⟩
    have hd0 := chartWeakDeriv_comp_reflectShift L 0 hd
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, one_mul] at hd0
    exact chartWeakDeriv_smul' ((-1 : ℝ) ^ b) hd0

private lemma floerTailNorm_reflectShift_cutoff_le {n m : ℕ} {δ N M₁ M₂ N_src L B : ℝ}
    (hδ : 0 ≤ δ) (hNM₁ : N < M₁) (hM : M₁ + 1 ≤ M₂) (hL : M₂ + 1 + N_src ≤ 2 * L) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ t : ℝ, t ≤ M₁ + 1 / 2 ∨ M₂ ≤ t → φ t = 0)
    (hφB : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N_src f) :
    IsFloerTail m δ N (fun y => φ (y 1) • f (reflectShift L y)) ∧
      floerTailNorm m δ N (fun y => φ (y 1) • f (reflectShift L y)) ≤
        tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) * floerTailNorm m δ N_src f := by
  obtain ⟨G, hG, hfin⟩ := hf
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hRU_sub : reflectShift L '' U ⊆ endStrip N_src := by
    rintro _ ⟨y, hy, rfl⟩
    show N_src < (reflectShift L y) 1
    rw [reflectShift_one]; linarith [hy.2]
  have hRU_open : IsOpen (reflectShift L '' U) := by
    have hpre : reflectShift L '' U = reflectShift L ⁻¹' U := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [reflectShift_invol] using hy
      · intro hz; exact ⟨reflectShift L z, hz, reflectShift_invol L z⟩
    rw [hpre]; exact hU_open.preimage (reflectShift_continuous L)
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  let G_R : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    (-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y)
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (ab.1, ab.2 - j) y
  have hS0_open : IsOpen {t : ℝ | t < M₁ + 1 / 2 ∨ M₂ < t} := isOpen_Iio.union isOpen_Ioi
  have hφ_iter0 : ∀ j t, (t < M₁ + 1 / 2 ∨ M₂ < t) → iteratedDeriv j φ t = 0 := fun j t ht =>
    iterDeriv_eq_zero_of_eq_zero_on hS0_open
      (fun s hs => hφ0 s (hs.imp le_of_lt le_of_lt)) j t ht
  have hH_zero : ∀ i ab y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → H i ab y = 0 := fun i ab y hy =>
    Finset.sum_eq_zero fun j _ => by rw [hφ_iter0 j (y 1) hy, mul_zero, zero_mul]
  have hq_zero : ∀ i y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → φ (y 1) * f (reflectShift L y) i = 0 :=
    fun i y hy => by rw [hφ0 (y 1) (hy.imp le_of_lt le_of_lt), zero_mul]
  have hHU : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f (reflectShift L y) i) (H i ab) := by
    intro i
    refine chartWeakDerivMulti_leibniz_1d hU_open (fun ab hab => ?_) hφ
    rcases ab with ⟨a, b⟩
    exact chartWeakDerivMulti_comp_reflectShift L a b
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        hRU_open (isOpen_endStrip' N_src) hRU_sub _ _ _ (hG i (a, b) hab).1)
  have hresU : MeasurePreserving (reflectShift L) (volume.restrict U)
      (volume.restrict (reflectShift L '' U)) := by
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have h1 := (reflectShift_measurePreserving L).restrict_preimage_emb
      (reflectShift_measurableEmbedding L) (reflectShift L '' U)
    rwa [Set.preimage_image_eq U hinj] at h1
  have hH_jet : FloerTailJet m N (fun y => φ (y 1) • f (reflectShift L y)) H := by
    intro i ab hab
    rcases ab with ⟨a, b⟩
    have hab_le : a + b ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact hab.2
    refine ⟨?_, ?_, ?_⟩
    · have hwd : ∀ a' b' : ℕ, a' + b' ≤ m →
          chartWeakDerivMulti (endStrip N) (a', b')
            (fun y => φ (y 1) * f (reflectShift L y) i) (H i (a', b')) := by
        intro a'
        induction a' with
        | zero =>
          intro b'
          induction b' with
          | zero =>
            intro _
            have h00U : (fun y => φ (y 1) * f (reflectShift L y) i) =ᵐ[volume.restrict U] H i (0, 0) :=
              hHU i (0, 0) (hmem 0 0 (Nat.zero_le m))
            have h00_ae := (ae_restrict_iff' hU_open.measurableSet).1 h00U
            refine (ae_restrict_iff' (isOpen_endStrip' N).measurableSet).2 ?_
            filter_upwards [h00_ae, compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
              compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy hy1 hy2 _
            by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
            · exact hy ⟨by linarith, by linarith⟩
            · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
                rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
                · exact Or.inl h
                · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
                  · exact False.elim (hin ⟨h, h'⟩)
                  · exact Or.inr h'
              rw [hq_zero i y hout, hH_zero i (0, 0) y hout]
          | succ b' ihb =>
            intro hb'
            change ∃ k, chartWeakDerivMulti (endStrip N) (0, b')
              (fun y => φ (y 1) * f (reflectShift L y) i) k ∧
              chartWeakDeriv (endStrip N) (planeDir 1) k (H i (0, b' + 1))
            refine ⟨H i (0, b'), ihb (by omega), ?_⟩
            have hstepU : chartWeakDeriv U (planeDir 1) (H i (0, b')) (H i (0, b' + 1)) := by
              obtain ⟨k, hk, hd⟩ := hHU i (0, b' + 1) (hmem 0 (b' + 1) hb')
              have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                hU_open (chartDirectionWord (0, b')) _ k (H i (0, b')) hk (hHU i (0, b') (hmem 0 b' (by omega)))
              exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
            exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
              ⟨hH_zero i (0, b') y hy, hH_zero i (0, b' + 1) y hy⟩
        | succ a' iha =>
          intro b' hab'
          change ∃ k, chartWeakDerivMulti (endStrip N) (a', b')
            (fun y => φ (y 1) * f (reflectShift L y) i) k ∧
            chartWeakDeriv (endStrip N) (planeDir 0) k (H i (a' + 1, b'))
          refine ⟨H i (a', b'), iha b' (by omega), ?_⟩
          have hstepU : chartWeakDeriv U (planeDir 0) (H i (a', b')) (H i (a' + 1, b')) := by
            obtain ⟨k, hk, hd⟩ := hHU i (a' + 1, b') (hmem (a' + 1) b' hab')
            have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
              hU_open (chartDirectionWord (a', b')) _ k (H i (a', b')) hk (hHU i (a', b') (hmem a' b' (by omega)))
            exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
          exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
            ⟨hH_zero i (a', b') y hy, hH_zero i (a' + 1, b') y hy⟩
      exact hwd a b hab_le
    · intro y
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hR : reflectShift L (y + planeDir 0) = reflectShift L y + planeDir 0 := by
        ext j; fin_cases j <;> simp [reflectShift, planeDir]
      dsimp only [H, G_R]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1, hR, (hG i (a, b - j) (hmem a (b - j) (by omega))).2.1 (reflectShift L y)]
    · have hmU : AEStronglyMeasurable (H i (a, b)) (volume.restrict U) := by
        refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : Continuous (fun y : PlaneCoord =>
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * (-1 : ℝ) ^ (b - j)) :=
          (continuous_const.mul ((contDiff_iteratedDeriv_infty'' hφ j).continuous.comp
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).mul continuous_const
        have hmG : AEStronglyMeasurable (fun y => G i (a, b - j) (reflectShift L y)) (volume.restrict U) :=
          ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
            (Measure.restrict_mono hRU_sub le_rfl)).comp_measurePreserving hresU
        have hmul := hc.aestronglyMeasurable.mul hmG
        exact hmul.congr (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply]; dsimp only [G_R]; ring)
      have hm_ind : AEStronglyMeasurable (U.indicator (H i (a, b))) (volume.restrict (endStrip N)) :=
        (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hmU.mono_measure (by
            rw [Measure.restrict_restrict hU_open.measurableSet]
            exact Measure.restrict_mono Set.inter_subset_left le_rfl))
      refine hm_ind.congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
        compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy1 hy2
      by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
      · exact Set.indicator_of_mem (s := U) ⟨by linarith, by linarith⟩ _
      · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
          rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
          · exact Or.inl h
          · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
            · exact False.elim (hin ⟨h, h'⟩)
            · exact Or.inr h'
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
        · rw [Set.indicator_of_not_mem hyU, hH_zero i (a, b) y hout]
  let Bset : Set PlaneCoord := endPeriod N ∩ U
  have hBset_m : MeasurableSet Bset := (measurableSet_endPeriod' N).inter hU_open.measurableSet
  have hBset_img : reflectShift L '' Bset ⊆ endPeriod N_src := by
    rintro _ ⟨y, ⟨hyP, hyU⟩, rfl⟩
    exact ⟨by rw [reflectShift_zero]; exact hyP.1,
           by rw [reflectShift_zero]; exact hyP.2.1,
           by rw [reflectShift_one]; linarith [hyU.2]⟩
  have hresB : MeasurePreserving (reflectShift L) (volume.restrict Bset)
      (volume.restrict (reflectShift L '' Bset)) := by
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have h1 := (reflectShift_measurePreserving L).restrict_preimage_emb
      (reflectShift_measurableEmbedding L) (reflectShift L '' Bset)
    rwa [Set.preimage_image_eq Bset hinj] at h1
  set Efac : ℝ := Real.exp (4 * δ * (M₂ - L))
  have hEfac_pos : 0 < Efac := Real.exp_pos _
  have hC_nn : 0 ≤ tailCutoffConst m B := tailCutoffConst_nonneg m hB
  have hpow_le : floerTailJetPow m δ N H ≤
      ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) * floerTailJetPow m δ N_src G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set S_i : ℝ≥0∞ := ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ z in endPeriod N_src, ENNReal.ofReal ((G i ab' z) ^ 2 * Real.exp (2 * δ * z 1))
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
      intro ab hab
      rcases ab with ⟨a, b⟩
      have hab_le : a + b ≤ m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hpw : ∀ᵐ y ∂(volume.restrict (endPeriod N)),
          ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                Bset.indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) y := by
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod' N),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero M₂))] with y hyP hy1 hy2
        by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
        · have hyB : y ∈ Bset := ⟨hyP, ⟨by linarith, by linarith⟩⟩
          have hcs := finset_sum_sq_le_card_mul_sum_sq (Finset.range (b + 1))
            (fun j => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y)
          rw [Finset.card_range] at hcs
          have hstep : (H i (a, b) y) ^ 2 ≤
              (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            have hsum_le : ∑ j ∈ Finset.range (b + 1),
                ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 ≤
                ((2 ^ m : ℝ) * B) ^ 2 *
                  ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch : (Nat.choose b j : ℝ) ≤ (2 ^ m : ℝ) := by
                have h1 : Nat.choose b j ≤ 2 ^ b := by
                  calc Nat.choose b j ≤ ∑ k ∈ Finset.range (b + 1), Nat.choose b k :=
                        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                    _ = 2 ^ b := Nat.sum_range_choose b
                exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              have hder : |iteratedDeriv j φ (y 1)| ≤ B := hφB j (by omega) (y 1)
              have hprod : |(Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)| ≤ (2 ^ m : ℝ) * B := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul hch hder (abs_nonneg _) (by positivity)
              have hsq : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 ≤
                  ((2 ^ m : ℝ) * B) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
              have hGR_sq : (G_R i (a, b - j) y) ^ 2 = (G i (a, b - j) (reflectShift L y)) ^ 2 := by
                dsimp only [G_R]; rw [mul_pow, ← pow_mul, mul_comm (b - j) 2, pow_mul]; norm_num
              have hmul : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 =
                  ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 * (G_R i (a, b - j) y) ^ 2 := by ring
              rw [hmul, hGR_sq]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            calc (H i (a, b) y) ^ 2
                ≤ ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
                    ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 := hcs
              _ ≤ (m + 1 : ℝ) * (((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2) :=
                  mul_le_mul hb_le hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by ring
          have hexp_le : Real.exp (2 * δ * y 1) ≤ Efac * Real.exp (2 * δ * (reflectShift L y) 1) := by
            dsimp only [Efac]
            rw [← Real.exp_add, reflectShift_one]
            exact Real.exp_le_exp.mpr (by nlinarith [hin.2])
          have hreal : (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1) ≤
              ∑ j ∈ Finset.range (b + 1),
                ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                  ((G i (a, b - j) (reflectShift L y)) ^ 2 * Real.exp (2 * δ * (reflectShift L y) 1)) := by
            calc (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)
                ≤ ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2) *
                    (Efac * Real.exp (2 * δ * (reflectShift L y) 1)) :=
                  mul_le_mul hstep hexp_le (Real.exp_pos _).le (by positivity)
              _ = ∑ j ∈ Finset.range (b + 1),
                    ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                      ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                        Real.exp (2 * δ * (reflectShift L y) 1)) := by
                  have hdist : ∀ c d e : ℝ, (c * (∑ j ∈ Finset.range (b + 1),
                      (G i (a, b - j) (reflectShift L y)) ^ 2)) * (d * e) =
                      ∑ j ∈ Finset.range (b + 1), c * d * ((G i (a, b - j) (reflectShift L y)) ^ 2 * e) := by
                    intro c d e; rw [Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  exact hdist _ _ _
          calc ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
              ≤ ENNReal.ofReal (∑ j ∈ Finset.range (b + 1),
                  ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                      Real.exp (2 * δ * (reflectShift L y) 1))) := ENNReal.ofReal_le_ofReal hreal
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal (((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                      Real.exp (2 * δ * (reflectShift L y) 1))) :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    Bset.indicator
                      (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                        Real.exp (2 * δ * (reflectShift L z) 1))) y := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Set.indicator_of_mem hyB, ENNReal.ofReal_mul (by positivity)]
        · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
            rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
            · exact Or.inl h
            · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
              · exact False.elim (hin ⟨h, h'⟩)
              · exact Or.inr h'
          rw [hH_zero i (a, b) y hout, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
          exact zero_le _
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                Bset.indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) y := lintegral_mono_ae hpw
        _ = ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                ∫⁻ y in Bset, ENNReal.ofReal ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                  Real.exp (2 * δ * (reflectShift L y) 1)) := by
            rw [lintegral_finset_sum' _ (fun j hj => ?_)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator hBset_m, Measure.restrict_restrict hBset_m,
                Set.inter_eq_self_of_subset_left inter_subset_left]
            · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmG : AEMeasurable (fun y => G i (a, b - j) (reflectShift L y)) (volume.restrict Bset) :=
                (((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
                  (Measure.restrict_mono hRU_sub le_rfl)).comp_measurePreserving hresU).aemeasurable.mono_measure
                  (Measure.restrict_mono inter_subset_right le_rfl)
              have hm_in : AEMeasurable
                  (fun z : PlaneCoord => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) (volume.restrict Bset) :=
                ((hmG.pow_const 2).mul
                  ((Real.continuous_exp.comp (continuous_const.mul
                    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp
                      (reflectShift_continuous L)))).measurable.aemeasurable)).ennreal_ofReal
              exact ((aemeasurable_indicator_iff hBset_m).mpr
                (hm_in.mono_measure (by
                  rw [Measure.restrict_restrict hBset_m]
                  exact Measure.restrict_mono Set.inter_subset_left le_rfl))).const_mul _
        _ ≤ ∑ _j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine mul_le_mul_left' ?_ _
            have hchg := hresB.lintegral_comp_emb (reflectShift_measurableEmbedding L)
              (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1)))
            rw [hchg]
            exact (lintegral_mono_set hBset_img).trans
              (Finset.single_le_sum
                (f := fun ab' => ∫⁻ z in endPeriod N_src, ENNReal.ofReal ((G i ab' z) ^ 2 * Real.exp (2 * δ * z 1)))
                (fun _ _ => zero_le _) (hmem a (b - j) (by omega)))
        _ = ((b + 1 : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
            rw [← mul_assoc]
            refine mul_le_mul_right' ?_ S_i
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            calc ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac)
                ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) :=
                  mul_le_mul_of_nonneg_right hb_le (by positivity)
              _ = ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac := by ring
    calc ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i :=
          Finset.sum_le_sum hterm_le
      _ = ((chartMultiIndices m).card : ℝ≥0∞) *
            (ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) * S_i := by
          rw [← mul_assoc]
          refine mul_le_mul_right' ?_ S_i
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (1 : ℝ) ≤ ((chartMultiIndices m).card : ℝ) := by
            have hne : (0, 0) ∈ chartMultiIndices m := hmem 0 0 (Nat.zero_le m)
            exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), hne⟩
          have hcard_sq : ((chartMultiIndices m).card : ℝ) ≤ ((chartMultiIndices m).card : ℝ) ^ 2 := by
            nlinarith
          unfold tailCutoffConst
          calc ((chartMultiIndices m).card : ℝ) * (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac)
              ≤ ((chartMultiIndices m).card : ℝ) ^ 2 * (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) :=
                mul_le_mul_of_nonneg_right hcard_sq (by positivity)
            _ = ((m + 1 : ℝ) * ((chartMultiIndices m).card : ℝ) * (2 ^ m : ℝ) * B) ^ 2 * Efac := by ring
  have hfinH : floerTailJetPow m δ N H < ⊤ :=
    lt_of_le_of_lt hpow_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨⟨H, hH_jet, hfinH⟩, ?_⟩
  rw [floerTailNorm_eq_jet hH_jet, floerTailNorm_eq_jet hG]
  have hfac_eq : (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) ^ 2 =
      (tailCutoffConst m B) ^ 2 * Efac := by
    dsimp only [Efac]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hfac_nn : 0 ≤ tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) :=
    mul_nonneg hC_nn (Real.exp_pos _).le
  have hrpow : (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
        (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
    calc (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) *
            floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow_le (by norm_num)
      _ = (ENNReal.ofReal ((tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) ^ 2)) ^ (1 / 2 : ℝ) *
            (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
          rw [hfac_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
            (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hfac_nn]
          norm_num
  have hne : ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
      (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  calc ((floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
          (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_mono hne hrpow
    _ = tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) *
          ((floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nn]

private lemma floerTailNorm_constS_matrix_le {a l m : ℕ} (hm : 4 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ)
    (M : ℝ → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) (hM : ContDiff ℝ ∞ M) (hM_per : Function.Periodic M 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N₀ : ℝ) (g : PlaneCoord → Fin a → ℝ),
      IsFloerTail m δ N₀ g →
      IsFloerTail m δ (N₀ + 1) (fun y => M (y 0) (g y)) ∧
        floerTailNorm m δ (N₀ + 1) (fun y => M (y 0) (g y)) ≤ C * floerTailNorm m δ N₀ g := by
  let h0 : PlaneCoord → Fin 0 → ℝ := fun _ => Fin.elim0
  let Φ : ℝ × (Fin 0 → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) := fun z => M z.1
  let K : Set (ℝ × (Fin 0 → ℝ)) := Set.Icc (-1 : ℝ) 2 ×ˢ ({Fin.elim0} : Set (Fin 0 → ℝ))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hh0 : IsFloerTail m δ 0 h0 := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    simp [floerTailJetPow]
  have hΦ : ContDiffOn ℝ ∞ Φ Set.univ := (hM.comp contDiff_fst).contDiffOn
  have hper : Function.Periodic (fun y : PlaneCoord => Φ (y 0, h0 y)) (planeDir 0) := fun y => by
    have h0' : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    dsimp only [Φ]; rw [h0', hM_per (y 0)]
  obtain ⟨C, hC, hmul⟩ := Bound.farWeightedMultiplier 0 a l m hm δ 0 0 hδ le_rfl le_rfl
    h0 Set.univ K isOpen_univ hK (subset_univ K) Φ hΦ hh0 continuous_const.continuousOn
    (fun y _ h1 h2 => ⟨⟨h1, h2⟩, Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩) hper
  refine ⟨C, hC, fun N₀ g hg => ?_⟩
  have hg_sh := floerTailNorm_shift (N := 0) (c := N₀) (by simpa only [zero_add] using hg)
  have hq_sh := hmul (fun y => g (y + !₂[0, N₀]))
    (fun y => M (y 0) (g (y + !₂[0, N₀]))) hg_sh.1 (fun _ _ => rfl)
  have hback := floerTailNorm_shift (N := N₀ + 1) (c := -N₀)
    (f := fun y => M (y 0) (g (y + !₂[0, N₀])))
    (by
      have heq : N₀ + 1 + -N₀ = (0 : ℝ) + 1 := by ring
      rw [heq]; exact hq_sh.1)
  have hfn_eq : (fun y : PlaneCoord => M ((y + !₂[0, -N₀]) 0) (g ((y + !₂[0, -N₀]) + !₂[0, N₀]))) =
      fun y => M (y 0) (g y) := by
    ext y i
    have h0' : (y + !₂[0, -N₀]) 0 = y 0 := by simp
    have hadd : y + !₂[0, -N₀] + !₂[0, N₀] = y := by ext j; fin_cases j <;> simp
    rw [h0', hadd]
  rw [hfn_eq] at hback
  refine ⟨hback.1, ?_⟩
  have h1 : floerTailNorm m δ (N₀ + 1) (fun y => M (y 0) (g y)) =
      Real.exp (δ * N₀) * floerTailNorm m δ (0 + 1) (fun y => M (y 0) (g (y + !₂[0, N₀]))) := by
    have heq1 : -δ * -N₀ = δ * N₀ := by ring
    have heq2 : N₀ + 1 + -N₀ = (0 : ℝ) + 1 := by ring
    rw [hback.2, heq1, heq2]
  rw [h1]
  calc Real.exp (δ * N₀) * floerTailNorm m δ (0 + 1) (fun y => M (y 0) (g (y + !₂[0, N₀])))
      ≤ Real.exp (δ * N₀) * (C * floerTailNorm m δ 0 (fun y => g (y + !₂[0, N₀]))) :=
        mul_le_mul_of_nonneg_left hq_sh.2 (Real.exp_pos _).le
    _ = Real.exp (δ * N₀) * (C * (Real.exp (-δ * N₀) * floerTailNorm m δ (0 + N₀) g)) := by
        rw [hg_sh.2]
    _ = C * floerTailNorm m δ N₀ g := by
        rw [zero_add]
        have hexp : Real.exp (δ * N₀) * Real.exp (-δ * N₀) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (δ * N₀) * (C * (Real.exp (-δ * N₀) * floerTailNorm m δ N₀ g))
            = C * ((Real.exp (δ * N₀) * Real.exp (-δ * N₀)) * floerTailNorm m δ N₀ g) := by ring
          _ = C * floerTailNorm m δ N₀ g := by rw [hexp, one_mul]

private lemma floerTailNorm_tendsto_zero {n m : ℕ} {δ N₀ : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N₀ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, N₀ ≤ M ∧ ∀ R : ℝ, M ≤ R → floerTailNorm m δ R f ≤ ε := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hterm_tendsto : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun k : ℕ =>
        ∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        atTop (𝓝 0) := by
    intro i ab hab
    have hlt_top : (∫⁻ y in endPeriod N₀,
        ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hfin
    have hmG : AEStronglyMeasurable (G i ab) (volume.restrict (endPeriod N₀)) :=
      (hG i ab hab).2.2.mono_measure (endPeriod_ae_le_endStrip N₀)
    have hmeas : AEStronglyMeasurable (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        (volume.restrict (endPeriod N₀)) :=
      (hmG.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable)
    have hint : IntegrableOn (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        (endPeriod N₀) volume := by
      refine ⟨hmeas, ?_⟩
      change (∫⁻ y in endPeriod N₀, ‖(G i ab y) ^ 2 * Real.exp (2 * δ * y 1)‖ₑ) < ⊤
      have heq : (fun y => ‖(G i ab y) ^ 2 * Real.exp (2 * δ * y 1)‖ₑ) =
          fun y => ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        ext y; exact Real.enorm_eq_ofReal (by positivity)
      rw [heq]; exact hlt_top
    have heq_int : ∀ k : ℕ,
        (∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) =
        ∫ y in endPeriod N₀, (endPeriod (N₀ + (k : ℝ))).indicator
          (fun z => (G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) y := by
      intro k
      have hsub_k : endPeriod (N₀ + (k : ℝ)) ⊆ endPeriod N₀ := fun y hy =>
        ⟨hy.1, hy.2.1, by linarith [hy.2.2, Nat.cast_nonneg (α := ℝ) k]⟩
      rw [setIntegral_indicator (measurableSet_endPeriod' (N₀ + k)),
        Set.inter_eq_self_of_subset_right hsub_k]
    simp_rw [heq_int]
    have hdom := tendsto_integral_of_dominated_convergence
      (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      (fun k => hmeas.indicator (measurableSet_endPeriod' (N₀ + k)))
      hint
      (fun k => Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ endPeriod (N₀ + k)
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_not_mem hy, norm_zero]; positivity)
      (Filter.Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨K, hK⟩ := exists_nat_gt (y 1 - N₀)
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have hnot : y ∉ endPeriod (N₀ + k) := fun hy => by
          have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [hy.2.2]
        rw [Set.indicator_of_not_mem hnot])
    simpa only [integral_zero] using hdom
  have hsum_tendsto : Tendsto (fun k : ℕ =>
      ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _ab ∈ chartMultiIndices m, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finset_sum _ fun i _ =>
      tendsto_finset_sum _ fun ab hab => hterm_tendsto i ab hab
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀ + (K : ℝ), by linarith [Nat.cast_nonneg (α := ℝ) K], fun R hR => ?_⟩
  have hK_le : floerTailNorm m δ (N₀ + (K : ℝ)) f ≤ ε := by
    have hGK : FloerTailJet m (N₀ + (K : ℝ)) f G := fun i ab hab =>
      ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          (isOpen_endStrip' _) (isOpen_endStrip' _)
          (fun y hy => by show N₀ < y 1; linarith [show N₀ + K < y 1 from hy, Nat.cast_nonneg (α := ℝ) K])
          _ _ _ (hG i ab hab).1,
        (hG i ab hab).2.1,
        (hG i ab hab).2.2.mono_measure (Measure.restrict_mono
          (fun y hy => by show N₀ < y 1; linarith [show N₀ + K < y 1 from hy, Nat.cast_nonneg (α := ℝ) K]) le_rfl)⟩
    have hpow_eq : floerTailJetPow m δ (N₀ + (K : ℝ)) G =
        ENNReal.ofReal (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      unfold floerTailJetPow
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity)]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmG : AEStronglyMeasurable (G i ab) (volume.restrict (endPeriod (N₀ + K))) :=
        (hGK i ab hab).2.2.mono_measure (endPeriod_ae_le_endStrip _)
      have hmeas : AEStronglyMeasurable (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          (volume.restrict (endPeriod (N₀ + K))) :=
        (hmG.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable)
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hmeas,
        ENNReal.ofReal_toReal]
      have hsubP : endPeriod (N₀ + K) ⊆ endPeriod N₀ := fun y hy =>
        ⟨hy.1, hy.2.1, by linarith [hy.2.2, Nat.cast_nonneg (α := ℝ) K]⟩
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact (lt_of_le_of_lt ((lintegral_mono_set hsubP).trans (h1.trans h2)) hfin).ne
    rw [floerTailNorm_eq_jet hGK, hpow_eq]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity
    have hsum_lt : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤ ε ^ 2 := by
      have hk := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hk
      exact hk.le
    rw [ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    calc (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ^ (1 / 2 : ℝ)
        ≤ (ε ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hsum_nn hsum_lt (by norm_num)
      _ = ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hmono := floerTailNorm_mono_cut hR
    (floerTailNorm_mono_cut (by linarith [Nat.cast_nonneg (α := ℝ) K] : N₀ ≤ N₀ + K) ⟨G, hG, hfin⟩).1
  exact hmono.2.trans hK_le

end PureTail

/-! ### Section 4: Tube Matrix Smoothness, Patch Radius, and Target Norm Reduction -/

section TubeMatrix

/-- Smooth `1`-periodic matrix representing `endpointProjDs e Je` from tube `A_src`
to tube `A_tgt` along the periodic orbit `e.loop` at end `b_end` of `m`. -/
private lemma exists_endpointProjDs_tube_matrix
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b_end : Bool)
    (A_src A_tgt : FloerTube (floerOrbitAt p q b_end)) (d : Fin 2) :
    let e : FloerEnd T := floerOrbitAt p q b_end
    let Je : AlmostComplexStructure T.I T.M := if b_end then m.stage.path.plus else m.stage.path.minus
    ∃ M : ℝ → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ),
      ContDiff ℝ ∞ M ∧
      Function.Periodic M 1 ∧
      ∀ (y : PlaneCoord) (v : TangentSpace T.I (e.loop (y 0 : FloerTime))),
        mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime)) (e.loop (y 0 : FloerTime))
          (endpointProjDs e Je y v (planeDir d)) =
        M (y 0) (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
          (e.loop (y 0 : FloerTime)) v) := by
  intro e Je
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let s_end : ℝ := if b_end then (m.R : ℝ) else -(m.R : ℝ)
  have hJ_eq : m.stage.path.J s_end = Je := by
    cases b_end with
    | true => exact (m.stage.right (m.R : ℝ) le_rfl).2
    | false => exact (m.stage.left (-(m.R : ℝ)) le_rfl).2
  let M_τ : FloerTime → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ) := fun τ =>
    (mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log τ) (e.loop τ)).comp
      ((projDsFiberCLM e Je τ d).comp
        (A_src.frame τ).toContinuousLinearMap)
  let M : ℝ → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ) := fun t => M_τ (t : FloerTime)
  have hM_per : Function.Periodic M 1 := fun t => congrArg M_τ (floerTime_add_one t)
  have hM_eq : ∀ (y : PlaneCoord) (v : TangentSpace T.I (e.loop (y 0 : FloerTime))),
      mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime)) (e.loop (y 0 : FloerTime))
        (endpointProjDs e Je y v (planeDir d)) =
      M (y 0) (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
        (e.loop (y 0 : FloerTime)) v) := by
    intro y v
    rw [endpointProjDs_eq_fiberCLM]
    have hinv : A_src.frame (y 0 : FloerTime)
        (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
          (e.loop (y 0 : FloerTime)) v) = v := by
      have h1 := A_src.derivative (y 0 : FloerTime) ((A_src.frame (y 0 : FloerTime)).symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      rw [h1, ContinuousLinearEquiv.apply_symm_apply]
    change _ = mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime))
      (e.loop (y 0 : FloerTime))
      (projDsFiberCLM e Je (y 0 : FloerTime) d
        (A_src.frame (y 0 : FloerTime)
          (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
            (e.loop (y 0 : FloerTime)) v)))
    rw [hinv]
  have hcol_cd : ∀ j : Fin A_src.n, ContDiff ℝ ∞ (fun t : ℝ => M t (Pi.single j 1)) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro t₀
    let x₀ : T.M := e.loop (t₀ : FloerTime)
    let e_j : Fin A_src.n → ℝ := Pi.single j 1
    have hloop_md : ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => e.loop (t : FloerTime)) := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A_src.n → ℝ)) ∞
          (fun t : ℝ => (t, (0 : Fin A_src.n → ℝ))) :=
        contMDiff_id.prod_mk contMDiff_const
      have h2 := A_src.smoothExp.comp_contMDiff h1 fun t => A_src.zero (t : FloerTime)
      have heq : ((fun z : ℝ × (Fin A_src.n → ℝ) => A_src.exp (z.1 : FloerTime) z.2) ∘
          fun t : ℝ => (t, (0 : Fin A_src.n → ℝ))) = fun t : ℝ => e.loop (t : FloerTime) :=
        funext fun t => A_src.center (t : FloerTime)
      rwa [heq] at h2
    have hframe_md : ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞
        (fun t : ℝ => (⟨e.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩ :
          TangentBundle T.I T.M)) :=
      A_src.smoothFrame.comp (contMDiff_id.prod_mk contMDiff_const)
    let V : Set ℝ := {t : ℝ | e.loop (t : FloerTime) ∈ (extChartAt T.I x₀).source}
    have hV_open : IsOpen V := (isOpen_extChartAt_source x₀).preimage hloop_md.continuous
    have ht₀V : t₀ ∈ V := mem_extChartAt_source x₀
    let γ_c : ℝ → T.E := fun t => extChartAt T.I x₀ (e.loop (t : FloerTime))
    have hγ_cd : ContDiffOn ℝ ∞ γ_c V := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E) ∞ γ_c V :=
        (contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
          (chartAt T.B x₀).source).comp hloop_md.contMDiffOn
          (fun _ ht => by simpa [V, extChartAt_source] using ht)
      exact contMDiffOn_iff_contDiffOn.mp h1
    let v_sec : ℝ → TangentBundle T.I T.M := fun t =>
      if d = 1 then
        ⟨e.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩
      else
        ⟨e.loop (t : FloerTime),
          (m.stage.path.J s_end).endo (e.loop (t : FloerTime))
            (A_src.frame (t : FloerTime) e_j)⟩
    have hv_sec_md : ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞ v_sec := by
      by_cases hd1 : d = 1
      · simp only [v_sec, hd1, ↓reduceIte]; exact hframe_md
      · simp only [v_sec, hd1, ↓reduceIte]
        exact m.stage.path.smoothJ.comp (contMDiff_const.prod_mk hframe_md)
    have hφ_tm := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
      (contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
        (chartAt T.B x₀).source)
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
      (chartAt T.B x₀).open_source.uniqueMDiffOn
    let v_raw : ℝ → T.E := fun t =>
      (tangentMapWithin T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (chartAt T.B x₀).source (v_sec t)).2
    have hv_raw_cd : ContDiffOn ℝ ∞ v_raw V := by
      have h1 := hφ_tm.comp hv_sec_md.contMDiffOn fun t ht => by
        have hbase : (v_sec t).1 = e.loop (t : FloerTime) := by dsimp [v_sec]; split_ifs <;> rfl
        change (v_sec t).1 ∈ (chartAt T.B x₀).source
        rw [hbase]; simpa [extChartAt_source] using ht
      have h2 := (contMDiff_snd_tangentBundle_modelSpace T.E 𝓘(ℝ, T.E) (n := (⊤ : ℕ∞))).comp_contMDiffOn h1
      have hV_eq : V = {t : ℝ | e.loop (t : FloerTime) ∈ (chartAt T.B x₀).source} := by
        ext t; simp [V, extChartAt_source]
      rw [hV_eq]
      exact contMDiffOn_iff_contDiffOn.mp h2
    let c_scl : ℝ := if d = 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let v_c : ℝ → T.E := fun t => c_scl • v_raw t
    have hv_c_cd : ContDiffOn ℝ ∞ v_c V := contDiffOn_const.smul hv_raw_cd
    let U_log : Set (ℝ × T.E) :=
      {z | z.2 ∈ (extChartAt T.I x₀).target ∧
        (extChartAt T.I x₀).symm z.2 ∈ A_tgt.image (z.1 : FloerTime)}
    have hU_log_open : IsOpen U_log := by
      have h1 : ContinuousOn (fun z : ℝ × T.E => (z.1, (extChartAt T.I x₀).symm z.2))
          (Set.univ ×ˢ (extChartAt T.I x₀).target) :=
        continuousOn_fst.prod ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd
          fun _ hz => hz.2)
      have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ (extChartAt T.I x₀).target) :=
        isOpen_univ.prod (isOpen_extChartAt_target x₀)
      have h2 := h1.isOpen_inter_preimage hopen_prod A_tgt.openImage
      convert h2 using 1
      ext z; simp [U_log]
    let ψ_log : ℝ × T.E → Fin A_tgt.n → ℝ :=
      fun z => A_tgt.log (z.1 : FloerTime) ((extChartAt T.I x₀).symm z.2)
    have hψ_cd : ContDiffOn ℝ ∞ ψ_log U_log := by
      have hsymm_md : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × T.E => (z.1, (extChartAt T.I x₀).symm z.2)) U_log :=
        contMDiffOn_fst.prod_mk
          ((contMDiffOn_extChartAt_symm x₀ : ContMDiffOn 𝓘(ℝ, T.E) T.I ∞
            (extChartAt T.I x₀).symm (extChartAt T.I x₀).target).comp contMDiffOn_snd
            fun _ hz => hz.1)
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, Fin A_tgt.n → ℝ) ∞ ψ_log U_log :=
        A_tgt.smoothLog.comp hsymm_md fun _ hz => hz.2
      have h2 := (contMDiffOn_iff.1 h1).2 (0, 0) 0
      simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h2
    have hpt_U : (t₀, γ_c t₀) ∈ U_log := by
      refine ⟨(extChartAt T.I x₀).map_source ht₀V, ?_⟩
      rw [(extChartAt T.I x₀).left_inv ht₀V]
      have h0 := (A_tgt.log_exp (t₀ : FloerTime) 0 (A_tgt.zero _)).1
      rwa [A_tgt.center] at h0
    let V' : Set ℝ := V ∩ {t : ℝ | (t, γ_c t) ∈ U_log}
    have hV'_open : IsOpen V' :=
      (continuousOn_id.prod hγ_cd.continuousOn).isOpen_inter_preimage hV_open hU_log_open
    have ht₀V' : t₀ ∈ V' := ⟨ht₀V, hpt_U⟩
    have hM_eq_V' : ∀ t ∈ V', M t e_j = fderiv ℝ ψ_log (t, γ_c t) (0, v_c t) := by
      intro t ht
      have hsrc : e.loop (t : FloerTime) ∈ (extChartAt T.I x₀).source := ht.1
      have hsrc_ch : e.loop (t : FloerTime) ∈ (chartAt T.B x₀).source := by
        simpa [extChartAt_source] using hsrc
      have hdiff_ψ : DifferentiableAt ℝ ψ_log (t, γ_c t) :=
        (hψ_cd.contDiffAt (hU_log_open.mem_nhds ht.2)).differentiableAt (by exact_mod_cast le_top)
      have hcomp_inr : HasFDerivAt (fun x : T.E => ψ_log (t, x))
          ((fderiv ℝ ψ_log (t, γ_c t)).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) (γ_c t) :=
        HasFDerivAt.comp (g := ψ_log) (f := fun x : T.E => (t, x)) (γ_c t)
          hdiff_ψ.hasFDerivAt (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t (γ_c t))
      have hfd_eq : ∀ w : T.E,
          fderiv ℝ ψ_log (t, γ_c t) (0, w) = fderiv ℝ (fun x : T.E => ψ_log (t, x)) (γ_c t) w := fun w => by
        rw [hcomp_inr.fderiv]; rfl
      have hlog_eq : A_tgt.log (t : FloerTime) =ᶠ[𝓝 (e.loop (t : FloerTime))]
          (fun x : T.E => ψ_log (t, x)) ∘ extChartAt T.I x₀ := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hsrc] with z hz
        simp only [Function.comp_apply, ψ_log, (extChartAt T.I x₀).left_inv hz]
      have hmd_psi : MDifferentiableAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A_tgt.n → ℝ)
          (fun x : T.E => ψ_log (t, x)) (γ_c t) :=
        hcomp_inr.differentiableAt.mdifferentiableAt
      have hmd_ch : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (e.loop (t : FloerTime)) :=
        ((contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
          (chartAt T.B x₀).source).contMDiffAt
          ((chartAt T.B x₀).open_source.mem_nhds hsrc_ch)).mdifferentiableAt (by exact_mod_cast le_top)
      have hmf_comp := mfderiv_comp (e.loop (t : FloerTime)) hmd_psi hmd_ch
      rw [← hlog_eq.mfderiv_eq] at hmf_comp
      have hmf_fderiv : mfderiv 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A_tgt.n → ℝ)
          (fun x : T.E => ψ_log (t, x)) (γ_c t) =
          fderiv ℝ (fun x : T.E => ψ_log (t, x)) (γ_c t) := by
        rw [mfderiv_eq_fderiv]
      rw [hmf_fderiv] at hmf_comp
      have hv_c_eq : v_c t =
          mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (e.loop (t : FloerTime))
            (projDsFiberCLM e Je (t : FloerTime) d
              (A_src.frame (t : FloerTime) e_j)) := by
        by_cases hd1 : d = 1
        · have hv_t : v_sec t = ⟨e.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩ := by
            dsimp only [v_sec]; rw [if_pos hd1]
          dsimp only [v_c, v_raw, c_scl, projDsFiberCLM]
          rw [hv_t, if_pos hd1, if_pos hd1, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, _root_.map_smul,
            ← mfderivWithin_of_isOpen (chartAt T.B x₀).open_source hsrc_ch]
          rfl
        · have hv_t : v_sec t = ⟨e.loop (t : FloerTime),
              Je.endo (e.loop (t : FloerTime)) (A_src.frame (t : FloerTime) e_j)⟩ := by
            dsimp only [v_sec]; rw [if_neg hd1, hJ_eq]
          dsimp only [v_c, v_raw, c_scl, projDsFiberCLM]
          rw [hv_t, if_neg hd1, if_neg hd1, ContinuousLinearMap.smul_apply, _root_.map_smul,
            ← mfderivWithin_of_isOpen (chartAt T.B x₀).open_source hsrc_ch]
          rfl
      rw [hfd_eq, hv_c_eq]
      exact DFunLike.congr_fun hmf_comp _
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ ψ_log) U_log :=
      hψ_cd.fderiv_of_isOpen (m := ∞) hU_log_open
        (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    have hcomp_cd : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ ψ_log (t, γ_c t) (0, v_c t)) t₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (t, γ_c t)) t₀ :=
        contDiffAt_id.prod (hγ_cd.contDiffAt (hV_open.mem_nhds ht₀V))
      have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ ψ_log (t, γ_c t)) t₀ :=
        (hfd_cd.contDiffAt (hU_log_open.mem_nhds hpt_U)).comp t₀ h1
      have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => ((0 : ℝ), v_c t)) t₀ :=
        contDiffAt_const.prod (hv_c_cd.contDiffAt (hV_open.mem_nhds ht₀V))
      exact h2.clm_apply h3
    exact hcomp_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV'_open.mem_nhds ht₀V') hM_eq_V')
  have hM_cd : ContDiff ℝ ∞ M := by
    have hM_sum : M = fun t => ∑ j : Fin A_src.n,
        (ContinuousLinearMap.proj (R := ℝ) j).smulRight (M t (Pi.single j 1)) := by
      ext t v i
      have hv : v = ∑ j : Fin A_src.n, v j • (Pi.single j (1 : ℝ) : Fin A_src.n → ℝ) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_sum]
    refine ContDiff.sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Fin A_src.n → ℝ) (Fin A_tgt.n → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) j)).contDiff.comp (hcol_cd j)
  exact ⟨M, hM_cd, hM_per, hM_eq⟩

private lemma exists_patch_radius {X : FloerCylinderInput} (c : FloerNormChoice X) :
    ∃ R_p : ℝ, 0 ≤ R_p ∧ ∀ (j : Fin c.m) (y : PlaneCoord), y ∈ (c.patch j).region → |y 1| ≤ R_p := by
  have hbd : ∀ j : Fin c.m, ∃ Rj : ℝ, 0 ≤ Rj ∧
      ∀ y ∈ (c.patch j).region, |y 1| ≤ Rj := by
    intro j
    obtain ⟨B, hB⟩ := (c.patch j).isCompact_closure.exists_bound_of_continuousOn
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun y hy => ?_⟩
    have h1 : |y 1| ≤ B := by simpa only [Real.norm_eq_abs] using hB y (subset_closure hy)
    exact h1.trans (le_max_left _ _)
  choose Rj hRj_nn hRj using hbd
  refine ⟨∑ j : Fin c.m, Rj j, Finset.sum_nonneg fun j _ => hRj_nn j, fun j y hy => ?_⟩
  exact (hRj j y hy).trans (Finset.single_le_sum (fun i _ => hRj_nn i) (Finset.mem_univ j))

private lemma chartSobolevNorm_eq_zero_of_ae_zero {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNorm U k 2 f = 0 := by
  have hjet : HasChartWeakJet U k 2 f (fun _ _ => 0) := by
    intro ab _
    have hw : ∀ w : List PlaneCoord, chartWeakDerivWord U w f (fun _ => (0 : ℝ)) := by
      intro w
      induction w with
      | nil => exact hf
      | cons v w ih => exact ⟨fun _ => 0, ih, weakDeriv_zero' U v⟩
    exact ⟨hw _, Memℒp.zero⟩
  have hpow0 : chartSobolevNormPow U k 2 f = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc chartSobolevNormPow U k 2 f
        ≤ chartJetNormPow U k 2 (fun _ _ => 0) := iInf₂_le (fun _ _ => (0 : ℝ)) hjet
      _ = 0 := by simp [chartJetNormPow]
  simp [chartSobolevNorm, chartSobolevENorm, hpow0]

private lemma targetNorm_eq_single_end_tail
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b : Bool) {R_p : ℝ}
    (hRp : ∀ (j : Fin m.tgt.choice.m) (y : PlaneCoord),
      y ∈ (m.tgt.choice.patch j).region → |y 1| ≤ R_p)
    {w : m.Y} {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hw : m.tgt.rel w η)
    (hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max R_p m.tgt.choice.cut → η (reflectAt b y) = 0) :
    ‖w‖ = ∑ d : Fin 2, floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr b (m.tgt.choice.tube b)
        (fun y => η y (planeDir d))) := by
  rw [m.tgt.isRealization.norm_rep w η hw]
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  refine Finset.sum_congr rfl fun d _ => ?_
  have hhref : ∀ y : PlaneCoord, reflectAt b (reflectAt b y) = y := fun y => by
    cases b <;> ext i <;> fin_cases i <;> simp [reflectAt, planeDir]; ring
  have hvan_plain : ∀ᵐ y : PlaneCoord,
      (if b then y 1 else -y 1) ≤ max R_p m.tgt.choice.cut → η y = 0 := by
    cases b with
    | true => exact hvan
    | false =>
      have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
      have href_eq : ∀ y : PlaneCoord,
          (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
            reflectAt false y := fun y => by
        ext i; fin_cases i <;>
          simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]; ring
      filter_upwards [hmp.quasiMeasurePreserving.ae hvan] with y hy hle
      rw [href_eq] at hy
      have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      have h2 := hy (by rw [h1]; exact hle)
      rwa [hhref] at h2
  have hpatches : ∑ j : Fin m.tgt.choice.m,
      chartSobolevNormVec (m.tgt.choice.patch j).region (k - 1) 2
        ((m.tgt.choice.patch j).expr (fun y => η y (planeDir d))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    refine chartSobolevNorm_eq_zero_of_ae_zero ?_
    filter_upwards [ae_restrict_of_ae hvan_plain,
      ae_restrict_mem (m.tgt.choice.patch j).isOpen_region.measurableSet] with y hy hyP
    have habs : |y 1| ≤ R_p := hRp j y hyP
    have hle : (if b then y 1 else -y 1) ≤ max R_p m.tgt.choice.cut := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (neg_le_abs (y 1)).trans (habs.trans (le_max_left _ _))
      · simp only [↓reduceIte]
        exact (le_abs_self (y 1)).trans (habs.trans (le_max_left _ _))
    simp [FloerPatch.expr, hy hle]
  have hopp : floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr (!b) (m.tgt.choice.tube (!b))
        (fun y => η y (planeDir d))) = 0 := by
    have h0 : m.stage.includeData.1.raw.tubeExpr (!b) (m.tgt.choice.tube (!b))
        (fun y => η y (planeDir d)) =ᵐ[volume.restrict (endStrip m.tgt.choice.cut)]
        fun _ => (0 : Fin (m.tgt.choice.tube (!b)).n → ℝ) := by
      have hae_opp : ∀ᵐ y : PlaneCoord,
          -y 1 ≤ max R_p m.tgt.choice.cut → η (reflectAt (!b) y) = 0 := by
        cases b with
        | true =>
          have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
          have href_eq : ∀ y : PlaneCoord,
              (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
                reflectAt false y := fun y => by
            ext i; fin_cases i <;>
              simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
                Tube.refl1, reflectAt, planeDir]; ring
          filter_upwards [hmp.quasiMeasurePreserving.ae hvan_plain] with y hy hle
          rw [href_eq] at hy
          have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
          exact hy (by simp only [↓reduceIte, h1]; exact hle)
        | false =>
          filter_upwards [hvan_plain] with y hy hle
          exact hy (by simpa only [Bool.false_eq_true, ↓reduceIte] using hle)
      filter_upwards [ae_restrict_of_ae hae_opp,
        ae_restrict_mem (isOpen_endStrip' m.tgt.choice.cut).measurableSet] with y hy hyS
      have hcut0 : 0 ≤ m.tgt.choice.cut := m.tgt.choice.zero_le_cut
      have hy1 : m.tgt.choice.cut < y 1 := hyS
      have hη0 : η (reflectAt (!b) y) = 0 :=
        hy (by linarith [le_max_right R_p m.tgt.choice.cut])
      simp [FloerCylinderInput.tubeExpr, hη0]
    rw [(floerTailNorm_congr_ae h0).2, floerTailNorm_zero']
  change (∑ j : Fin m.tgt.choice.m,
      chartSobolevNormVec (m.tgt.choice.patch j).region (k - 1) 2
        ((m.tgt.choice.patch j).expr (fun y => η y (planeDir d)))) +
      ∑ b' : Bool, floerTailNorm (k - 1) δ m.tgt.choice.cut
        (m.stage.includeData.1.raw.tubeExpr b' (m.tgt.choice.tube b')
          (fun y => η y (planeDir d))) = _
  rw [hpatches, zero_add]
  cases b
  · rw [Fintype.sum_bool]
    change floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr true (m.tgt.choice.tube true)
        (fun y => η y (planeDir d))) = 0 at hopp
    rw [hopp, zero_add]
  · rw [Fintype.sum_bool]
    change floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr false (m.tgt.choice.tube false)
        (fun y => η y (planeDir d))) = 0 at hopp
    rw [hopp, add_zero]

private lemma mfderiv_tube_congr_pt
    {T : FloerTarget} {r : FloerEnd T} (A : FloerTube r) (τ : FloerTime)
    {q₁ q₂ : T.M} (hq : q₁ = q₂) (v : T.E) :
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log τ) q₁ v : Fin A.n → ℝ) =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log τ) q₂ v := by
  subst hq; rfl

private lemma smoothEnd_map_pos
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ} (hSmooth : IsSmoothEndConstantAt m R₀)
    (t : FloerTime) (s : ℝ) (hs : (R₀ : ℝ) + 1 ≤ s) :
    m.stage.map.u (t, s) = p.loop t := by
  obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
  have h1 : (!₂[t₀, s] : PlaneCoord) 1 = s := rfl
  have h0 : (!₂[t₀, s] : PlaneCoord) 0 = t₀ := rfl
  have hpos : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h := hSmooth.2 !₂[t₀, s] (by rw [h1, abs_of_nonneg hpos]; linarith)
  change m.stage.map.u (((!₂[t₀, s] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s] : PlaneCoord) 1) = _ at h
  rw [h0, h1, if_pos hpos] at h
  exact h

private lemma smoothEnd_map_neg
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ} (hSmooth : IsSmoothEndConstantAt m R₀)
    (t : FloerTime) (s : ℝ) (hs : s ≤ -(R₀ : ℝ) - 1) :
    m.stage.map.u (t, s) = q.loop t := by
  obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
  have h1 : (!₂[t₀, s] : PlaneCoord) 1 = s := rfl
  have h0 : (!₂[t₀, s] : PlaneCoord) 0 = t₀ := rfl
  have hneg : s < 0 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h := hSmooth.2 !₂[t₀, s] (by rw [h1, abs_of_neg hneg]; linarith)
  change m.stage.map.u (((!₂[t₀, s] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s] : PlaneCoord) 1) = _ at h
  rw [h0, h1, if_neg (not_le.mpr hneg)] at h
  exact h

private lemma isLocalSobolev_mono_order {X : FloerCylinderInput} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {f : FloerAlong X} (hf : X.IsLocalSobolev m₂ f) : X.IsLocalSobolev m₁ f :=
  fun P i => isChartSobolev_mono_order hm (hf P i)

end TubeMatrix

/-! ### Section 5: Proof of `EndpointLeftIterTubeProjBundle` -/

section MainProofs

private lemma crossProjDs_neg_to_pos_proved :
    ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
      {R₀ : ℕ} (hSmooth₁ : IsSmoothEndConstantAt m₁ R₀) (hSmooth₂ : IsSmoothEndConstantAt m₂ R₀)
      {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0),
      ∃ (C L₀ : ℝ), 0 ≤ C ∧ (R₀ : ℝ) + 4 ≤ L₀ ∧
        ∀ (S c : ℝ), L₀ ≤ c → c + 1 + L₀ ≤ S →
          ∃ K : m₁.W →L[ℝ] m₂.Y,
            (∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
              m₂.tgt.rel (K w₁)
                (fun z => ψ (z 1 - c) • endpointProjDs q m₂.stage.path.plus z (ξ₁ (z - !₂[0, S])))) ∧
            ‖K‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) := by
  intro T p q r k δ m₁ m₂ R₀ hSmooth₁ hSmooth₂ ψ hψ hψ_supp
  have hδ_pos : 0 < δ := m₂.stage.small.2.1
  have h4k : 4 ≤ k - 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.four_le_pred_order
      m₂.stage.includeData.1
  obtain ⟨Rp₂, hRp₂_nn, hRp₂⟩ := exists_patch_radius m₂.tgt.choice
  obtain ⟨Bψ, hBψ_nn, hBψ⟩ := exists_psi_deriv_bound (k - 1) hψ hψ_supp
  set Ccut : ℝ := tailCutoffConst (k - 1) Bψ
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBψ_nn
  let A₁s : FloerTube q := m₁.src.choice.tube false
  let A₂t : FloerTube q := m₂.tgt.choice.tube true
  choose M hM_cd hM_per hM_eq using fun d : Fin 2 =>
    exists_endpointProjDs_tube_matrix m₂ true A₁s A₂t d
  choose CM hCM_nn hCM using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M d) (hM_cd d) (hM_per d)
  set C : ℝ := Ccut * (CM 0 + CM 1)
  have hC_nn : 0 ≤ C := by
    have h0 := hCM_nn 0; have h1 := hCM_nn 1; dsimp only [C]; positivity
  set L₀ : ℝ := max (max ((R₀ : ℝ) + 4) (max (m₁.R : ℝ) (m₂.R : ℝ) + 4))
    (max (max Rp₂ m₂.tgt.choice.cut) m₁.src.choice.cut + 4)
  have hL₀_R0 : (R₀ : ℝ) + 4 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀_m1R : (m₁.R : ℝ) + 4 ≤ L₀ :=
    (add_le_add_right (le_max_left _ _) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL₀_m2R : (m₂.R : ℝ) + 4 ≤ L₀ :=
    (add_le_add_right (le_max_right _ _) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL₀_Rp2 : Rp₂ + 4 ≤ L₀ :=
    (add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 4).trans (le_max_right _ _)
  have hL₀_c2t : m₂.tgt.choice.cut + 4 ≤ L₀ :=
    (add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 4).trans (le_max_right _ _)
  have hL₀_c1s : m₁.src.choice.cut + 4 ≤ L₀ :=
    (add_le_add_right (le_max_right _ _) 4).trans (le_max_right _ _)
  refine ⟨C, L₀, hC_nn, hL₀_R0, fun S c hc hS => ?_⟩
  let ηOf : (PlaneCoord → T.E) → PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    fun ξ₁ z => ψ (z 1 - c) • endpointProjDs q m₂.stage.path.plus z (ξ₁ (z - !₂[0, S]))
  let φ : ℝ → ℝ := fun s => ψ (s - c)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.sub contDiff_const)
  have hφ0 : ∀ t : ℝ, t ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ t → φ t = 0 := fun t ht => by
    dsimp only [φ]
    exact psi_eq_zero_of_not_Ioo hψ hψ_supp (ht.imp (fun h => by linarith) (fun h => by linarith))
  have hφB : ∀ j ≤ k - 1, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ Bψ := fun j hj t => by
    have hfun : φ = fun s => ψ (s + (-c)) := funext fun s => by simp [φ, sub_eq_add_neg]
    rw [hfun, iteratedDeriv_comp_add ψ hψ (-c)]
    exact hBψ j hj _
  -- Step 1: For any `w₁` and `ξ₁` with `m₁.src.rel w₁ ξ₁`, `ηOf ξ₁ ∈ m₂.tgt.choice.targetCarrier`
  -- and its tail norm on the positive end is bounded by `C * exp (δ * (2*(c+1) - S)) * ‖w₁‖`.
  have hmem_and_bound : ∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
      ηOf ξ₁ ∈ m₂.tgt.choice.targetCarrier ∧
      ∑ d : Fin 2, floerTailNorm (k - 1) δ m₂.tgt.choice.cut
        (m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir d))) ≤
        C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by
    intro w₁ ξ₁ hξ₁
    have hξ₁_mem := m₁.src.isRealization.rep_mem w₁ ξ₁ hξ₁
    -- 1a. `IsPeriodicAE (ηOf ξ₁)`
    have hper : IsPeriodicAE (ηOf ξ₁) := by
      have hsh := Seminorm.ae_shift (-!₂[0, S] : PlaneCoord) hξ₁_mem.1
      filter_upwards [hsh] with z hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
      have harg : (z + planeDir 0) - !₂[0, S] = (z - !₂[0, S]) + planeDir 0 := by abel
      have hz' : ξ₁ ((z - !₂[0, S]) + planeDir 0) = ξ₁ (z - !₂[0, S]) := by
        simpa [sub_eq_add_neg] using hz
      dsimp only [ηOf]
      rw [h1, harg, hz', endpointProjDs_add_planeDir0]
    -- 1b. `AntiLinearForm`
    have hanti : AntiLinearForm m₂.stage.includeData.1.raw (ηOf ξ₁) := by
      refine Filter.Eventually.of_forall fun z v => ?_
      change (ψ (z 1 - c) • endpointProjDs q m₂.stage.path.plus z (ξ₁ (z - !₂[0, S]))) (planeRot v) =
        -((m₂.stage.path.J (z 1)).endo (m₂.stage.includeData.1.raw.liftMap z)
          ((ψ (z 1 - c) • endpointProjDs q m₂.stage.path.plus z (ξ₁ (z - !₂[0, S]))) v))
      by_cases hzc : z 1 ∈ Set.Icc c (c + 1)
      · have hJ : m₂.stage.path.J (z 1) = m₂.stage.path.plus :=
          (m₂.stage.right (z 1) (by linarith [hzc.1])).2
        have hu : m₂.stage.includeData.1.raw.liftMap z = q.loop (z 0 : FloerTime) :=
          smoothEnd_map_pos hSmooth₂ (z 0 : FloerTime) (z 1) (by linarith [hzc.1])
        simp only [ContinuousLinearMap.smul_apply]
        rw [endpointProjDs_antiLinear_pt, smul_neg, _root_.map_smul, hJ]
        change -(ψ (z 1 - c) • m₂.stage.path.plus.endo (q.loop (z 0 : FloerTime)) _) =
          -(ψ (z 1 - c) • m₂.stage.path.plus.endo (m₂.stage.includeData.1.raw.liftMap z) _)
        rw [hu]
      · have hψ0 : ψ (z 1 - c) = 0 := hψ_supp (z 1 - c) (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
        rw [hψ0, zero_smul]; simp
    -- 1c. `IsLocalSobolev (k - 1)` for `d = 1` and `d = 0`
    have hloc1 : m₂.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ₁ z (planeDir 1)) := by
      let ψ₁ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ψ (s - c)
      have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := contDiff_const.mul hφ_cd
      have hψ₁_supp : tsupport ψ₁ ⊆ Set.Ioo (c - 1) (c + 2) := by
        have hsub : Function.support ψ₁ ⊆ Set.Icc c (c + 1) := by
          intro s hs
          by_contra hnot
          have h0 : ψ (s - c) = 0 := hψ_supp (s - c) (fun h => hnot ⟨by linarith [h.1], by linarith [h.2]⟩)
          exact hs (by simp [ψ₁, h0])
        exact (closure_minimal hsub isClosed_Icc).trans (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hshift := isLocalSobolev_shiftCutoff (T := T)
        (X_a := m₁.stage.includeData.1.raw) (X_b := m₂.stage.includeData.1.raw)
        rfl rfl (k - 1) S hψ₁_cd isOpen_Ioo hψ₁_supp
        (fun s hs t => by
          change m₂.stage.map.u (t, s) = m₁.stage.map.u (t, s - S)
          rw [smoothEnd_map_pos hSmooth₂ t s (by linarith [hs.1]),
              smoothEnd_map_neg hSmooth₁ t (s - S) (by linarith [hs.2])])
        (isLocalSobolev_mono_order (Nat.sub_le k 1) hξ₁_mem.2.1)
      have heq : (fun z : PlaneCoord => ηOf ξ₁ z (planeDir 1)) =
          fun z => ψ₁ (z 1) • ξ₁ (z - !₂[0, S]) := by
        ext z
        dsimp only [ηOf, ψ₁]
        rw [ContinuousLinearMap.smul_apply, endpointProjDs_dir1, smul_smul, mul_comm]
      rw [heq]; exact hshift
    have hloc0 : m₂.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ₁ z (planeDir 0)) := by
      have hj := isLocalSobolev_neg (jField_local m₂.stage.includeData.1 h4k (Nat.sub_le k 1) _ hloc1)
      have heq : (fun z : PlaneCoord => ηOf ξ₁ z (planeDir 0)) =
          fun z => -jField m₂.stage.includeData.1.raw (fun y => ηOf ξ₁ y (planeDir 1)) z := by
        ext z
        dsimp only [ηOf, jField]
        by_cases hzc : z 1 ∈ Set.Icc c (c + 1)
        · have hJ : m₂.stage.path.J (z 1) = m₂.stage.path.plus :=
            (m₂.stage.right (z 1) (by linarith [hzc.1])).2
          have hu : m₂.stage.includeData.1.raw.liftMap z = q.loop (z 0 : FloerTime) :=
            smoothEnd_map_pos hSmooth₂ (z 0 : FloerTime) (z 1) (by linarith [hzc.1])
          rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            endpointProjDs_dir0, endpointProjDs_dir1]
          change ψ (z 1 - c) • (-(1 / 2 : ℝ)) • m₂.stage.path.plus.endo (q.loop (z 0 : FloerTime)) _ =
            -((m₂.stage.path.J (z 1)).endo (m₂.stage.includeData.1.raw.liftMap z)
              (ψ (z 1 - c) • (1 / 2 : ℝ) • _))
          rw [hJ, hu, _root_.map_smul, _root_.map_smul, neg_smul, smul_neg]
        · have hψ0 : ψ (z 1 - c) = 0 := hψ_supp (z 1 - c) (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
          simp [hψ0]
      rw [heq]; exact hj
    -- 1d. Opposite end `b = false` tail is 0
    have htail_false : ∀ d : Fin 2, IsFloerTail (k - 1) δ m₂.tgt.choice.cut
        (m₂.stage.includeData.1.raw.tubeExpr false (m₂.tgt.choice.tube false)
          (fun z => ηOf ξ₁ z (planeDir d))) := by
      intro d
      have h0 : m₂.stage.includeData.1.raw.tubeExpr false (m₂.tgt.choice.tube false)
          (fun z => ηOf ξ₁ z (planeDir d)) =ᵐ[volume.restrict (endStrip m₂.tgt.choice.cut)]
          fun _ => (0 : Fin (m₂.tgt.choice.tube false).n → ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' m₂.tgt.choice.cut).measurableSet] with y hy
        have hcut0 : 0 ≤ m₂.tgt.choice.cut := m₂.tgt.choice.zero_le_cut
        have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        have hψ0 : ψ ((reflectAt false y) 1 - c) = 0 :=
          psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by rw [h1]; linarith [show m₂.tgt.choice.cut < y 1 from hy]))
        simp [FloerCylinderInput.tubeExpr, ηOf, hψ0]
      exact (floerTailNorm_congr_ae h0).1.2 (isFloerTail_zero' (k - 1) δ m₂.tgt.choice.cut)
    -- 1e. Positive end `b = true` tail and norm bound
    let g₁ : PlaneCoord → Fin A₁s.n → ℝ :=
      m₁.stage.includeData.1.raw.tubeExpr false A₁s ξ₁
    have hg₁_tail : IsFloerTail (k - 1) δ m₁.src.choice.cut g₁ :=
      (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ₁_mem.2.2 false)).1
    have hg₁_norm : floerTailNorm (k - 1) δ m₁.src.choice.cut g₁ ≤ ‖w₁‖ := by
      calc floerTailNorm (k - 1) δ m₁.src.choice.cut g₁
          ≤ floerTailNorm k δ m₁.src.choice.cut g₁ :=
            (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ₁_mem.2.2 false)).2
        _ ≤ m₁.src.choice.sourceNorm ξ₁ := by
            unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
            have h1 : 0 ≤ ∑ j : Fin m₁.src.choice.m,
                chartSobolevNormVec (m₁.src.choice.patch j).region k 2
                  ((m₁.src.choice.patch j).expr ξ₁) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            have h2 : floerTailNorm k δ m₁.src.choice.cut g₁ ≤
                ∑ b' : Bool, floerTailNorm k δ m₁.src.choice.cut
                  (m₁.stage.includeData.1.raw.tubeExpr b' (m₁.src.choice.tube b') ξ₁) :=
              Finset.single_le_sum
                (f := fun b' : Bool => floerTailNorm k δ m₁.src.choice.cut
                  (m₁.stage.includeData.1.raw.tubeExpr b' (m₁.src.choice.tube b') ξ₁))
                (fun _ _ => floerTailNorm_nonneg) (Finset.mem_univ false)
            exact le_add_of_nonneg_of_le h1 h2
        _ = ‖w₁‖ := (m₁.src.isRealization.norm_rep w₁ ξ₁ hξ₁).symm
    have hcomp : ∀ d : Fin 2,
        IsFloerTail (k - 1) δ m₂.tgt.choice.cut
          (m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir d))) ∧
        floerTailNorm (k - 1) δ m₂.tgt.choice.cut
          (m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir d))) ≤
          Ccut * CM d * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by
      intro d
      have hM_mul := hCM d m₁.src.choice.cut g₁ hg₁_tail
      have hcut_mul := floerTailNorm_reflectShift_cutoff_le (n := A₂t.n) (m := k - 1)
        (δ := δ) (N := m₂.tgt.choice.cut) (M₁ := c - 1) (M₂ := c + 1)
        (N_src := m₁.src.choice.cut + 1) (L := S / 2) (B := Bψ)
        hδ_pos.le (by linarith) (by linarith) (by linarith) hBψ_nn
        hφ_cd hφ0 hφB hM_mul.1
      have hae_eq : m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir d))
          =ᵐ[volume.restrict (endStrip m₂.tgt.choice.cut)]
          fun y => φ (y 1) • M d ((reflectShift (S / 2) y) 0) (g₁ (reflectShift (S / 2) y)) := by
        refine Filter.Eventually.of_forall fun y => ?_
        have harg_eq : y - !₂[0, S] = reflectAt false (reflectShift (S / 2) y) := by
          ext i; fin_cases i <;> simp [reflectAt, reflectShift, planeDir]; ring
        by_cases hsupp : y 1 ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ y 1
        · have hφ0y : φ (y 1) = 0 := hφ0 (y 1) hsupp
          have hη0 : ηOf ξ₁ y = 0 := by dsimp only [ηOf]; change φ (y 1) • _ = 0; rw [hφ0y, zero_smul]
          simp [FloerCylinderInput.tubeExpr, show reflectAt true y = y from rfl, hη0, hφ0y]
        · push_neg at hsupp
          have hout2 : m₂.stage.map.outward true y = q.loop (y 0 : FloerTime) :=
            smoothEnd_map_pos hSmooth₂ (y 0 : FloerTime) (y 1) (by linarith)
          have hout1 : m₁.stage.map.outward false (reflectShift (S / 2) y) = q.loop (y 0 : FloerTime) := by
            change m₁.stage.map.u (((reflectShift (S / 2) y) 0 : FloerTime), -(reflectShift (S / 2) y) 1) = _
            rw [reflectShift_zero, reflectShift_one]
            exact smoothEnd_map_neg hSmooth₁ (y 0 : FloerTime) (-(2 * (S / 2) - y 1)) (by linarith)
          have hte : m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir d)) y =
              φ (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (q.loop (y 0 : FloerTime))
                (endpointProjDs q m₂.stage.path.plus y (ξ₁ (reflectAt false (reflectShift (S / 2) y))) (planeDir d)) := by
            change mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
              (m₂.stage.map.outward true y)
              (φ (y 1) • endpointProjDs q m₂.stage.path.plus y (ξ₁ (y - !₂[0, S])) (planeDir d)) = _
            rw [harg_eq, _root_.map_smul]
            exact congrArg (φ (y 1) • ·) (mfderiv_tube_congr_pt A₂t (y 0 : FloerTime) hout2 _)
          have hM_eq' : mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
              (q.loop (y 0 : FloerTime))
              (endpointProjDs q m₂.stage.path.plus y (ξ₁ (reflectAt false (reflectShift (S / 2) y))) (planeDir d)) =
            M d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₁s.n → ℝ) (A₁s.log (y 0 : FloerTime))
              (q.loop (y 0 : FloerTime))
              (ξ₁ (reflectAt false (reflectShift (S / 2) y)))) :=
            hM_eq d y (ξ₁ (reflectAt false (reflectShift (S / 2) y)))
          dsimp only
          rw [hte, hM_eq', reflectShift_zero]
          congr 2
          exact (mfderiv_tube_congr_pt A₁s (y 0 : FloerTime) hout1
            (ξ₁ (reflectAt false (reflectShift (S / 2) y)))).symm
      refine ⟨(floerTailNorm_congr_ae hae_eq).1.2 hcut_mul.1, ?_⟩
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hexp_eq : Real.exp (2 * δ * (c + 1 - S / 2)) = Real.exp (δ * (2 * (c + 1) - S)) := by
        congr 1; ring
      calc floerTailNorm (k - 1) δ m₂.tgt.choice.cut
            (fun y => φ (y 1) • M d ((reflectShift (S / 2) y) 0) (g₁ (reflectShift (S / 2) y)))
          ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) *
              floerTailNorm (k - 1) δ (m₁.src.choice.cut + 1) (fun y => M d (y 0) (g₁ y)) := by
            rw [← hexp_eq]; exact hcut_mul.2
        _ ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) * (CM d * floerTailNorm (k - 1) δ m₁.src.choice.cut g₁) :=
            mul_le_mul_of_nonneg_left hM_mul.2 (by positivity)
        _ ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) * (CM d * ‖w₁‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg₁_norm (hCM_nn d)) (by positivity)
        _ = Ccut * CM d * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by ring
    refine ⟨⟨hper, hanti, fun d => ⟨?_, fun b => ?_⟩⟩, ?_⟩
    · fin_cases d
      · exact hloc0
      · exact hloc1
    · cases b
      · exact htail_false d
      · exact (hcomp d).1
    · rw [Fin.sum_univ_two]
      calc floerTailNorm (k - 1) δ m₂.tgt.choice.cut
              (m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir 0))) +
            floerTailNorm (k - 1) δ m₂.tgt.choice.cut
              (m₂.stage.includeData.1.raw.tubeExpr true A₂t (fun z => ηOf ξ₁ z (planeDir 1)))
          ≤ Ccut * CM 0 * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ +
            Ccut * CM 1 * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ :=
            add_le_add (hcomp 0).2 (hcomp 1).2
        _ = C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by dsimp only [C]; ring
  -- Step 2: Build `K : m₁.W →L[ℝ] m₂.Y` via `m₂.tgt.isRealization.surj` + `LinearMap.mkContinuous`
  have hEx : ∀ w₁ : m₁.W, ∃ y : m₂.Y,
      (∀ ξ₁, m₁.src.rel w₁ ξ₁ → m₂.tgt.rel y (ηOf ξ₁)) ∧
      ‖y‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by
    intro w₁
    obtain ⟨ξ₀, hξ₀⟩ := m₁.src.isRealization.exists_rep w₁
    obtain ⟨hmem₀, hbd₀⟩ := hmem_and_bound w₁ ξ₀ hξ₀
    obtain ⟨y, hy⟩ := m₂.tgt.isRealization.surj (ηOf ξ₀) hmem₀
    have hrel_all : ∀ ξ₁, m₁.src.rel w₁ ξ₁ → m₂.tgt.rel y (ηOf ξ₁) := by
      intro ξ₁ hξ₁
      have hae_ξ : AEEqOnPlane ξ₀ ξ₁ := sourceModel_rel_ae_eq m₁.src hξ₀ hξ₁
      have hae_η : AEEqOnPlane (ηOf ξ₀) (ηOf ξ₁) := by
        filter_upwards [Seminorm.ae_shift (-!₂[0, S] : PlaneCoord) hae_ξ] with z hz
        have hz' : ξ₀ (z - !₂[0, S]) = ξ₁ (z - !₂[0, S]) := by simpa [sub_eq_add_neg] using hz
        dsimp only [ηOf]; rw [hz']
      exact m₂.tgt.ae_rep y (ηOf ξ₀) (ηOf ξ₁) hy hae_η (hmem_and_bound w₁ ξ₁ hξ₁).1
    have hvan : ∀ᵐ z : PlaneCoord, z 1 ≤ max Rp₂ m₂.tgt.choice.cut → ηOf ξ₀ (reflectAt true z) = 0 :=
      Filter.Eventually.of_forall fun z hz => by
        have hmax : max Rp₂ m₂.tgt.choice.cut ≤ c - 4 := max_le (by linarith) (by linarith)
        have hψ0 : ψ (z 1 - c) = 0 :=
          psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by linarith))
        dsimp only [ηOf]; rw [show reflectAt true z = z from rfl, hψ0, zero_smul]
    have hnorm : ‖y‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₁‖ := by
      rw [targetNorm_eq_single_end_tail m₂ true hRp₂ hy hvan]
      exact hbd₀
    exact ⟨y, hrel_all, hnorm⟩
  choose K_fun hK_rel hK_norm using hEx
  let K_lin : m₁.W →ₗ[ℝ] m₂.Y :=
    { toFun := K_fun
      map_add' := fun u v => by
        obtain ⟨ξu, hξu⟩ := m₁.src.isRealization.exists_rep u
        obtain ⟨ξv, hξv⟩ := m₁.src.isRealization.exists_rep v
        have hsum_rel : m₁.src.rel (u + v) (ξu + ξv) := m₁.src.isRealization.rel_add u v ξu ξv hξu hξv
        have h1 : m₂.tgt.rel (K_fun (u + v)) (ηOf (ξu + ξv)) := hK_rel (u + v) (ξu + ξv) hsum_rel
        have h2 : m₂.tgt.rel (K_fun u + K_fun v) (ηOf ξu + ηOf ξv) :=
          m₂.tgt.isRealization.rel_add _ _ _ _ (hK_rel u ξu hξu) (hK_rel v ξv hξv)
        have heq : ηOf (ξu + ξv) = ηOf ξu + ηOf ξv := by
          ext z w; dsimp only [ηOf]; rw [Pi.add_apply, Pi.add_apply, endpointProjDs_add, smul_add]
        rw [heq] at h1
        exact m₂.tgt.isRealization.unique _ _ _ h1 h2
      map_smul' := fun a u => by
        obtain ⟨ξu, hξu⟩ := m₁.src.isRealization.exists_rep u
        have hsm_rel : m₁.src.rel (a • u) (a • ξu) := m₁.src.isRealization.rel_smul a u ξu hξu
        have h1 : m₂.tgt.rel (K_fun (a • u)) (ηOf (a • ξu)) := hK_rel (a • u) (a • ξu) hsm_rel
        have h2 : m₂.tgt.rel (a • K_fun u) (a • ηOf ξu) :=
          m₂.tgt.isRealization.rel_smul a _ _ (hK_rel u ξu hξu)
        have heq : ηOf (a • ξu) = a • ηOf ξu := by
          ext z w; dsimp only [ηOf]; rw [Pi.smul_apply, Pi.smul_apply, endpointProjDs_smul, smul_comm]
        rw [heq] at h1
        exact m₂.tgt.isRealization.unique _ _ _ h1 h2 }
  refine ⟨K_lin.mkContinuous (C * Real.exp (δ * (2 * (c + 1) - S))) hK_norm,
    fun w₁ ξ₁ hξ₁ => hK_rel w₁ ξ₁ hξ₁,
    LinearMap.mkContinuous_norm_le _ (mul_nonneg hC_nn (Real.exp_pos _).le) _⟩

private lemma crossProjDs_pos_to_neg_proved :
    ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
      {R₀ : ℕ} (hSmooth₁ : IsSmoothEndConstantAt m₁ R₀) (hSmooth₂ : IsSmoothEndConstantAt m₂ R₀)
      {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0),
      ∃ (C L₀ : ℝ), 0 ≤ C ∧ (R₀ : ℝ) + 4 ≤ L₀ ∧
        ∀ (S c : ℝ), L₀ ≤ c → c + 1 + L₀ ≤ S →
          ∃ K : m₂.W →L[ℝ] m₁.Y,
            (∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
              m₁.tgt.rel (K w₂)
                (fun z => ψ (-(z 1) - c) • endpointProjDs q m₁.stage.path.minus z (ξ₂ (z + !₂[0, S])))) ∧
            ‖K‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) := by
  intro T p q r k δ m₁ m₂ R₀ hSmooth₁ hSmooth₂ ψ hψ hψ_supp
  have hδ_pos : 0 < δ := m₁.stage.small.2.1
  have h4k : 4 ≤ k - 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.four_le_pred_order
      m₁.stage.includeData.1
  obtain ⟨Rp₁, hRp₁_nn, hRp₁⟩ := exists_patch_radius m₁.tgt.choice
  obtain ⟨Bψ, hBψ_nn, hBψ⟩ := exists_psi_deriv_bound (k - 1) hψ hψ_supp
  set Ccut : ℝ := tailCutoffConst (k - 1) Bψ
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBψ_nn
  let A₂s : FloerTube q := m₂.src.choice.tube true
  let A₁t : FloerTube q := m₁.tgt.choice.tube false
  choose M hM_cd hM_per hM_eq using fun d : Fin 2 =>
    exists_endpointProjDs_tube_matrix m₁ false A₂s A₁t d
  choose CM hCM_nn hCM using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M d) (hM_cd d) (hM_per d)
  set C : ℝ := Ccut * (CM 0 + CM 1)
  have hC_nn : 0 ≤ C := by
    have h0 := hCM_nn 0; have h1 := hCM_nn 1; dsimp only [C]; positivity
  set L₀ : ℝ := max (max ((R₀ : ℝ) + 4) (max (m₁.R : ℝ) (m₂.R : ℝ) + 4))
    (max (max Rp₁ m₁.tgt.choice.cut) m₂.src.choice.cut + 4)
  have hL₀_R0 : (R₀ : ℝ) + 4 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀_m1R : (m₁.R : ℝ) + 4 ≤ L₀ :=
    (add_le_add_right (le_max_left _ _) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL₀_m2R : (m₂.R : ℝ) + 4 ≤ L₀ :=
    (add_le_add_right (le_max_right _ _) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL₀_Rp1 : Rp₁ + 4 ≤ L₀ :=
    (add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 4).trans (le_max_right _ _)
  have hL₀_c1t : m₁.tgt.choice.cut + 4 ≤ L₀ :=
    (add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 4).trans (le_max_right _ _)
  have hL₀_c2s : m₂.src.choice.cut + 4 ≤ L₀ :=
    (add_le_add_right (le_max_right _ _) 4).trans (le_max_right _ _)
  refine ⟨C, L₀, hC_nn, hL₀_R0, fun S c hc hS => ?_⟩
  let ηOf : (PlaneCoord → T.E) → PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    fun ξ₂ z => ψ (-(z 1) - c) • endpointProjDs q m₁.stage.path.minus z (ξ₂ (z + !₂[0, S]))
  let φ : ℝ → ℝ := fun s => ψ (s - c)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.sub contDiff_const)
  have hφ0 : ∀ t : ℝ, t ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ t → φ t = 0 := fun t ht => by
    dsimp only [φ]
    exact psi_eq_zero_of_not_Ioo hψ hψ_supp (ht.imp (fun h => by linarith) (fun h => by linarith))
  have hφB : ∀ j ≤ k - 1, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ Bψ := fun j hj t => by
    have hfun : φ = fun s => ψ (s + (-c)) := funext fun s => by simp [φ, sub_eq_add_neg]
    rw [hfun, iteratedDeriv_comp_add ψ hψ (-c)]
    exact hBψ j hj _
  have hmem_and_bound : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      ηOf ξ₂ ∈ m₁.tgt.choice.targetCarrier ∧
      ∑ d : Fin 2, floerTailNorm (k - 1) δ m₁.tgt.choice.cut
        (m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir d))) ≤
        C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by
    intro w₂ ξ₂ hξ₂
    have hξ₂_mem := m₂.src.isRealization.rep_mem w₂ ξ₂ hξ₂
    -- 1a. `IsPeriodicAE`
    have hper : IsPeriodicAE (ηOf ξ₂) := by
      have hsh := Seminorm.ae_shift (!₂[0, S] : PlaneCoord) hξ₂_mem.1
      filter_upwards [hsh] with z hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
      have harg : (z + planeDir 0) + !₂[0, S] = (z + !₂[0, S]) + planeDir 0 := by abel
      dsimp only [ηOf]
      rw [h1, harg, hz, endpointProjDs_add_planeDir0]
    -- 1b. `AntiLinearForm`
    have hanti : AntiLinearForm m₁.stage.includeData.1.raw (ηOf ξ₂) := by
      refine Filter.Eventually.of_forall fun z v => ?_
      change (ψ (-(z 1) - c) • endpointProjDs q m₁.stage.path.minus z (ξ₂ (z + !₂[0, S]))) (planeRot v) =
        -((m₁.stage.path.J (z 1)).endo (m₁.stage.includeData.1.raw.liftMap z)
          ((ψ (-(z 1) - c) • endpointProjDs q m₁.stage.path.minus z (ξ₂ (z + !₂[0, S]))) v))
      by_cases hzc : -(z 1) ∈ Set.Icc c (c + 1)
      · have hJ : m₁.stage.path.J (z 1) = m₁.stage.path.minus :=
          (m₁.stage.left (z 1) (by linarith [hzc.1])).2
        have hu : m₁.stage.includeData.1.raw.liftMap z = q.loop (z 0 : FloerTime) :=
          smoothEnd_map_neg hSmooth₁ (z 0 : FloerTime) (z 1) (by linarith [hzc.1])
        simp only [ContinuousLinearMap.smul_apply]
        rw [endpointProjDs_antiLinear_pt, smul_neg, _root_.map_smul, hJ]
        change -(ψ (-(z 1) - c) • m₁.stage.path.minus.endo (q.loop (z 0 : FloerTime)) _) =
          -(ψ (-(z 1) - c) • m₁.stage.path.minus.endo (m₁.stage.includeData.1.raw.liftMap z) _)
        rw [hu]
      · have hψ0 : ψ (-(z 1) - c) = 0 :=
          hψ_supp (-(z 1) - c) (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
        rw [hψ0, zero_smul]; simp
    -- 1c. `IsLocalSobolev (k - 1)` for `d = 1` and `d = 0`
    have hloc1 : m₁.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ₂ z (planeDir 1)) := by
      let ψ₁ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ψ (-s - c)
      have hψ₁_cd : ContDiff ℝ ∞ ψ₁ :=
        contDiff_const.mul (hψ.comp (contDiff_id.neg.sub contDiff_const))
      have hψ₁_supp : tsupport ψ₁ ⊆ Set.Ioo (-(c + 2)) (-(c - 1)) := by
        have hsub : Function.support ψ₁ ⊆ Set.Icc (-(c + 1)) (-c) := by
          intro s hs
          by_contra hnot
          have h0 : ψ (-s - c) = 0 :=
            hψ_supp (-s - c) (fun h => hnot ⟨by linarith [h.2], by linarith [h.1]⟩)
          exact hs (by simp [ψ₁, h0])
        exact (closure_minimal hsub isClosed_Icc).trans (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hshift := isLocalSobolev_shiftCutoff (T := T)
        (X_a := m₂.stage.includeData.1.raw) (X_b := m₁.stage.includeData.1.raw)
        rfl rfl (k - 1) (-S) hψ₁_cd isOpen_Ioo hψ₁_supp
        (fun s hs t => by
          change m₁.stage.map.u (t, s) = m₂.stage.map.u (t, s - (-S))
          rw [smoothEnd_map_neg hSmooth₁ t s (by linarith [hs.2]),
              smoothEnd_map_pos hSmooth₂ t (s - (-S)) (by linarith [hs.1])])
        (isLocalSobolev_mono_order (Nat.sub_le k 1) hξ₂_mem.2.1)
      have heq : (fun z : PlaneCoord => ηOf ξ₂ z (planeDir 1)) =
          fun z => ψ₁ (z 1) • ξ₂ (z - !₂[0, -S]) := by
        ext z
        have hsub : z - !₂[0, -S] = z + !₂[0, S] := by ext i; fin_cases i <;> simp
        dsimp only [ηOf, ψ₁]
        rw [hsub, ContinuousLinearMap.smul_apply, endpointProjDs_dir1, smul_smul, mul_comm]
      rw [heq]; exact hshift
    have hloc0 : m₁.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ₂ z (planeDir 0)) := by
      have hj := isLocalSobolev_neg (jField_local m₁.stage.includeData.1 h4k (Nat.sub_le k 1) _ hloc1)
      have heq : (fun z : PlaneCoord => ηOf ξ₂ z (planeDir 0)) =
          fun z => -jField m₁.stage.includeData.1.raw (fun y => ηOf ξ₂ y (planeDir 1)) z := by
        ext z
        dsimp only [ηOf, jField]
        by_cases hzc : -(z 1) ∈ Set.Icc c (c + 1)
        · have hJ : m₁.stage.path.J (z 1) = m₁.stage.path.minus :=
            (m₁.stage.left (z 1) (by linarith [hzc.1])).2
          have hu : m₁.stage.includeData.1.raw.liftMap z = q.loop (z 0 : FloerTime) :=
            smoothEnd_map_neg hSmooth₁ (z 0 : FloerTime) (z 1) (by linarith [hzc.1])
          rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            endpointProjDs_dir0, endpointProjDs_dir1]
          change ψ (-(z 1) - c) • (-(1 / 2 : ℝ)) • m₁.stage.path.minus.endo (q.loop (z 0 : FloerTime)) _ =
            -((m₁.stage.path.J (z 1)).endo (m₁.stage.includeData.1.raw.liftMap z)
              (ψ (-(z 1) - c) • (1 / 2 : ℝ) • _))
          rw [hJ, hu, _root_.map_smul, _root_.map_smul, neg_smul, smul_neg]
        · have hψ0 : ψ (-(z 1) - c) = 0 :=
            hψ_supp (-(z 1) - c) (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
          simp [hψ0]
      rw [heq]; exact hj
    -- 1d. Opposite end `b = true` tail is 0
    have htail_true : ∀ d : Fin 2, IsFloerTail (k - 1) δ m₁.tgt.choice.cut
        (m₁.stage.includeData.1.raw.tubeExpr true (m₁.tgt.choice.tube true)
          (fun z => ηOf ξ₂ z (planeDir d))) := by
      intro d
      have h0 : m₁.stage.includeData.1.raw.tubeExpr true (m₁.tgt.choice.tube true)
          (fun z => ηOf ξ₂ z (planeDir d)) =ᵐ[volume.restrict (endStrip m₁.tgt.choice.cut)]
          fun _ => (0 : Fin (m₁.tgt.choice.tube true).n → ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' m₁.tgt.choice.cut).measurableSet] with y hy
        have hcut0 : 0 ≤ m₁.tgt.choice.cut := m₁.tgt.choice.zero_le_cut
        have hψ0 : ψ (-(y 1) - c) = 0 :=
          psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by linarith [show m₁.tgt.choice.cut < y 1 from hy]))
        simp [FloerCylinderInput.tubeExpr, show reflectAt true y = y from rfl, ηOf, hψ0]
      exact (floerTailNorm_congr_ae h0).1.2 (isFloerTail_zero' (k - 1) δ m₁.tgt.choice.cut)
    -- 1e. Negative end `b = false` tail and norm bound
    let g₂ : PlaneCoord → Fin A₂s.n → ℝ :=
      m₂.stage.includeData.1.raw.tubeExpr true A₂s ξ₂
    have hg₂_tail : IsFloerTail (k - 1) δ m₂.src.choice.cut g₂ :=
      (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ₂_mem.2.2 true)).1
    have hg₂_norm : floerTailNorm (k - 1) δ m₂.src.choice.cut g₂ ≤ ‖w₂‖ := by
      calc floerTailNorm (k - 1) δ m₂.src.choice.cut g₂
          ≤ floerTailNorm k δ m₂.src.choice.cut g₂ :=
            (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ₂_mem.2.2 true)).2
        _ ≤ m₂.src.choice.sourceNorm ξ₂ := by
            unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
            have h1 : 0 ≤ ∑ j : Fin m₂.src.choice.m,
                chartSobolevNormVec (m₂.src.choice.patch j).region k 2
                  ((m₂.src.choice.patch j).expr ξ₂) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            have h2 : floerTailNorm k δ m₂.src.choice.cut g₂ ≤
                ∑ b' : Bool, floerTailNorm k δ m₂.src.choice.cut
                  (m₂.stage.includeData.1.raw.tubeExpr b' (m₂.src.choice.tube b') ξ₂) :=
              Finset.single_le_sum
                (f := fun b' : Bool => floerTailNorm k δ m₂.src.choice.cut
                  (m₂.stage.includeData.1.raw.tubeExpr b' (m₂.src.choice.tube b') ξ₂))
                (fun _ _ => floerTailNorm_nonneg) (Finset.mem_univ true)
            exact le_add_of_nonneg_of_le h1 h2
        _ = ‖w₂‖ := (m₂.src.isRealization.norm_rep w₂ ξ₂ hξ₂).symm
    have hcomp : ∀ d : Fin 2,
        IsFloerTail (k - 1) δ m₁.tgt.choice.cut
          (m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir d))) ∧
        floerTailNorm (k - 1) δ m₁.tgt.choice.cut
          (m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir d))) ≤
          Ccut * CM d * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by
      intro d
      have hM_mul := hCM d m₂.src.choice.cut g₂ hg₂_tail
      have hcut_mul := floerTailNorm_reflectShift_cutoff_le (n := A₁t.n) (m := k - 1)
        (δ := δ) (N := m₁.tgt.choice.cut) (M₁ := c - 1) (M₂ := c + 1)
        (N_src := m₂.src.choice.cut + 1) (L := S / 2) (B := Bψ)
        hδ_pos.le (by linarith) (by linarith) (by linarith) hBψ_nn
        hφ_cd hφ0 hφB hM_mul.1
      have hae_eq : m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir d))
          =ᵐ[volume.restrict (endStrip m₁.tgt.choice.cut)]
          fun y => φ (y 1) • M d ((reflectShift (S / 2) y) 0) (g₂ (reflectShift (S / 2) y)) := by
        refine Filter.Eventually.of_forall fun y => ?_
        have hy1_r : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        have hy0_r : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have harg_eq : reflectAt false y + !₂[0, S] = reflectShift (S / 2) y := by
          ext i; fin_cases i <;> simp [reflectAt, reflectShift, planeDir]; ring
        have hφ_eq : ψ (-(reflectAt false y) 1 - c) = φ (y 1) := by
          dsimp only [φ]; rw [hy1_r, neg_neg]
        by_cases hsupp : y 1 ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ y 1
        · have hφ0y : φ (y 1) = 0 := hφ0 (y 1) hsupp
          have hη0 : ηOf ξ₂ (reflectAt false y) = 0 := by
            dsimp only [ηOf]; rw [hφ_eq, hφ0y, zero_smul]
          simp [FloerCylinderInput.tubeExpr, hη0, hφ0y]
        · push_neg at hsupp
          have hout1 : m₁.stage.map.outward false y = q.loop (y 0 : FloerTime) :=
            smoothEnd_map_neg hSmooth₁ (y 0 : FloerTime) (-y 1) (by linarith)
          have hout2 : m₂.stage.map.outward true (reflectShift (S / 2) y) = q.loop (y 0 : FloerTime) := by
            change m₂.stage.map.u (((reflectShift (S / 2) y) 0 : FloerTime), (reflectShift (S / 2) y) 1) = _
            rw [reflectShift_zero, reflectShift_one]
            exact smoothEnd_map_pos hSmooth₂ (y 0 : FloerTime) (2 * (S / 2) - y 1) (by linarith)
          have hproj_y0 : endpointProjDs q m₁.stage.path.minus (reflectAt false y)
              (ξ₂ (reflectShift (S / 2) y)) (planeDir d) =
              endpointProjDs q m₁.stage.path.minus y (ξ₂ (reflectShift (S / 2) y)) (planeDir d) := by
            unfold endpointProjDs; rw [hy0_r]
          have hte : m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir d)) y =
              φ (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₁t.n → ℝ) (A₁t.log (y 0 : FloerTime))
                (q.loop (y 0 : FloerTime))
                (endpointProjDs q m₁.stage.path.minus y (ξ₂ (reflectShift (S / 2) y)) (planeDir d)) := by
            change mfderiv T.I 𝓘(ℝ, Fin A₁t.n → ℝ) (A₁t.log (y 0 : FloerTime))
              (m₁.stage.map.outward false y)
              (ψ (-(reflectAt false y) 1 - c) • endpointProjDs q m₁.stage.path.minus (reflectAt false y)
                (ξ₂ (reflectAt false y + !₂[0, S])) (planeDir d)) = _
            rw [hφ_eq, harg_eq, hproj_y0, _root_.map_smul]
            exact congrArg (φ (y 1) • ·) (mfderiv_tube_congr_pt A₁t (y 0 : FloerTime) hout1 _)
          have hM_eq' : mfderiv T.I 𝓘(ℝ, Fin A₁t.n → ℝ) (A₁t.log (y 0 : FloerTime))
              (q.loop (y 0 : FloerTime))
              (endpointProjDs q m₁.stage.path.minus y (ξ₂ (reflectShift (S / 2) y)) (planeDir d)) =
            M d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₂s.n → ℝ) (A₂s.log (y 0 : FloerTime))
              (q.loop (y 0 : FloerTime))
              (ξ₂ (reflectShift (S / 2) y))) :=
            hM_eq d y (ξ₂ (reflectShift (S / 2) y))
          dsimp only
          rw [hte, hM_eq', reflectShift_zero]
          congr 2
          exact (mfderiv_tube_congr_pt A₂s (y 0 : FloerTime) hout2 (ξ₂ (reflectShift (S / 2) y))).symm
      refine ⟨(floerTailNorm_congr_ae hae_eq).1.2 hcut_mul.1, ?_⟩
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hexp_eq : Real.exp (2 * δ * (c + 1 - S / 2)) = Real.exp (δ * (2 * (c + 1) - S)) := by
        congr 1; ring
      calc floerTailNorm (k - 1) δ m₁.tgt.choice.cut
            (fun y => φ (y 1) • M d ((reflectShift (S / 2) y) 0) (g₂ (reflectShift (S / 2) y)))
          ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) *
              floerTailNorm (k - 1) δ (m₂.src.choice.cut + 1) (fun y => M d (y 0) (g₂ y)) := by
            rw [← hexp_eq]; exact hcut_mul.2
        _ ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) * (CM d * floerTailNorm (k - 1) δ m₂.src.choice.cut g₂) :=
            mul_le_mul_of_nonneg_left hM_mul.2 (by positivity)
        _ ≤ Ccut * Real.exp (δ * (2 * (c + 1) - S)) * (CM d * ‖w₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg₂_norm (hCM_nn d)) (by positivity)
        _ = Ccut * CM d * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by ring
    refine ⟨⟨hper, hanti, fun d => ⟨?_, fun b => ?_⟩⟩, ?_⟩
    · fin_cases d
      · exact hloc0
      · exact hloc1
    · cases b
      · exact (hcomp d).1
      · exact htail_true d
    · rw [Fin.sum_univ_two]
      calc floerTailNorm (k - 1) δ m₁.tgt.choice.cut
              (m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir 0))) +
            floerTailNorm (k - 1) δ m₁.tgt.choice.cut
              (m₁.stage.includeData.1.raw.tubeExpr false A₁t (fun z => ηOf ξ₂ z (planeDir 1)))
          ≤ Ccut * CM 0 * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ +
            Ccut * CM 1 * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ :=
            add_le_add (hcomp 0).2 (hcomp 1).2
        _ = C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by dsimp only [C]; ring
  have hEx : ∀ w₂ : m₂.W, ∃ y : m₁.Y,
      (∀ ξ₂, m₂.src.rel w₂ ξ₂ → m₁.tgt.rel y (ηOf ξ₂)) ∧
      ‖y‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by
    intro w₂
    obtain ⟨ξ₀, hξ₀⟩ := m₂.src.isRealization.exists_rep w₂
    obtain ⟨hmem₀, hbd₀⟩ := hmem_and_bound w₂ ξ₀ hξ₀
    obtain ⟨y, hy⟩ := m₁.tgt.isRealization.surj (ηOf ξ₀) hmem₀
    have hrel_all : ∀ ξ₂, m₂.src.rel w₂ ξ₂ → m₁.tgt.rel y (ηOf ξ₂) := by
      intro ξ₂ hξ₂
      have hae_ξ : AEEqOnPlane ξ₀ ξ₂ := sourceModel_rel_ae_eq m₂.src hξ₀ hξ₂
      have hae_η : AEEqOnPlane (ηOf ξ₀) (ηOf ξ₂) := by
        filter_upwards [Seminorm.ae_shift (!₂[0, S] : PlaneCoord) hae_ξ] with z hz
        dsimp only [ηOf]; rw [hz]
      exact m₁.tgt.ae_rep y (ηOf ξ₀) (ηOf ξ₂) hy hae_η (hmem_and_bound w₂ ξ₂ hξ₂).1
    have hvan : ∀ᵐ z : PlaneCoord, z 1 ≤ max Rp₁ m₁.tgt.choice.cut → ηOf ξ₀ (reflectAt false z) = 0 :=
      Filter.Eventually.of_forall fun z hz => by
        have h1 : (reflectAt false z) 1 = -z 1 := by simp [reflectAt, planeDir]; ring
        have hmax : max Rp₁ m₁.tgt.choice.cut ≤ c - 4 := max_le (by linarith) (by linarith)
        have hψ0 : ψ (-(reflectAt false z) 1 - c) = 0 := by
          rw [h1, neg_neg]
          exact psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by linarith))
        dsimp only [ηOf]; rw [hψ0, zero_smul]
    have hnorm : ‖y‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S)) * ‖w₂‖ := by
      rw [targetNorm_eq_single_end_tail m₁ false hRp₁ hy hvan]
      exact hbd₀
    exact ⟨y, hrel_all, hnorm⟩
  choose K_fun hK_rel hK_norm using hEx
  let K_lin : m₂.W →ₗ[ℝ] m₁.Y :=
    { toFun := K_fun
      map_add' := fun u v => by
        obtain ⟨ξu, hξu⟩ := m₂.src.isRealization.exists_rep u
        obtain ⟨ξv, hξv⟩ := m₂.src.isRealization.exists_rep v
        have hsum_rel : m₂.src.rel (u + v) (ξu + ξv) := m₂.src.isRealization.rel_add u v ξu ξv hξu hξv
        have h1 : m₁.tgt.rel (K_fun (u + v)) (ηOf (ξu + ξv)) := hK_rel (u + v) (ξu + ξv) hsum_rel
        have h2 : m₁.tgt.rel (K_fun u + K_fun v) (ηOf ξu + ηOf ξv) :=
          m₁.tgt.isRealization.rel_add _ _ _ _ (hK_rel u ξu hξu) (hK_rel v ξv hξv)
        have heq : ηOf (ξu + ξv) = ηOf ξu + ηOf ξv := by
          ext z w; dsimp only [ηOf]; rw [Pi.add_apply, Pi.add_apply, endpointProjDs_add, smul_add]
        rw [heq] at h1
        exact m₁.tgt.isRealization.unique _ _ _ h1 h2
      map_smul' := fun a u => by
        obtain ⟨ξu, hξu⟩ := m₂.src.isRealization.exists_rep u
        have hsm_rel : m₂.src.rel (a • u) (a • ξu) := m₂.src.isRealization.rel_smul a u ξu hξu
        have h1 : m₁.tgt.rel (K_fun (a • u)) (ηOf (a • ξu)) := hK_rel (a • u) (a • ξu) hsm_rel
        have h2 : m₁.tgt.rel (a • K_fun u) (a • ηOf ξu) :=
          m₁.tgt.isRealization.rel_smul a _ _ (hK_rel u ξu hξu)
        have heq : ηOf (a • ξu) = a • ηOf ξu := by
          ext z w; dsimp only [ηOf]; rw [Pi.smul_apply, Pi.smul_apply, endpointProjDs_smul, smul_comm]
        rw [heq] at h1
        exact m₁.tgt.isRealization.unique _ _ _ h1 h2 }
  refine ⟨K_lin.mkContinuous (C * Real.exp (δ * (2 * (c + 1) - S))) hK_norm,
    fun w₂ ξ₂ hξ₂ => hK_rel w₂ ξ₂ hξ₂,
    LinearMap.mkContinuous_norm_le _ (mul_nonneg hC_nn (Real.exp_pos _).le) _⟩

private lemma selfTailProjDs_tendsto_zero_proved :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) {R₀ : ℕ} (hSmooth : IsSmoothEndConstantAt m R₀)
      (b_end : Bool) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0)
      (w : m.W) {ε : ℝ} (hε : 0 < ε),
      let e : FloerEnd T := floerOrbitAt p q b_end
      let Je : AlmostComplexStructure T.I T.M := if b_end then m.stage.path.plus else m.stage.path.minus
      ∃ c₀ : ℝ, (R₀ : ℝ) + 4 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        ∃ y : m.Y,
          (∀ ξ : PlaneCoord → T.E, m.src.rel w ξ →
            m.tgt.rel y (fun z => ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z))) ∧
          ‖y‖ ≤ ε := by
  intro T p q k δ m R₀ hSmooth b_end ψ hψ hψ_supp w ε hε e Je
  have hδ_pos : 0 < δ := m.stage.small.2.1
  have h4k : 4 ≤ k - 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.four_le_pred_order
      m.stage.includeData.1
  obtain ⟨Rp, hRp_nn, hRp⟩ := exists_patch_radius m.tgt.choice
  obtain ⟨Bψ, hBψ_nn, hBψ⟩ := exists_psi_deriv_bound (k - 1) hψ hψ_supp
  set Ccut : ℝ := tailCutoffConst (k - 1) Bψ
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBψ_nn
  let A_s : FloerTube e := m.src.choice.tube b_end
  let A_t : FloerTube e := m.tgt.choice.tube b_end
  choose M hM_cd hM_per hM_eq using fun d : Fin 2 =>
    exists_endpointProjDs_tube_matrix m b_end A_s A_t d
  choose CM hCM_nn hCM using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M d) (hM_cd d) (hM_per d)
  set C_tot : ℝ := Ccut * (CM 0 + CM 1) + 1
  have hCtot_pos : 0 < C_tot := by
    have h0 := hCM_nn 0; have h1 := hCM_nn 1; dsimp only [C_tot]; positivity
  obtain ⟨ξ₀, hξ₀⟩ := m.src.isRealization.exists_rep w
  have hξ₀_mem := m.src.isRealization.rep_mem w ξ₀ hξ₀
  let g₀ : PlaneCoord → Fin A_s.n → ℝ := m.stage.includeData.1.raw.tubeExpr b_end A_s ξ₀
  have hg₀_tail : IsFloerTail (k - 1) δ m.src.choice.cut g₀ :=
    (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ₀_mem.2.2 b_end)).1
  obtain ⟨M_tail, hMtail_ge, hMtail⟩ := floerTailNorm_tendsto_zero hg₀_tail (div_pos hε hCtot_pos)
  set c₀ : ℝ := max (max ((R₀ : ℝ) + 4) (max (m.R : ℝ) (max Rp m.tgt.choice.cut) + 4))
    (max m.src.choice.cut M_tail + 4)
  have hc₀_R0 : (R₀ : ℝ) + 4 ≤ c₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hc₀_mR : (m.R : ℝ) + 4 ≤ c₀ :=
    (add_le_add_right (le_max_left _ _) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc₀_Rp : Rp + 4 ≤ c₀ :=
    (add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc₀_ct : m.tgt.choice.cut + 4 ≤ c₀ :=
    (add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) 4).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc₀_cs : m.src.choice.cut + 4 ≤ c₀ :=
    (add_le_add_right (le_max_left _ _) 4).trans (le_max_right _ _)
  have hc₀_Mt : M_tail + 4 ≤ c₀ :=
    (add_le_add_right (le_max_right _ _) 4).trans (le_max_right _ _)
  refine ⟨c₀, hc₀_R0, fun c hc => ?_⟩
  let ηOf : (PlaneCoord → T.E) → PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    fun ξ z => ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z)
  let φ : ℝ → ℝ := fun s => ψ (s - c)
  have hφ_cd : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.sub contDiff_const)
  have hφ0 : ∀ t : ℝ, t ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ t → φ t = 0 := fun t ht => by
    dsimp only [φ]
    exact psi_eq_zero_of_not_Ioo hψ hψ_supp (ht.imp (fun h => by linarith) (fun h => by linarith))
  have hφB : ∀ j ≤ k - 1, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ Bψ := fun j hj t => by
    have hfun : φ = fun s => ψ (s + (-c)) := funext fun s => by simp [φ, sub_eq_add_neg]
    rw [hfun, iteratedDeriv_comp_add ψ hψ (-c)]
    exact hBψ j hj _
  have hJ_on_supp : ∀ s : ℝ, (if b_end then s else -s) ∈ Set.Icc c (c + 1) →
      m.stage.path.J s = Je := fun s hs => by
    cases b_end with
    | true => exact (m.stage.right s (by simp only [↓reduceIte] at hs; linarith [hs.1])).2
    | false => exact (m.stage.left s (by simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith [hs.1])).2
  have hu_on_supp : ∀ (t : FloerTime) (s : ℝ), (if b_end then s else -s) ∈ Set.Icc c (c + 1) →
      m.stage.map.u (t, s) = e.loop t := fun t s hs => by
    cases b_end with
    | true => exact smoothEnd_map_pos hSmooth t s (by simp only [↓reduceIte] at hs; linarith [hs.1])
    | false => exact smoothEnd_map_neg hSmooth t s (by simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith [hs.1])
  -- Prove membership in `m.tgt.choice.targetCarrier` for ANY `ξ` with `m.src.rel w ξ`
  have hmem_of_rel : ∀ ξ : PlaneCoord → T.E, m.src.rel w ξ →
      ηOf ξ ∈ m.tgt.choice.targetCarrier := by
    intro ξ hξ
    have hξ_mem := m.src.isRealization.rep_mem w ξ hξ
    have hper : IsPeriodicAE (ηOf ξ) := by
      filter_upwards [hξ_mem.1] with z hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
      dsimp only [ηOf]; rw [h1, hz, endpointProjDs_add_planeDir0]
    have hanti : AntiLinearForm m.stage.includeData.1.raw (ηOf ξ) := by
      refine Filter.Eventually.of_forall fun z v => ?_
      change (ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z)) (planeRot v) =
        -((m.stage.path.J (z 1)).endo (m.stage.includeData.1.raw.liftMap z)
          ((ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z)) v))
      by_cases hzc : (if b_end then z 1 else -(z 1)) ∈ Set.Icc c (c + 1)
      · have hJ := hJ_on_supp (z 1) hzc
        have hu : m.stage.includeData.1.raw.liftMap z = e.loop (z 0 : FloerTime) :=
          hu_on_supp (z 0 : FloerTime) (z 1) hzc
        simp only [ContinuousLinearMap.smul_apply]
        rw [endpointProjDs_antiLinear_pt, smul_neg, _root_.map_smul, hJ]
        change -(ψ ((if b_end then z 1 else -(z 1)) - c) • Je.endo (e.loop (z 0 : FloerTime)) _) =
          -(ψ ((if b_end then z 1 else -(z 1)) - c) • Je.endo (m.stage.includeData.1.raw.liftMap z) _)
        rw [hu]
      · have hψ0 : ψ ((if b_end then z 1 else -(z 1)) - c) = 0 :=
          hψ_supp _ (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
        rw [hψ0, zero_smul]; simp
    have hloc1 : m.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ z (planeDir 1)) := by
      let ψ₁ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ψ ((if b_end then s else -s) - c)
      have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := by
        cases b_end with
        | true => exact contDiff_const.mul (hψ.comp (contDiff_id.sub contDiff_const))
        | false => exact contDiff_const.mul (hψ.comp (contDiff_id.neg.sub contDiff_const))
      have hshift := isLocalSobolev_shiftCutoff (T := T)
        (X_a := m.stage.includeData.1.raw) (X_b := m.stage.includeData.1.raw)
        rfl rfl (k - 1) 0 hψ₁_cd isOpen_univ (subset_univ _)
        (fun s _ t => by simp)
        (isLocalSobolev_mono_order (Nat.sub_le k 1) hξ_mem.2.1)
      have heq : (fun z : PlaneCoord => ηOf ξ z (planeDir 1)) =
          fun z => ψ₁ (z 1) • ξ (z - !₂[0, 0]) := by
        ext z
        have hz0 : z - !₂[0, (0 : ℝ)] = z := by ext i; fin_cases i <;> simp
        dsimp only [ηOf, ψ₁]
        rw [hz0, ContinuousLinearMap.smul_apply, endpointProjDs_dir1, smul_smul, mul_comm]
      rw [heq]; exact hshift
    have hloc0 : m.stage.includeData.1.raw.IsLocalSobolev (k - 1)
        (fun z => ηOf ξ z (planeDir 0)) := by
      have hj := isLocalSobolev_neg (jField_local m.stage.includeData.1 h4k (Nat.sub_le k 1) _ hloc1)
      have heq : (fun z : PlaneCoord => ηOf ξ z (planeDir 0)) =
          fun z => -jField m.stage.includeData.1.raw (fun y => ηOf ξ y (planeDir 1)) z := by
        ext z
        dsimp only [ηOf, jField]
        by_cases hzc : (if b_end then z 1 else -(z 1)) ∈ Set.Icc c (c + 1)
        · have hJ := hJ_on_supp (z 1) hzc
          have hu : m.stage.includeData.1.raw.liftMap z = e.loop (z 0 : FloerTime) :=
            hu_on_supp (z 0 : FloerTime) (z 1) hzc
          rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            endpointProjDs_dir0, endpointProjDs_dir1]
          change ψ ((if b_end then z 1 else -(z 1)) - c) • (-(1 / 2 : ℝ)) • Je.endo (e.loop (z 0 : FloerTime)) _ =
            -((m.stage.path.J (z 1)).endo (m.stage.includeData.1.raw.liftMap z)
              (ψ ((if b_end then z 1 else -(z 1)) - c) • (1 / 2 : ℝ) • _))
          rw [hJ, hu, _root_.map_smul, _root_.map_smul, neg_smul, smul_neg]
        · have hψ0 : ψ ((if b_end then z 1 else -(z 1)) - c) = 0 :=
            hψ_supp _ (fun h => hzc ⟨by linarith [h.1], by linarith [h.2]⟩)
          simp [hψ0]
      rw [heq]; exact hj
    have htail_opp : ∀ d : Fin 2, IsFloerTail (k - 1) δ m.tgt.choice.cut
        (m.stage.includeData.1.raw.tubeExpr (!b_end) (m.tgt.choice.tube (!b_end))
          (fun z => ηOf ξ z (planeDir d))) := by
      intro d
      have h0 : m.stage.includeData.1.raw.tubeExpr (!b_end) (m.tgt.choice.tube (!b_end))
          (fun z => ηOf ξ z (planeDir d)) =ᵐ[volume.restrict (endStrip m.tgt.choice.cut)]
          fun _ => (0 : Fin (m.tgt.choice.tube (!b_end)).n → ℝ) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' m.tgt.choice.cut).measurableSet] with y hy
        have hcut0 : 0 ≤ m.tgt.choice.cut := m.tgt.choice.zero_le_cut
        have harg : (if b_end then (reflectAt (!b_end) y) 1 else -((reflectAt (!b_end) y) 1)) = -y 1 := by
          cases b_end <;> simp [reflectAt, planeDir] <;> ring
        have hψ0 : ψ ((if b_end then (reflectAt (!b_end) y) 1 else -((reflectAt (!b_end) y) 1)) - c) = 0 := by
          rw [harg]
          exact psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by linarith [show m.tgt.choice.cut < y 1 from hy]))
        simp [FloerCylinderInput.tubeExpr, ηOf, hψ0]
      exact (floerTailNorm_congr_ae h0).1.2 (isFloerTail_zero' (k - 1) δ m.tgt.choice.cut)
    have htail_same : ∀ d : Fin 2, IsFloerTail (k - 1) δ m.tgt.choice.cut
        (m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ z (planeDir d))) := by
      intro d
      let g : PlaneCoord → Fin A_s.n → ℝ := m.stage.includeData.1.raw.tubeExpr b_end A_s ξ
      have hg_tail : IsFloerTail (k - 1) δ (c - 2) g :=
        (floerTailNorm_mono_cut (by linarith : m.src.choice.cut ≤ c - 2)
          (floerTailNorm_mono_order (Nat.sub_le k 1) (hξ_mem.2.2 b_end)).1).1
      have hM_mul := hCM d (c - 2) g hg_tail
      have hcut_mul := floerTailNorm_mul_cutoff_le (n := A_t.n) (m := k - 1)
        (δ := δ) (N := m.tgt.choice.cut) (M₁ := c - 1) (M₂ := c + 1) (B := Bψ)
        (by linarith) (by linarith) hBψ_nn hφ_cd hφ0 hφB
        ((show c - 2 + 1 = c - 1 by ring) ▸ hM_mul.1)
      have hae_eq : m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ z (planeDir d))
          =ᵐ[volume.restrict (endStrip m.tgt.choice.cut)]
          fun y => φ (y 1) • M d (y 0) (g y) := by
        refine Filter.Eventually.of_forall fun y => ?_
        have harg : (if b_end then (reflectAt b_end y) 1 else -((reflectAt b_end y) 1)) = y 1 := by
          cases b_end <;> simp [reflectAt, planeDir] <;> ring
        have hy0_r : (reflectAt b_end y) 0 = y 0 := by cases b_end <;> simp [reflectAt, planeDir]
        by_cases hsupp : y 1 ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ y 1
        · have hφ0y : φ (y 1) = 0 := hφ0 (y 1) hsupp
          have hη0 : ηOf ξ (reflectAt b_end y) = 0 := by
            dsimp only [ηOf]; rw [harg]; change φ (y 1) • _ = 0; rw [hφ0y, zero_smul]
          simp [FloerCylinderInput.tubeExpr, hη0, hφ0y]
        · push_neg at hsupp
          have hout : m.stage.map.outward b_end y = e.loop (y 0 : FloerTime) := by
            cases b_end with
            | true => exact smoothEnd_map_pos hSmooth (y 0 : FloerTime) (y 1) (by linarith)
            | false => exact smoothEnd_map_neg hSmooth (y 0 : FloerTime) (-y 1) (by linarith)
          have hproj_y0 : endpointProjDs e Je (reflectAt b_end y) (ξ (reflectAt b_end y)) (planeDir d) =
              endpointProjDs e Je y (ξ (reflectAt b_end y)) (planeDir d) := by
            unfold endpointProjDs; rw [hy0_r]
          have hte : m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ z (planeDir d)) y =
              φ (y 1) • mfderiv T.I 𝓘(ℝ, Fin A_t.n → ℝ) (A_t.log (y 0 : FloerTime))
                (e.loop (y 0 : FloerTime))
                (endpointProjDs e Je y (ξ (reflectAt b_end y)) (planeDir d)) := by
            change mfderiv T.I 𝓘(ℝ, Fin A_t.n → ℝ) (A_t.log (y 0 : FloerTime))
              (m.stage.map.outward b_end y)
              (ψ ((if b_end then (reflectAt b_end y) 1 else -((reflectAt b_end y) 1)) - c) •
                endpointProjDs e Je (reflectAt b_end y) (ξ (reflectAt b_end y)) (planeDir d)) = _
            rw [harg, hproj_y0, _root_.map_smul]
            exact congrArg (φ (y 1) • ·) (mfderiv_tube_congr_pt A_t (y 0 : FloerTime) hout _)
          rw [hte, hM_eq d y (ξ (reflectAt b_end y))]
          congr 2
          exact (mfderiv_tube_congr_pt A_s (y 0 : FloerTime) hout (ξ (reflectAt b_end y))).symm
      exact (floerTailNorm_congr_ae hae_eq).1.2 hcut_mul.1
    refine ⟨hper, hanti, fun d => ⟨?_, fun b => ?_⟩⟩
    · fin_cases d
      · exact hloc0
      · exact hloc1
    · by_cases hb : b = b_end
      · subst hb; exact htail_same d
      · have hbn : b = !b_end := by cases b <;> cases b_end <;> simp_all
        subst hbn; exact htail_opp d
  obtain ⟨y, hy⟩ := m.tgt.isRealization.surj (ηOf ξ₀) (hmem_of_rel ξ₀ hξ₀)
  refine ⟨y, ?_, ?_⟩
  · intro ξ hξ
    have hae_ξ : AEEqOnPlane ξ₀ ξ := sourceModel_rel_ae_eq m.src hξ₀ hξ
    have hae_η : AEEqOnPlane (ηOf ξ₀) (ηOf ξ) := by
      filter_upwards [hae_ξ] with z hz
      dsimp only [ηOf]; rw [hz]
    exact m.tgt.ae_rep y (ηOf ξ₀) (ηOf ξ) hy hae_η (hmem_of_rel ξ hξ)
  · have hvan : ∀ᵐ z : PlaneCoord, z 1 ≤ max Rp m.tgt.choice.cut → ηOf ξ₀ (reflectAt b_end z) = 0 :=
      Filter.Eventually.of_forall fun z hz => by
        have harg : (if b_end then (reflectAt b_end z) 1 else -((reflectAt b_end z) 1)) = z 1 := by
          cases b_end <;> simp [reflectAt, planeDir] <;> ring
        have hmax : max Rp m.tgt.choice.cut ≤ c - 4 := max_le (by linarith) (by linarith)
        have hψ0 : ψ ((if b_end then (reflectAt b_end z) 1 else -((reflectAt b_end z) 1)) - c) = 0 := by
          rw [harg]
          exact psi_eq_zero_of_not_Ioo hψ hψ_supp (Or.inl (by linarith))
        dsimp only [ηOf]; rw [hψ0, zero_smul]
    rw [targetNorm_eq_single_end_tail m b_end hRp hy hvan]
    have hcomp : ∀ d : Fin 2,
        floerTailNorm (k - 1) δ m.tgt.choice.cut
          (m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ₀ z (planeDir d))) ≤
        Ccut * CM d * (ε / C_tot) := by
      intro d
      have hg₀_c2 : IsFloerTail (k - 1) δ (c - 2) g₀ :=
        (floerTailNorm_mono_cut (by linarith : m.src.choice.cut ≤ c - 2) hg₀_tail).1
      have hM_mul := hCM d (c - 2) g₀ hg₀_c2
      have hcut_mul := floerTailNorm_mul_cutoff_le (n := A_t.n) (m := k - 1)
        (δ := δ) (N := m.tgt.choice.cut) (M₁ := c - 1) (M₂ := c + 1) (B := Bψ)
        (by linarith) (by linarith) hBψ_nn hφ_cd hφ0 hφB
        ((show c - 2 + 1 = c - 1 by ring) ▸ hM_mul.1)
      have hae_eq : m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ₀ z (planeDir d))
          =ᵐ[volume.restrict (endStrip m.tgt.choice.cut)]
          fun y => φ (y 1) • M d (y 0) (g₀ y) := by
        refine Filter.Eventually.of_forall fun y => ?_
        have harg : (if b_end then (reflectAt b_end y) 1 else -((reflectAt b_end y) 1)) = y 1 := by
          cases b_end <;> simp [reflectAt, planeDir] <;> ring
        have hy0_r : (reflectAt b_end y) 0 = y 0 := by cases b_end <;> simp [reflectAt, planeDir]
        by_cases hsupp : y 1 ≤ (c - 1) + 1 / 2 ∨ c + 1 ≤ y 1
        · have hφ0y : φ (y 1) = 0 := hφ0 (y 1) hsupp
          have hη0 : ηOf ξ₀ (reflectAt b_end y) = 0 := by
            dsimp only [ηOf]; rw [harg]; change φ (y 1) • _ = 0; rw [hφ0y, zero_smul]
          simp [FloerCylinderInput.tubeExpr, hη0, hφ0y]
        · push_neg at hsupp
          have hout : m.stage.map.outward b_end y = e.loop (y 0 : FloerTime) := by
            cases b_end with
            | true => exact smoothEnd_map_pos hSmooth (y 0 : FloerTime) (y 1) (by linarith)
            | false => exact smoothEnd_map_neg hSmooth (y 0 : FloerTime) (-y 1) (by linarith)
          have hproj_y0 : endpointProjDs e Je (reflectAt b_end y) (ξ₀ (reflectAt b_end y)) (planeDir d) =
              endpointProjDs e Je y (ξ₀ (reflectAt b_end y)) (planeDir d) := by
            unfold endpointProjDs; rw [hy0_r]
          have hte : m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ₀ z (planeDir d)) y =
              φ (y 1) • mfderiv T.I 𝓘(ℝ, Fin A_t.n → ℝ) (A_t.log (y 0 : FloerTime))
                (e.loop (y 0 : FloerTime))
                (endpointProjDs e Je y (ξ₀ (reflectAt b_end y)) (planeDir d)) := by
            change mfderiv T.I 𝓘(ℝ, Fin A_t.n → ℝ) (A_t.log (y 0 : FloerTime))
              (m.stage.map.outward b_end y)
              (ψ ((if b_end then (reflectAt b_end y) 1 else -((reflectAt b_end y) 1)) - c) •
                endpointProjDs e Je (reflectAt b_end y) (ξ₀ (reflectAt b_end y)) (planeDir d)) = _
            rw [harg, hproj_y0, _root_.map_smul]
            exact congrArg (φ (y 1) • ·) (mfderiv_tube_congr_pt A_t (y 0 : FloerTime) hout _)
          rw [hte, hM_eq d y (ξ₀ (reflectAt b_end y))]
          congr 2
          exact (mfderiv_tube_congr_pt A_s (y 0 : FloerTime) hout (ξ₀ (reflectAt b_end y))).symm
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hcut_eq : c - 2 + 1 = c - 1 := by ring
      calc floerTailNorm (k - 1) δ m.tgt.choice.cut (fun y => φ (y 1) • M d (y 0) (g₀ y))
          ≤ Ccut * floerTailNorm (k - 1) δ (c - 1) (fun y => M d (y 0) (g₀ y)) := hcut_mul.2
        _ ≤ Ccut * (CM d * floerTailNorm (k - 1) δ (c - 2) g₀) := by
            rw [← hcut_eq]; exact mul_le_mul_of_nonneg_left hM_mul.2 hCcut_nn
        _ ≤ Ccut * (CM d * (ε / C_tot)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMtail (c - 2) (by linarith)) (hCM_nn d)) hCcut_nn
        _ = Ccut * CM d * (ε / C_tot) := by ring
    rw [Fin.sum_univ_two]
    calc floerTailNorm (k - 1) δ m.tgt.choice.cut
            (m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ₀ z (planeDir 0))) +
          floerTailNorm (k - 1) δ m.tgt.choice.cut
            (m.stage.includeData.1.raw.tubeExpr b_end A_t (fun z => ηOf ξ₀ z (planeDir 1)))
        ≤ Ccut * CM 0 * (ε / C_tot) + Ccut * CM 1 * (ε / C_tot) := add_le_add (hcomp 0) (hcomp 1)
      _ = (Ccut * (CM 0 + CM 1)) * (ε / C_tot) := by ring
      _ ≤ C_tot * (ε / C_tot) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hCtot_pos).le
          dsimp only [C_tot]; linarith
      _ = ε := mul_div_cancel₀ ε hCtot_pos.ne'

theorem proved : EndpointLeftIterTubeProjBundle where
  crossProjDs_neg_to_pos := crossProjDs_neg_to_pos_proved
  crossProjDs_pos_to_neg := crossProjDs_pos_to_neg_proved
  selfTailProjDs_tendsto_zero := selfTailProjDs_tendsto_zero_proved

end MainProofs

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.TubeProj

end
