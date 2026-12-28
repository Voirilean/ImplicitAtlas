import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.OrdinaryComparisonRegression
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic

/-!
# Operator-norm continuity of end-identity smooth fibrewise multipliers

For a fixed cylinder input `x : FloerOperatorDatum` and a 1-parameter family of fibrewise linear
maps `M : ℝ → PlaneCoord → (T.E →L[ℝ] T.E)` that equals the identity at `s₀` and on the tails
`|y 1| ≥ endCut`, and whose local chart expression is `C^∞` on an open neighborhood of
`{s₀} × closure U_j`, proves that `‖M s - id‖ → 0` in the `alongNorm` (hence in operator norm on
any `FloerSourceModel` or `FloerTargetModel` of `x`) as `s → s₀`.

The proof avoids custom Sobolev calculus: on the tails (`endCut ≤ c.cut`) the difference vanishes
identically so `floerTailNorm = 0`, and on each patch `j` it invokes `Norms.Mult.local_continuity`
with the constant-difference parameter map `f_s y = ![s, y 1]`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

open Filter Topology MeasureTheory Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff ENNReal BigOperators

/-! ### Elementary tail and Sobolev norm helpers -/

/-- If a vector-valued function vanishes on `endStrip N`, its weighted tail norm is `0`. -/
theorem floerTailNorm_zero_of_eq_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hzero : ∀ y ∈ endStrip N, f y = 0) :
    floerTailNorm k δ N f = 0 := by
  have hG : FloerTailJet k N f (fun _ _ _ => 0) := by
    intro i ab _
    refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] (0 : PlaneCoord → ℝ) := by
      refine ae_restrict_of_forall_mem ?_ fun y hy => ?_
      · exact (isOpen_lt continuous_const (continuous_apply 1)).measurableSet
      · simp [hzero y hy]
    exact chartWeakDerivWord_zero (endStrip N) (chartDirectionWord ab) hae
  have hpow : floerTailJetPow (n := n) k δ N (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [floerTailJetPow]
  have hsq : floerTailNorm k δ N f ^ 2 ≤ 0 :=
    floerTailNorm_le_jet hG le_rfl (by rw [hpow]; simp)
  exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))

/-- Any `IsChartSobolev U k 2 f` has finite `chartSobolevENorm U k 2 f`. -/
theorem chartSobolevENorm_ne_top_of_sobolev {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : chartSobolevENorm U k 2 f ≠ ⊤ := by
  obtain ⟨G, hG⟩ := hf
  have hpow : chartSobolevNormPow U k 2 f < ⊤ := by
    unfold chartSobolevNormPow
    refine lt_of_le_of_lt (iInf₂_le G hG) ?_
    refine ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hlt := (hG ab hab).2.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)).1 hlt
  unfold chartSobolevENorm
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hpow.ne).ne

/-- Scaling bound `chartSobolevENorm U k 2 (c * f) ≤ |c| * chartSobolevENorm U k 2 f`. -/
theorem chartSobolevENorm_const_mul_le {U : Set PlaneCoord} {k : ℕ} (c : ℝ)
    (f : PlaneCoord → ℝ) :
    chartSobolevENorm U k 2 (fun y => c * f y) ≤
      ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
  by_cases hc : c = 0
  · subst hc
    have h0 : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (0 : ℝ)) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hw : HasChartWeakJet U k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
        ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet U k 2
      have hpow : chartSobolevNormPow U k 2 (fun _ : PlaneCoord => (0 : ℝ)) ≤ 0 := by
        unfold chartSobolevNormPow
        refine le_trans (iInf₂_le (fun _ _ => (0 : ℝ)) hw) ?_
        simp [chartJetNormPow]
      unfold chartSobolevENorm
      exact (ENNReal.rpow_le_rpow hpow (by norm_num)).trans (by simp)
    simp [h0]
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    have ha0 : ENNReal.ofReal |c| ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc_pos) ENNReal.ofReal_ne_top).ne'
    have hatop : ENNReal.ofReal |c| ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hpow : chartSobolevNormPow U k 2 (fun y => c * f y) ≤
        ENNReal.ofReal |c| ^ (2 : ℝ) * chartSobolevNormPow U k 2 f := by
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop)]
      refine le_iInf fun G => le_iInf fun hG => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop), mul_comm]
      have hGsm : HasChartWeakJet U k 2 (fun y => c * f y) (fun ab y => c * G ab y) :=
        ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet U k 2 c f G hG
      refine le_trans (iInf₂_le (fun ab y => c * G ab y) hGsm) (le_of_eq ?_)
      simp only [chartJetNormPow, ENNReal.toReal_ofNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← MeasureTheory.lintegral_const_mul' _ _ hatop]
      refine MeasureTheory.lintegral_congr fun y => ?_
      change ‖c * G ab y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal |c| ^ (2 : ℝ) * ‖G ab y‖ₑ ^ (2 : ℝ)
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_mul,
        ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    unfold chartSobolevENorm
    calc chartSobolevNormPow U k 2 (fun y => c * f y) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ (ENNReal.ofReal |c| ^ (2 : ℝ) * chartSobolevNormPow U k 2 f) ^
            (1 / (2 : ℝ≥0∞).toReal) :=
          ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = (ENNReal.ofReal |c| ^ (2 : ℝ)) ^ (1 / (2 : ℝ≥0∞).toReal) *
            chartSobolevNormPow U k 2 f ^ (1 / (2 : ℝ≥0∞).toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
          rw [← ENNReal.rpow_mul]; norm_num; rfl

/-- `chartSobolevENorm` of the zero function is `0`. -/
theorem chartSobolevENorm_zero {U : Set PlaneCoord} {k : ℕ} :
    chartSobolevENorm U k 2 (fun _ : PlaneCoord => (0 : ℝ)) = 0 := by
  have h := chartSobolevENorm_const_mul_le (U := U) (k := k) 0 (fun _ => 0)
  simp only [zero_mul, abs_zero, ENNReal.ofReal_zero] at h
  exact le_antisymm h (zero_le _)

/-- A `C^∞` function on `ℝ²` has finite `chartSobolevENorm` on any bounded open set `U`. -/
theorem chartSobolevENorm_of_contDiff_ne_top {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    chartSobolevENorm U k 2 f ≠ ⊤ :=
  chartSobolevENorm_ne_top_of_sobolev <|
    Rows.Evaluations.isChartSobolev_of_smoothOn hU isOpen_univ hUc subset_closure (subset_univ _)
      (fun m => (hf.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn) k

/-- `chartSobolevNormVec` equals the `toReal` of the sum of `chartSobolevENorm`s when finite. -/
theorem chartSobolevNormVec_le_of_enorm_sum {ι : Type*} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ ENNReal.ofReal C) :
    chartSobolevNormVec U k 2 f ≤ C := by
  have hfin : ∀ i, chartSobolevENorm U k 2 (fun y => f y i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hle)
  unfold chartSobolevNormVec chartSobolevNorm
  rw [← ENNReal.toReal_sum (fun i _ => hfin i), ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Sum of `chartSobolevENorm`s equals `ENNReal.ofReal (chartSobolevNormVec ...)` for Sobolev vecs. -/
theorem sum_enorm_eq_ofReal_normVec {ι : Type*} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) =
      ENNReal.ofReal (chartSobolevNormVec U k 2 f) := by
  have hfin : ∀ i, chartSobolevENorm U k 2 (fun y => f y i) ≠ ⊤ := fun i =>
    chartSobolevENorm_ne_top_of_sobolev (hf i)
  unfold chartSobolevNormVec chartSobolevNorm
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin i)).symm

/-! ### Nested norm choices with `cut ≥ endCut` -/

/-- A pair of `FloerNormChoice X`s with `endCut ≤ c.cut`, identical tubes, bases, and frames,
and relatively compactly nested patch regions `c.patch j ⋐ c'.patch j`. -/
structure NestedNormChoice (X : FloerCylinderInput) (endCut : ℝ) where
  c : FloerNormChoice X
  c' : FloerNormChoice X
  endCut_le : endCut ≤ c.cut
  m_eq : c'.m = c.m
  base_eq : ∀ j : Fin c.m, (c'.patch (Fin.cast m_eq.symm j)).base = (c.patch j).base
  dim_eq : ∀ j : Fin c.m, (c'.patch (Fin.cast m_eq.symm j)).dim = (c.patch j).dim
  frame_heq : ∀ j : Fin c.m, HEq (c'.patch (Fin.cast m_eq.symm j)).frame (c.patch j).frame
  relCompact : ∀ j : Fin c.m,
    IsChartRelCompact (c.patch j).region (c'.patch (Fin.cast m_eq.symm j)).region

/-- Every `FloerCylinderInput` admits a `NestedNormChoice X endCut`. -/
theorem nestedNormChoice_nonempty (X : FloerCylinderInput) (endCut : ℝ) :
    Nonempty (NestedNormChoice X endCut) := by
  classical
  have hA : ∀ b : Bool, Nonempty (FloerTube (floerOrbitAt X.p X.q b)) := fun b =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.floerTubeAnalysis.1
      X.target _
  let A := fun b => Classical.choice (hA b)
  obtain ⟨N, hin, hN⟩ := ((eventually_all.2 fun b =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.eventually_inTube
      X.map b (A b)).and (eventually_ge_atTop (max 0 endCut))).exists
  have hN0 : 0 ≤ N := le_trans (le_max_left 0 endCut) hN
  have hNe : endCut ≤ N := le_trans (le_max_right 0 endCut) hN
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y (2 * r) ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (Norm.continuous_liftMap X)).mem_nhds (mem_extChartAt_source (I := X.target.I) _))
    exact ⟨ρ / 2, half_pos hρ, by simpa [two_mul, add_halves] using hsub⟩
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (Norm.isCompact_core N hN0).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  letI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  let e : X.target.E ≃L[ℝ] (Fin (Module.finrank ℝ X.target.E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let P : PlaneCoord → FloerPatch X := fun y =>
    { base := X.liftMap y
      dim := Module.finrank ℝ X.target.E
      frame := e
      region := Metric.ball y (r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y (Metric.closedBall_subset_closedBall (by linarith [hr0 y])
        (Metric.closure_ball_subset_closedBall hz)) }
  let P' : PlaneCoord → FloerPatch X := fun y =>
    { base := X.liftMap y
      dim := Module.finrank ℝ X.target.E
      frame := e
      region := Metric.ball y (2 * r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (2 * r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y (Metric.closure_ball_subset_closedBall hz) }
  let c : FloerNormChoice X :=
    { cut := N
      zero_le_cut := hN0
      tube := A
      inTube := hin
      m := t.card
      patch := fun j => P (t.equivFin.symm j).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
        refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
        change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
          (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
        rw [Equiv.symm_apply_apply]
        exact hyz }
  let c' : FloerNormChoice X :=
    { cut := N
      zero_le_cut := hN0
      tube := A
      inTube := hin
      m := t.card
      patch := fun j => P' (t.equivFin.symm j).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
        refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
        change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
          (2 * r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
        rw [Equiv.symm_apply_apply]
        exact Metric.ball_subset_ball (by linarith [hr0 z]) hyz }
  refine ⟨{ c := c
            c' := c'
            endCut_le := hNe
            m_eq := rfl
            base_eq := fun _ => rfl
            dim_eq := fun _ => rfl
            frame_heq := fun _ => HEq.rfl
            relCompact := fun j => ?_ }⟩
  refine ⟨(c.patch j).isCompact_closure, ?_⟩
  change closure (Metric.ball (t.equivFin.symm j).1 (r (t.equivFin.symm j).1)) ⊆
    Metric.ball (t.equivFin.symm j).1 (2 * r (t.equivFin.symm j).1)
  exact Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith [hr0 (t.equivFin.symm j).1]))

/-! ### Coordinate identification for `local_continuity` -/

/-- Continuous linear equivalence `(t, ![s, r]) ↦ (s, t • e₀ + r • e₁)`. -/
def paramCoordEquiv : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × PlaneCoord) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.2 0, p.1 • planeDir 0 + (p.2 1) • planeDir 1)
      invFun := fun q => (q.2 0, ![q.1, q.2 1])
      map_add' := fun p₁ p₂ => by
        ext
        · simp
        · simp [add_smul]; abel
      map_smul' := fun c p => by
        ext
        · simp
        · simp [smul_add, mul_smul]
      left_inv := fun p => by
        ext i
        · simp [planeDir, EuclideanSpace.single_apply]
        · fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
      right_inv := fun q => by
        ext i
        · simp
        · fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply] }

theorem paramCoordEquiv_apply_f (s : ℝ) (y : PlaneCoord) :
    paramCoordEquiv (y 0, ![s, y 1]) = (s, y) := by
  ext i
  · simp [paramCoordEquiv]
  · fin_cases i <;> simp [paramCoordEquiv, planeDir, EuclideanSpace.single_apply]

/-! ### Main multiplier norm continuity theorem -/

/-- Patch-level continuity of `(M s - id)` on a single nested patch `(P, P')`. -/
theorem patch_multiplier_small {X : FloerCylinderInput} {ord : ℕ} (h4 : 4 ≤ ord)
    (P P' : FloerPatch X) (hbase : P'.base = P.base) (hdim : P'.dim = P.dim)
    (hfr : HEq P'.frame P.frame) (hrel : IsChartRelCompact P.region P'.region)
    {s₀ : unitInterval} (M : ℝ → PlaneCoord → (X.target.E →L[ℝ] X.target.E))
    (hM_id : ∀ y, M s₀.1 y = ContinuousLinearMap.id ℝ X.target.E)
    (hM_smooth : ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure P'.region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
          ((X.target.toCoords P.base (X.liftMap p.2)).comp
            ((M p.1 p.2).comp
              ((X.target.fromCoords P.base (X.liftMap p.2)).comp
                (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E))))) O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s > 0, ∀ (s : unitInterval), |s.1 - s₀.1| < δ_s →
      ∀ (ξ : FloerAlong X), IsChartSobolevVec P'.region ord 2 (P'.expr ξ) →
        chartSobolevNormVec P.region ord 2 (P.expr (fun y => M s.1 y (ξ y) - ξ y)) ≤
          ε * chartSobolevNormVec P'.region ord 2 (P'.expr ξ) := by
  letI := X.target.σ.manifold
  haveI := X.target.σ.finite
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  obtain ⟨O, hOo, hOsub, hMsmooth⟩ := hM_smooth
  -- Tube lemma: find `δ_tube > 0` with `closedBall s₀.1 δ_tube ×ˢ closure P'.region ⊆ O`
  obtain ⟨U_s, V_y, hU_s, hV_y, hs₀U, hclV, hprodO⟩ :=
    generalized_tube_lemma isCompact_singleton P'.isCompact_closure hOo hOsub
  obtain ⟨δ_tube, hδ_tube_pos, hball_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU_s.mem_nhds (hs₀U rfl))
  let W : Set (ℝ × (Fin 2 → ℝ)) := paramCoordEquiv ⁻¹' O
  have hWo : IsOpen W := hOo.preimage paramCoordEquiv.continuous
  let K : Set (ℝ × (Fin 2 → ℝ)) :=
    paramCoordEquiv ⁻¹' (Metric.closedBall s₀.1 δ_tube ×ˢ closure P'.region)
  have hKc : IsCompact K :=
    paramCoordEquiv.toHomeomorph.isCompact_preimage.2
      ((isCompact_closedBall s₀.1 δ_tube).prod P'.isCompact_closure)
  have hKW : K ⊆ W := Set.preimage_mono fun p hp => hprodO ⟨hball_sub hp.1, hclV hp.2⟩
  let Φ : ℝ × (Fin 2 → ℝ) → (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) := fun z =>
    let p := paramCoordEquiv z
    (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
      ((X.target.toCoords P.base (X.liftMap p.2)).comp
        ((M p.1 p.2).comp
          ((X.target.fromCoords P.base (X.liftMap p.2)).comp
            (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E))))
  have hΦ : ContDiffOn ℝ ∞ Φ W := hMsmooth.comp paramCoordEquiv.contDiff.contDiffOn (fun _ hz => hz)
  let f₁ : PlaneCoord → Fin 2 → ℝ := fun y => ![s₀.1, y 1]
  have hf₁_cont : ContinuousOn f₁ P'.region := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact continuousOn_const
    · exact (continuous_apply 1).continuousOn
  have hf₁_fin : ∀ i : Fin 2, chartSobolevENorm P'.region ord 2 (fun y => f₁ y i) ≠ ⊤ := by
    intro i
    fin_cases i
    · exact chartSobolevENorm_of_contDiff_ne_top P'.isOpen_region P'.isCompact_closure
        contDiff_const ord
    · exact chartSobolevENorm_of_contDiff_ne_top P'.isOpen_region P'.isCompact_closure
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff ord
  let R : ℝ≥0∞ := ∑ i : Fin 2, chartSobolevENorm P'.region ord 2 (fun y => f₁ y i)
  have hR : R ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (hf₁_fin i).lt_top).ne
  obtain ⟨η, hη, hloc⟩ := Norms.Mult.local_continuity 2 P.dim P.dim ord h4
    P'.region P.region P'.isOpen_region P.isOpen_region hrel W K hWo hKc hKW Φ hΦ R hR ε hε
  have h1_fin : chartSobolevENorm P'.region ord 2 (fun _ : PlaneCoord => (1 : ℝ)) ≠ ⊤ :=
    chartSobolevENorm_of_contDiff_ne_top P'.isOpen_region P'.isCompact_closure contDiff_const ord
  set C1 : ℝ := (chartSobolevENorm P'.region ord 2 (fun _ : PlaneCoord => (1 : ℝ))).toReal
  have hC1_nonneg : 0 ≤ C1 := ENNReal.toReal_nonneg
  let δ_s : ℝ := min δ_tube (η / (C1 + 1))
  have hδ_s_pos : 0 < δ_s := lt_min hδ_tube_pos (div_pos hη (by linarith))
  refine ⟨δ_s, hδ_s_pos, fun s hs ξ hξ => ?_⟩
  let f_s : PlaneCoord → Fin 2 → ℝ := fun y => ![s.1, y 1]
  have hf_s_cont : ContinuousOn f_s P'.region := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact continuousOn_const
    · exact (continuous_apply 1).continuousOn
  have hf_s_K : ∀ y ∈ P'.region, (y 0, f_s y) ∈ K := fun y hy => by
    change paramCoordEquiv (y 0, ![s.1, y 1]) ∈ Metric.closedBall s₀.1 δ_tube ×ˢ closure P'.region
    rw [paramCoordEquiv_apply_f]
    refine ⟨?_, subset_closure hy⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (lt_of_lt_of_le hs (min_le_left _ _)).le
  have hf₁_K : ∀ y ∈ P'.region, (y 0, f₁ y) ∈ K := fun y hy => by
    change paramCoordEquiv (y 0, ![s₀.1, y 1]) ∈ Metric.closedBall s₀.1 δ_tube ×ˢ closure P'.region
    rw [paramCoordEquiv_apply_f]
    exact ⟨Metric.mem_closedBall_self hδ_tube_pos.le, subset_closure hy⟩
  have hdiff : (∑ i : Fin 2, chartSobolevENorm P'.region ord 2 (fun y => f_s y i - f₁ y i)) ≤
      ENNReal.ofReal η := by
    rw [Fin.sum_univ_two]
    have h1 : (fun y : PlaneCoord => f_s y 1 - f₁ y 1) = fun _ => (0 : ℝ) := by
      ext y; simp [f_s, f₁]
    have h0 : (fun y : PlaneCoord => f_s y 0 - f₁ y 0) = fun _ => (s.1 - s₀.1) * (1 : ℝ) := by
      ext y; simp [f_s, f₁]
    rw [h1, chartSobolevENorm_zero, add_zero, h0]
    refine (chartSobolevENorm_const_mul_le (s.1 - s₀.1) (fun _ => 1)).trans ?_
    rw [← ENNReal.ofReal_toReal h1_fin, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsη : |s.1 - s₀.1| ≤ η / (C1 + 1) := (lt_of_lt_of_le hs (min_le_right _ _)).le
    calc |s.1 - s₀.1| * C1 ≤ (η / (C1 + 1)) * C1 :=
          mul_le_mul_of_nonneg_right hsη hC1_nonneg
      _ ≤ (η / (C1 + 1)) * (C1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hη (by linarith)).le
      _ = η := by
          have : C1 + 1 ≠ 0 := by linarith
          field_simp
  -- Transport `P'.expr ξ` along `hdim : P'.dim = P.dim`
  let g : PlaneCoord → Fin P.dim → ℝ := fun y i => P'.expr ξ y (Fin.cast hdim.symm i)
  have hg : ∀ i : Fin P.dim, IsChartSobolev P'.region ord 2 (fun y => g y i) := fun i =>
    hξ (Fin.cast hdim.symm i)
  have hloc_res := (hloc f_s f₁ g hf_s_cont hf₁_cont hf_s_K hf₁_K le_rfl hdiff hg).2
  -- Identify `(Φ (y 0, f_s y) - Φ (y 0, f₁ y)) (g y)` with `P.expr (fun y => M s.1 y (ξ y) - ξ y) y`
  have hpoint : ∀ y ∈ P.region,
      P.expr (fun z => M s.1 z (ξ z) - ξ z) y = (Φ (y 0, f_s y) - Φ (y 0, f₁ y)) (g y) := by
    intro y hy
    have hy' : y ∈ P'.region := hrel.2 (subset_closure hy)
    have hin : X.liftMap y ∈ (extChartAt X.target.I P.base).source :=
      P.inPatch (subset_closure hy)
    have hge : g y = P.expr ξ y := by
      funext i
      dsimp only [g]
      have hcast : ∀ (Q Q' : FloerPatch X) (hb : Q'.base = Q.base) (hd : Q'.dim = Q.dim)
          (hf : HEq Q'.frame Q.frame) (k : Fin Q.dim),
          Q'.expr ξ y (Fin.cast hd.symm k) = Q.expr ξ y k := by
        rintro ⟨b1, d1, f1, r1, o1, c1, i1⟩ ⟨b2, d2, f2, r2, o2, c2, i2⟩ hb hd hf k
        dsimp only at hb hd hf
        subst hb; subst hd; cases hf
        rfl
      exact hcast P P' hbase hdim hfr i
    rw [hge]
    have hfrom : X.target.fromCoords P.base (X.liftMap y) (P.frame.symm (P.expr ξ y)) = ξ y := by
      unfold FloerPatch.expr
      rw [P.frame.symm_apply_apply]
      exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.from_to
        P.base (X.liftMap y) hin (ξ y)
    have hΦ1 : Φ (y 0, f₁ y) (P.expr ξ y) = P.expr ξ y := by
      dsimp only [Φ]
      rw [paramCoordEquiv_apply_f]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        hM_id y, ContinuousLinearMap.id_apply, hfrom]
      rfl
    have hΦs : Φ (y 0, f_s y) (P.expr ξ y) = P.expr (fun z => M s.1 z (ξ z)) y := by
      dsimp only [Φ]
      rw [paramCoordEquiv_apply_f]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hfrom]
      rfl
    rw [ContinuousLinearMap.sub_apply, hΦs, hΦ1]
    unfold FloerPatch.expr
    simp only [map_sub]
  have hsum_eq : (∑ i : Fin P.dim, chartSobolevENorm P.region ord 2
        (fun y => P.expr (fun z => M s.1 z (ξ z) - ξ z) y i)) =
      ∑ i : Fin P.dim, chartSobolevENorm P.region ord 2
        (fun y => (Φ (y 0, f_s y) - Φ (y 0, f₁ y)) (g y) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hae : (fun y => P.expr (fun z => M s.1 z (ξ z) - ξ z) y i) =ᵐ[volume.restrict P.region]
        (fun y => (Φ (y 0, f_s y) - Φ (y 0, f₁ y)) (g y) i) := by
      refine ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => ?_
      exact congrFun (hpoint y hy) i
    simp only [chartSobolevENorm, chartSobolevNormPow]
    congr 1
    refine iInf_congr fun G => iInf_congr_Prop ?_ fun _ => rfl
    exact hasChartWeakJet_congr hae G
  have hsum_g : (∑ i : Fin P.dim, chartSobolevENorm P'.region ord 2 (fun y => g y i)) =
      ENNReal.ofReal (chartSobolevNormVec P'.region ord 2 (P'.expr ξ)) := by
    have h1 : (∑ i : Fin P.dim, chartSobolevENorm P'.region ord 2 (fun y => g y i)) =
        ∑ i : Fin P'.dim, chartSobolevENorm P'.region ord 2 (fun y => P'.expr ξ y i) :=
      Fintype.sum_equiv (finCongr hdim.symm) _ _ fun _ => rfl
    rw [h1, sum_enorm_eq_ofReal_normVec hξ]
  have hnv_nonneg : 0 ≤ chartSobolevNormVec P'.region ord 2 (P'.expr ξ) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine chartSobolevNormVec_le_of_enorm_sum (mul_nonneg hε.le hnv_nonneg) ?_
  rw [hsum_eq, ENNReal.ofReal_mul hε.le, ← hsum_g]
  exact hloc_res

/-- Global `alongNorm` continuity for a family `M` that is the identity at `s₀` and on
`|y 1| ≥ endCut`, and smooth in charts on an open neighborhood of `{s₀} × closure (c'.patch j)`. -/
theorem alongNorm_multiplier_small {X : FloerCylinderInput} {endCut : ℝ}
    (N : NestedNormChoice X endCut) {ord : ℕ} (h4 : 4 ≤ ord) {s₀ : unitInterval}
    (M : ℝ → PlaneCoord → (X.target.E →L[ℝ] X.target.E))
    (hM_id : ∀ y, M s₀.1 y = ContinuousLinearMap.id ℝ X.target.E)
    (hM_end : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
      M s.1 y = ContinuousLinearMap.id ℝ X.target.E)
    (hM_smooth : ∀ j : Fin N.c.m, ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        ((N.c.patch j).frame : X.target.E →L[ℝ] (Fin (N.c.patch j).dim → ℝ)).comp
          ((X.target.toCoords (N.c.patch j).base (X.liftMap p.2)).comp
            ((M p.1 p.2).comp
              ((X.target.fromCoords (N.c.patch j).base (X.liftMap p.2)).comp
                ((N.c.patch j).frame.symm : (Fin (N.c.patch j).dim → ℝ) →L[ℝ] X.target.E))))) O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s > 0, ∀ (s : unitInterval), |s.1 - s₀.1| < δ_s →
      ∀ (ξ : FloerAlong X), (∀ j : Fin N.c'.m, IsChartSobolevVec (N.c'.patch j).region ord 2
          ((N.c'.patch j).expr ξ)) →
        N.c.alongNorm ord X.δ (fun y => M s.1 y (ξ y) - ξ y) ≤
          ε * N.c'.alongNorm ord X.δ ξ := by
  have hpatch : ∀ j : Fin N.c.m, ∃ δ_j > 0, ∀ (s : unitInterval), |s.1 - s₀.1| < δ_j →
      ∀ (ξ : FloerAlong X),
        IsChartSobolevVec (N.c'.patch (Fin.cast N.m_eq.symm j)).region ord 2
          ((N.c'.patch (Fin.cast N.m_eq.symm j)).expr ξ) →
        chartSobolevNormVec (N.c.patch j).region ord 2
          ((N.c.patch j).expr (fun y => M s.1 y (ξ y) - ξ y)) ≤
          ε * chartSobolevNormVec (N.c'.patch (Fin.cast N.m_eq.symm j)).region ord 2
            ((N.c'.patch (Fin.cast N.m_eq.symm j)).expr ξ) := fun j =>
    patch_multiplier_small h4 (N.c.patch j) (N.c'.patch (Fin.cast N.m_eq.symm j))
      (N.base_eq j) (N.dim_eq j) (N.frame_heq j) (N.relCompact j) M hM_id (hM_smooth j) hε
  choose δ_j hδ_j_pos hδ_j_bound using hpatch
  let S : Finset ℝ := insert 1 (Finset.univ.image δ_j)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ_s : ℝ := S.min' hS_ne
  have hδ_s_pos : 0 < δ_s := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hr'
      exact hδ_j_pos j
  refine ⟨δ_s, hδ_s_pos, fun s hs ξ hξ => ?_⟩
  unfold FloerNormChoice.alongNorm
  have htail_zero : ∀ b : Bool,
      floerTailNorm ord X.δ N.c.cut (X.tubeExpr b (N.c.tube b) (fun y => M s.1 y (ξ y) - ξ y)) = 0 := by
    intro b
    refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
    have hy1 : endCut ≤ |reflectAt b y 1| := by
      have hgt : N.c.cut < y 1 := hy
      have hpos : 0 ≤ y 1 := le_trans N.c.zero_le_cut hgt.le
      have habs : |reflectAt b y 1| = y 1 := by
        cases b
        · simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, planeDir,
            EuclideanSpace.single_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.isValue, mul_one]
          rw [show y 1 - 2 * y 1 = -(y 1) by ring, abs_neg, abs_of_nonneg hpos]
        · simp [reflectAt, abs_of_nonneg hpos]
      rw [habs]
      exact le_trans N.endCut_le hgt.le
    unfold FloerCylinderInput.tubeExpr
    dsimp only
    rw [hM_end s (reflectAt b y) hy1, ContinuousLinearMap.id_apply, sub_self, map_zero]
  simp only [htail_zero, Finset.sum_const_zero, add_zero]
  have hpatch_sum :
      (∑ j : Fin N.c.m, chartSobolevNormVec (N.c.patch j).region ord 2
        ((N.c.patch j).expr (fun y => M s.1 y (ξ y) - ξ y))) ≤
      ε * ∑ j : Fin N.c'.m, chartSobolevNormVec (N.c'.patch j).region ord 2
        ((N.c'.patch j).expr ξ) := by
    rw [Finset.mul_sum]
    have hreindex : (∑ j : Fin N.c'.m, ε * chartSobolevNormVec (N.c'.patch j).region ord 2
        ((N.c'.patch j).expr ξ)) =
        ∑ j : Fin N.c.m, ε * chartSobolevNormVec (N.c'.patch (Fin.cast N.m_eq.symm j)).region ord 2
          ((N.c'.patch (Fin.cast N.m_eq.symm j)).expr ξ) := by
      refine Fintype.sum_equiv (finCongr N.m_eq) _ _ fun j => ?_
      simp
    rw [hreindex]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsj : |s.1 - s₀.1| < δ_j j :=
      lt_of_lt_of_le hs (Finset.min'_le S (δ_j j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ_j (Finset.mem_univ j))))
    exact hδ_j_bound j s hsj ξ (hξ (Fin.cast N.m_eq.symm j))
  have htail_nonneg : 0 ≤ ∑ b : Bool,
      floerTailNorm ord X.δ N.c'.cut (X.tubeExpr b (N.c'.tube b) ξ) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc (∑ j : Fin N.c.m, chartSobolevNormVec (N.c.patch j).region ord 2
        ((N.c.patch j).expr (fun y => M s.1 y (ξ y) - ξ y)))
      ≤ ε * ∑ j : Fin N.c'.m, chartSobolevNormVec (N.c'.patch j).region ord 2
        ((N.c'.patch j).expr ξ) := hpatch_sum
    _ ≤ ε * ((∑ j : Fin N.c'.m, chartSobolevNormVec (N.c'.patch j).region ord 2
        ((N.c'.patch j).expr ξ)) +
        ∑ b : Bool, floerTailNorm ord X.δ N.c'.cut (X.tubeExpr b (N.c'.tube b) ξ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nonneg) hε.le

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

end
