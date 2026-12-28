import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.Models
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.MultiplierCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic

/-!
# Assembling a `FloerUnitaryLoop` from a `FloerPiecewiseUnitaryTransport`

Completes `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_FAMILY` by proving operator-norm continuity of
the unitary-transported family of linearized Fredholm operators
`s ↦ conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm` on each subinterval
`[F.pts i.castSucc, F.pts i.succ]`, gluing over the finite closed cover `Fin F.N`, and assembling
the resulting `FloerDataFamily` and `FloerUnitaryLoop m`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

open Filter Topology MeasureTheory Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff ENNReal BigOperators

private theorem t2Space_of_metric {α : Type*} [MetricSpace α] : T2Space α := inferInstance

private theorem locallyCompactSpace_real : LocallyCompactSpace ℝ :=
  LocallyCompactSpace.of_hasBasis (fun x => nhds_basis_Icc_pos x) (fun _ _ _ => isCompact_Icc)

private theorem locallyCompactSpace_planeCoord : LocallyCompactSpace PlaneCoord := by
  haveI : LocallyCompactSpace ℝ := locallyCompactSpace_real
  haveI : ProperSpace PlaneCoord := FiniteDimensional.proper ℝ PlaneCoord
  exact LocallyCompactSpace.of_hasBasis (fun x => Metric.nhds_basis_closedBall)
    (fun x r _ => isCompact_closedBall x r)

/-! ### 1. A.e. invariance of `alongNorm` for end-vanishing differences -/

private theorem floerTailNorm_zero_of_ae_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hzero : f =ᵐ[volume.restrict (endStrip N)] 0) :
    floerTailNorm k δ N f = 0 := by
  haveI : LocallyCompactSpace PlaneCoord := locallyCompactSpace_planeCoord
  have hG : FloerTailJet k N f (fun _ _ _ => 0) := by
    intro i ab _
    refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] (0 : PlaneCoord → ℝ) := by
      filter_upwards [hzero] with y hy
      simp [hy]
    exact chartWeakDerivWord_zero (endStrip N) (chartDirectionWord ab) hae
  have hpow : floerTailJetPow (n := n) k δ N (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [floerTailJetPow]
  have hsq : floerTailNorm k δ N f ^ 2 ≤ 0 :=
    floerTailNorm_le_jet hG le_rfl (by rw [hpow]; simp)
  exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))

private def reflectPlaneLIE : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  { toLinearEquiv :=
      { toFun := fun y => y - (2 * y 1) • planeDir 1
        invFun := fun y => y - (2 * y 1) • planeDir 1
        map_add' := fun x y => by
          ext i; fin_cases i <;>
            simp [planeDir, EuclideanSpace.single_apply] <;> ring
        map_smul' := fun c y => by
          ext i; fin_cases i <;>
            simp [planeDir, EuclideanSpace.single_apply] <;> ring
        left_inv := fun y => by
          ext i; fin_cases i <;>
            simp [planeDir, EuclideanSpace.single_apply] <;> ring
        right_inv := fun y => by
          ext i; fin_cases i <;>
            simp [planeDir, EuclideanSpace.single_apply] <;> ring }
    norm_map' := fun y => by
      change ‖y - (2 * y 1) • planeDir 1‖ = ‖y‖
      have h0 : (y - (2 * y 1) • planeDir 1) 0 = y 0 := by
        simp [planeDir, EuclideanSpace.single_apply]
      have h1 : (y - (2 * y 1) • planeDir 1) 1 = -(y 1) := by
        simp [planeDir, EuclideanSpace.single_apply]; ring
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        h0, h1, norm_neg] }

private theorem reflectAt_measurePreserving (b : Bool) :
    MeasurePreserving (reflectAt b) volume volume := by
  cases b
  · have heq : reflectAt false = reflectPlaneLIE := funext fun _ => rfl
    rw [heq]
    exact reflectPlaneLIE.measurePreserving
  · exact MeasurePreserving.id volume

private theorem alongNorm_eq_of_ae_end_zero {X : FloerCylinderInput} {endCut : ℝ}
    (N : NestedNormChoice X endCut) {ord : ℕ} {f g : FloerAlong X}
    (hae : AEEqOnPlane f g) (hgend : ∀ y : PlaneCoord, endCut ≤ |y 1| → g y = 0) :
    N.c.alongNorm ord X.δ f = N.c.alongNorm ord X.δ g := by
  unfold FloerNormChoice.alongNorm
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold chartSobolevNormVec
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold chartSobolevNorm
    congr 1
    unfold chartSobolevENorm chartSobolevNormPow
    congr 1
    refine iInf_congr fun G => iInf_congr_Prop ?_ fun _ => rfl
    have haer : (fun y => (N.c.patch j).expr f y i) =ᵐ[volume.restrict (N.c.patch j).region]
        (fun y => (N.c.patch j).expr g y i) := by
      filter_upwards [ae_restrict_of_ae hae] with y hy
      simp only [FloerPatch.expr, hy]
    exact hasChartWeakJet_congr haer G
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hgb : ∀ y ∈ endStrip N.c.cut, X.tubeExpr b (N.c.tube b) g y = 0 := by
      intro y hy
      have hgt : N.c.cut < y 1 := hy
      have hpos : 0 ≤ y 1 := le_trans N.c.zero_le_cut hgt.le
      have habs : |reflectAt b y 1| = y 1 := by
        cases b
        · simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, planeDir,
            EuclideanSpace.single_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.isValue, mul_one]
          rw [show y 1 - 2 * y 1 = -(y 1) by ring, abs_neg, abs_of_nonneg hpos]
        · simp [reflectAt, abs_of_nonneg hpos]
      unfold FloerCylinderInput.tubeExpr
      dsimp only
      rw [hgend (reflectAt b y) (by rw [habs]; exact le_trans N.endCut_le hgt.le), map_zero]
    have hfb_ae : X.tubeExpr b (N.c.tube b) f =ᵐ[volume.restrict (endStrip N.c.cut)] 0 := by
      have hcomp : (fun y => f (reflectAt b y)) =ᵐ[volume] (fun y => g (reflectAt b y)) :=
        (reflectAt_measurePreserving b).quasiMeasurePreserving.ae_eq_comp hae
      have hmeas : MeasurableSet (endStrip N.c.cut) :=
        (isOpen_lt continuous_const (continuous_apply 1)).measurableSet
      filter_upwards [ae_restrict_of_ae hcomp, ae_restrict_mem hmeas] with y hy hyend
      have h1 : X.tubeExpr b (N.c.tube b) f y = X.tubeExpr b (N.c.tube b) g y := by
        unfold FloerCylinderInput.tubeExpr
        dsimp only
        rw [hy]
      rw [h1, hgb y hyend]
      rfl
    rw [floerTailNorm_zero_of_ae_zero hfb_ae, floerTailNorm_zero_of_eq_zero hgb]

/-! ### 2. Representative uniqueness a.e. and operator-norm continuity from `alongNorm_multiplier_small` -/

private theorem sourceModel_rel_ae_eq {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ms : FloerSourceModel x W)
    {w : W} {ξ₁ ξ₂ : FloerAlong x.raw} (h₁ : ms.rel w ξ₁) (h₂ : ms.rel w ξ₂) :
    AEEqOnPlane ξ₁ ξ₂ := by
  have hneg : ms.rel ((-1 : ℝ) • w) ((-1 : ℝ) • ξ₂) := ms.isRealization.rel_smul (-1) w ξ₂ h₂
  have hsub : ms.rel (w + (-1 : ℝ) • w) (ξ₁ + (-1 : ℝ) • ξ₂) :=
    ms.isRealization.rel_add w ((-1 : ℝ) • w) ξ₁ ((-1 : ℝ) • ξ₂) h₁ hneg
  have hw0 : w + (-1 : ℝ) • w = 0 := by simp
  have hξsub : ξ₁ + (-1 : ℝ) • ξ₂ = ξ₁ - ξ₂ := by ext y; simp [sub_eq_add_neg]
  rw [hw0, hξsub] at hsub
  have hmem : ξ₁ - ξ₂ ∈ (sourceSpace ms.choice).sub := ms.isRealization.rep_mem 0 (ξ₁ - ξ₂) hsub
  have hnrm : (sourceSpace ms.choice).nrm (ξ₁ - ξ₂) = 0 := by
    have h := ms.isRealization.norm_rep 0 (ξ₁ - ξ₂) hsub
    simpa using h.symm
  have hlim := (source_controlled ms.choice).limit (fun _ => ξ₁ - ξ₂) (fun _ => hmem)
    (fun n => by rw [hnrm]; positivity)
  haveI : T2Space x.raw.target.E := t2Space_of_metric
  filter_upwards [hlim] with y hy
  have h0 : (ξ₁ - ξ₂) y = 0 := tendsto_nhds_unique tendsto_const_nhds hy
  exact sub_eq_zero.1 h0

private theorem targetModel_rel_ae_eq {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (mt : FloerTargetModel x Y)
    {w : Y} {η₁ η₂ : FloerForms x.raw} (h₁ : mt.rel w η₁) (h₂ : mt.rel w η₂) :
    AEEqOnPlane η₁ η₂ := by
  have hneg : mt.rel ((-1 : ℝ) • w) ((-1 : ℝ) • η₂) := mt.isRealization.rel_smul (-1) w η₂ h₂
  have hsub : mt.rel (w + (-1 : ℝ) • w) (η₁ + (-1 : ℝ) • η₂) :=
    mt.isRealization.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂) h₁ hneg
  have hw0 : w + (-1 : ℝ) • w = 0 := by simp
  have hηsub : η₁ + (-1 : ℝ) • η₂ = η₁ - η₂ := by ext y v; simp [sub_eq_add_neg]
  rw [hw0, hηsub] at hsub
  have hmem : η₁ - η₂ ∈ (targetSpace mt.choice).sub := mt.isRealization.rep_mem 0 (η₁ - η₂) hsub
  have hnrm : (targetSpace mt.choice).nrm (η₁ - η₂) = 0 := by
    have h := mt.isRealization.norm_rep 0 (η₁ - η₂) hsub
    simpa using h.symm
  have hlim := (target_controlled mt.choice).limit (fun _ => η₁ - η₂) (fun _ => hmem)
    (fun n => by rw [hnrm]; positivity)
  haveI : T2Space (PlaneCoord →L[ℝ] x.raw.target.E) := t2Space_of_metric
  filter_upwards [hlim] with y hy
  have h0 : (η₁ - η₂) y = 0 := tendsto_nhds_unique tendsto_const_nhds hy
  exact sub_eq_zero.1 h0

/-- Operator-norm smallness on any `FloerSourceModel` induced by a smooth end-identity fibrewise
multiplier family. -/
private theorem source_multiplier_opNorm_small {x : FloerOperatorDatum} {endCut : ℝ}
    (N : NestedNormChoice x.raw endCut) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W) (h4 : 4 ≤ x.raw.k) {s₀ : unitInterval}
    (M : ℝ → PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E))
    (hM_id : ∀ y, M s₀.1 y = ContinuousLinearMap.id ℝ x.raw.target.E)
    (hM_end : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
      M s.1 y = ContinuousLinearMap.id ℝ x.raw.target.E)
    (hM_smooth : ∀ j : Fin N.c.m, ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        ((N.c.patch j).frame : x.raw.target.E →L[ℝ] (Fin (N.c.patch j).dim → ℝ)).comp
          ((x.raw.target.toCoords (N.c.patch j).base (x.raw.liftMap p.2)).comp
            ((M p.1 p.2).comp
              ((x.raw.target.fromCoords (N.c.patch j).base (x.raw.liftMap p.2)).comp
                ((N.c.patch j).frame.symm : (Fin (N.c.patch j).dim → ℝ) →L[ℝ] x.raw.target.E))))) O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s > 0, ∀ (s : unitInterval), |s.1 - s₀.1| < δ_s →
      ∀ (L : W →L[ℝ] W),
        (∀ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ →
          ∃ ξ' : FloerAlong x.raw, ms.rel (L w) ξ' ∧ AEEqOnPlane ξ' (fun y => M s.1 y (ξ y))) →
        ‖L - ContinuousLinearMap.id ℝ W‖ ≤ ε := by
  obtain ⟨Wc, _, _, _, mc, hmc⟩ := FloerModels.proved.1 x N.c
  obtain ⟨Wc', _, _, _, mc', hmc'⟩ := FloerModels.proved.1 x N.c'
  obtain ⟨e₁, he₁, _⟩ := FloerModels.proved.2.2.1 x W Wc ms mc
  obtain ⟨e₂, he₂, _⟩ := FloerModels.proved.2.2.1 x W Wc' ms mc'
  let C₁ : ℝ := ‖(e₁.symm : Wc →L[ℝ] W)‖ + 1
  let C₂ : ℝ := ‖(e₂ : W →L[ℝ] Wc')‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let ε' : ℝ := ε / (C₁ * C₂)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ_s, hδ_s, hbound⟩ := alongNorm_multiplier_small N h4 M hM_id hM_end hM_smooth hε'
  refine ⟨δ_s, hδ_s, fun s hs L hL => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
  obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
  obtain ⟨ξ', hξ', hae⟩ := hL w ξ hξ
  have hsub_rel : ms.rel (L w - w) (ξ' - ξ) := by
    have hneg : ms.rel ((-1 : ℝ) • w) ((-1 : ℝ) • ξ) := ms.isRealization.rel_smul (-1) w ξ hξ
    have hadd := ms.isRealization.rel_add (L w) ((-1 : ℝ) • w) ξ' ((-1 : ℝ) • ξ) hξ' hneg
    have h1 : L w + (-1 : ℝ) • w = L w - w := by simp [sub_eq_add_neg]
    have h2 : ξ' + (-1 : ℝ) • ξ = ξ' - ξ := by ext y; simp [sub_eq_add_neg]
    rwa [h1, h2] at hadd
  have he₁_sub : mc.rel (e₁ (L w - w)) (ξ' - ξ) := he₁ (L w - w) (ξ' - ξ) hsub_rel
  have he₂_w : mc'.rel (e₂ w) ξ := he₂ w ξ hξ
  have hξ_mem : ξ ∈ N.c'.sourceCarrier := by
    have h := mc'.isRealization.rep_mem (e₂ w) ξ he₂_w
    rwa [hmc'] at h
  have hξ_sob : ∀ j : Fin N.c'.m, IsChartSobolevVec (N.c'.patch j).region x.raw.k 2
      ((N.c'.patch j).expr ξ) := fun j => hξ_mem.2.1 (N.c'.patch j)
  have hnorm_sub : ‖L w - w‖ ≤ C₁ * N.c.alongNorm x.raw.k x.raw.δ (ξ' - ξ) := by
    have h1 : ‖L w - w‖ = ‖e₁.symm (e₁ (L w - w))‖ := by rw [e₁.symm_apply_apply]
    have h2 : ‖e₁.symm (e₁ (L w - w))‖ ≤ ‖(e₁.symm : Wc →L[ℝ] W)‖ * ‖e₁ (L w - w)‖ :=
      (e₁.symm : Wc →L[ℝ] W).le_opNorm _
    have h3 : ‖e₁ (L w - w)‖ = N.c.alongNorm x.raw.k x.raw.δ (ξ' - ξ) := by
      have h := mc.isRealization.norm_rep (e₁ (L w - w)) (ξ' - ξ) he₁_sub
      simpa [hmc, FloerNormChoice.sourceNorm] using h
    rw [h1, ← h3]
    exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (norm_nonneg _))
  have hnorm_w : N.c'.alongNorm x.raw.k x.raw.δ ξ ≤ C₂ * ‖w‖ := by
    have h3 : N.c'.alongNorm x.raw.k x.raw.δ ξ = ‖e₂ w‖ := by
      have h := mc'.isRealization.norm_rep (e₂ w) ξ he₂_w
      simpa [hmc', FloerNormChoice.sourceNorm] using h.symm
    have h2 : ‖e₂ w‖ ≤ ‖(e₂ : W →L[ℝ] Wc')‖ * ‖w‖ := (e₂ : W →L[ℝ] Wc').le_opNorm w
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith) (norm_nonneg w))
  have hae_sub : AEEqOnPlane (ξ' - ξ) (fun y => M s.1 y (ξ y) - ξ y) := by
    filter_upwards [hae] with y hy
    change ξ' y - ξ y = M s.1 y (ξ y) - ξ y
    rw [hy]
  have heq_norm : N.c.alongNorm x.raw.k x.raw.δ (ξ' - ξ) =
      N.c.alongNorm x.raw.k x.raw.δ (fun y => M s.1 y (ξ y) - ξ y) :=
    alongNorm_eq_of_ae_end_zero N hae_sub fun y hy => by
      rw [hM_end s y hy, ContinuousLinearMap.id_apply, sub_self]
  have hmult := hbound s hs ξ hξ_sob
  calc ‖(L - ContinuousLinearMap.id ℝ W) w‖
      = ‖L w - w‖ := rfl
    _ ≤ C₁ * N.c.alongNorm x.raw.k x.raw.δ (ξ' - ξ) := hnorm_sub
    _ = C₁ * N.c.alongNorm x.raw.k x.raw.δ (fun y => M s.1 y (ξ y) - ξ y) := by rw [heq_norm]
    _ ≤ C₁ * (ε' * N.c'.alongNorm x.raw.k x.raw.δ ξ) :=
        mul_le_mul_of_nonneg_left hmult hC₁.le
    _ ≤ C₁ * (ε' * (C₂ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_w hε'.le) hC₁.le
    _ = ε * ‖w‖ := by
        dsimp only [ε']
        have hne : C₁ * C₂ ≠ 0 := (mul_pos hC₁ hC₂).ne'
        field_simp
        ring

/-- Operator-norm smallness on any `FloerTargetModel` induced by a smooth end-identity fibrewise
multiplier family. -/
private theorem target_multiplier_opNorm_small {x : FloerOperatorDatum} {endCut : ℝ}
    (N : NestedNormChoice x.raw endCut) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y) (h4 : 4 ≤ x.raw.k - 1) {s₀ : unitInterval}
    (M : ℝ → PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E))
    (hM_id : ∀ y, M s₀.1 y = ContinuousLinearMap.id ℝ x.raw.target.E)
    (hM_end : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
      M s.1 y = ContinuousLinearMap.id ℝ x.raw.target.E)
    (hM_smooth : ∀ j : Fin N.c.m, ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        ((N.c.patch j).frame : x.raw.target.E →L[ℝ] (Fin (N.c.patch j).dim → ℝ)).comp
          ((x.raw.target.toCoords (N.c.patch j).base (x.raw.liftMap p.2)).comp
            ((M p.1 p.2).comp
              ((x.raw.target.fromCoords (N.c.patch j).base (x.raw.liftMap p.2)).comp
                ((N.c.patch j).frame.symm : (Fin (N.c.patch j).dim → ℝ) →L[ℝ] x.raw.target.E))))) O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s > 0, ∀ (s : unitInterval), |s.1 - s₀.1| < δ_s →
      ∀ (L : Y →L[ℝ] Y),
        (∀ (w : Y) (η : FloerForms x.raw), mt.rel w η →
          ∃ η' : FloerForms x.raw, mt.rel (L w) η' ∧
            AEEqOnPlane η' (fun y => (M s.1 y).comp (η y))) →
        ‖L - ContinuousLinearMap.id ℝ Y‖ ≤ ε := by
  obtain ⟨Yc, _, _, _, mc, hmc⟩ := FloerModels.proved.2.1 x N.c
  obtain ⟨Yc', _, _, _, mc', hmc'⟩ := FloerModels.proved.2.1 x N.c'
  obtain ⟨e₁, he₁, _⟩ := FloerModels.proved.2.2.2 x Y Yc mt mc
  obtain ⟨e₂, he₂, _⟩ := FloerModels.proved.2.2.2 x Y Yc' mt mc'
  let C₁ : ℝ := ‖(e₁.symm : Yc →L[ℝ] Y)‖ + 1
  let C₂ : ℝ := ‖(e₂ : Y →L[ℝ] Yc')‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let ε' : ℝ := ε / (C₁ * C₂)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ_s, hδ_s, hbound⟩ := alongNorm_multiplier_small N h4 M hM_id hM_end hM_smooth hε'
  refine ⟨δ_s, hδ_s, fun s hs L hL => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
  obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
  obtain ⟨η', hη', hae⟩ := hL w η hη
  have hsub_rel : mt.rel (L w - w) (η' - η) := by
    have hneg : mt.rel ((-1 : ℝ) • w) ((-1 : ℝ) • η) := mt.isRealization.rel_smul (-1) w η hη
    have hadd := mt.isRealization.rel_add (L w) ((-1 : ℝ) • w) η' ((-1 : ℝ) • η) hη' hneg
    have h1 : L w + (-1 : ℝ) • w = L w - w := by simp [sub_eq_add_neg]
    have h2 : η' + (-1 : ℝ) • η = η' - η := by ext y v; simp [sub_eq_add_neg]
    rwa [h1, h2] at hadd
  have he₁_sub : mc.rel (e₁ (L w - w)) (η' - η) := he₁ (L w - w) (η' - η) hsub_rel
  have he₂_w : mc'.rel (e₂ w) η := he₂ w η hη
  have hη_mem : η ∈ N.c'.targetCarrier := by
    have h := mc'.isRealization.rep_mem (e₂ w) η he₂_w
    rwa [hmc'] at h
  have hnorm_sub : ‖L w - w‖ ≤ C₁ * N.c.targetNorm (η' - η) := by
    have h1 : ‖L w - w‖ = ‖e₁.symm (e₁ (L w - w))‖ := by rw [e₁.symm_apply_apply]
    have h2 : ‖e₁.symm (e₁ (L w - w))‖ ≤ ‖(e₁.symm : Yc →L[ℝ] Y)‖ * ‖e₁ (L w - w)‖ :=
      (e₁.symm : Yc →L[ℝ] Y).le_opNorm _
    have h3 : ‖e₁ (L w - w)‖ = N.c.targetNorm (η' - η) := by
      have h := mc.isRealization.norm_rep (e₁ (L w - w)) (η' - η) he₁_sub
      simpa [hmc] using h
    rw [h1, ← h3]
    exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (norm_nonneg _))
  have hnorm_w : N.c'.targetNorm η ≤ C₂ * ‖w‖ := by
    have h3 : N.c'.targetNorm η = ‖e₂ w‖ := by
      have h := mc'.isRealization.norm_rep (e₂ w) η he₂_w
      simpa [hmc'] using h.symm
    have h2 : ‖e₂ w‖ ≤ ‖(e₂ : Y →L[ℝ] Yc')‖ * ‖w‖ := (e₂ : Y →L[ℝ] Yc').le_opNorm w
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith) (norm_nonneg w))
  have htgt_bound : N.c.targetNorm (η' - η) ≤ ε' * N.c'.targetNorm η := by
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have hae_d : AEEqOnPlane (fun y => (η' - η) y (planeDir d))
        (fun y => M s.1 y (η y (planeDir d)) - η y (planeDir d)) := by
      filter_upwards [hae] with y hy
      change η' y (planeDir d) - η y (planeDir d) = M s.1 y (η y (planeDir d)) - η y (planeDir d)
      rw [hy]
      rfl
    have heq_d : N.c.alongNorm (x.raw.k - 1) x.raw.δ (fun y => (η' - η) y (planeDir d)) =
        N.c.alongNorm (x.raw.k - 1) x.raw.δ
          (fun y => M s.1 y (η y (planeDir d)) - η y (planeDir d)) :=
      alongNorm_eq_of_ae_end_zero N hae_d fun y hy => by
        rw [hM_end s y hy, ContinuousLinearMap.id_apply, sub_self]
    rw [heq_d]
    exact hbound s hs (fun y => η y (planeDir d)) (fun j => (hη_mem.2.2 d).1 (N.c'.patch j))
  calc ‖(L - ContinuousLinearMap.id ℝ Y) w‖
      = ‖L w - w‖ := rfl
    _ ≤ C₁ * N.c.targetNorm (η' - η) := hnorm_sub
    _ ≤ C₁ * (ε' * N.c'.targetNorm η) := mul_le_mul_of_nonneg_left htgt_bound hC₁.le
    _ ≤ C₁ * (ε' * (C₂ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_w hε'.le) hC₁.le
    _ = ε * ‖w‖ := by
        dsimp only [ε']
        have hne : C₁ * C₂ ≠ 0 := (mul_pos hC₁ hC₂).ne'
        field_simp
        ring

/-! ### 3. Elementary operator-norm continuity helpers -/

private theorem tendsto_clm_comp {α : Type*} {l : Filter α}
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → (F →L[ℝ] G)} {g : α → (E →L[ℝ] F)} {f₀ : F →L[ℝ] G} {g₀ : E →L[ℝ] F}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun x => (f x).comp (g x)) l (𝓝 (f₀.comp g₀)) := by
  have hbil : Continuous (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℝ E F G).continuous₂
  exact (hbil.tendsto (f₀, g₀)).comp (hf.prod_mk_nhds hg)

private theorem tendsto_clm_ring_inverse {α : Type*} {l : Filter α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → (E →L[ℝ] E)} (hf : Tendsto f l (𝓝 (ContinuousLinearMap.id ℝ E))) :
    Tendsto (fun x => Ring.inverse (f x)) l (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  have hcd : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (ContinuousLinearMap.id ℝ E) := by
    have h1 : ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := rfl
    rw [← h1]
    exact contDiffAt_ring_inverse ℝ (1 : (E →L[ℝ] E)ˣ)
  have hinv1 : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
    change Ring.inverse (1 : E →L[ℝ] E) = 1
    exact @Ring.inverse_one (E →L[ℝ] E) _
  rw [← hinv1]
  exact hcd.continuousAt.tendsto.comp hf

private theorem ring_inverse_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) :
    Ring.inverse (e : E →L[ℝ] E) = (e.symm : E →L[ℝ] E) := by
  let u : (E →L[ℝ] E)ˣ :=
    { val := (e : E →L[ℝ] E)
      inv := (e.symm : E →L[ℝ] E)
      val_inv := by ext v; exact e.apply_symm_apply v
      inv_val := by ext v; exact e.symm_apply_apply v }
  change Ring.inverse (u : E →L[ℝ] E) = (u⁻¹ : (E →L[ℝ] E)ˣ)
  exact Ring.inverse_unit u

private theorem contDiffOn_open_of_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : Set E}
    (h : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U) :
    ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ f O := by
  choose U hUopen hxU hUcd using fun x (hx : x ∈ K) => h x hx
  refine ⟨⋃ (x : E) (hx : x ∈ K), U x hx,
    isOpen_iUnion fun x => isOpen_iUnion fun hx => hUopen x hx,
    fun x hx => mem_iUnion₂.2 ⟨x, hx, hxU x hx⟩, ?_⟩
  intro p hp
  obtain ⟨x, hx, hpU⟩ := mem_iUnion₂.1 hp
  exact ((hUcd x hx).contDiffAt ((hUopen x hx).mem_nhds hpU)).contDiffWithinAt

private theorem contDiffOn_ring_inverse_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : A → (E →L[ℝ] E)} {U : Set A} (hUo : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {x₀ : A} (hx₀ : x₀ ∈ U) (hu : IsUnit (g x₀)) :
    ∃ V : Set A, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ (fun p => Ring.inverse (g p)) V := by
  let V : Set A := U ∩ g ⁻¹' {L | IsUnit L}
  have hVo : IsOpen V := hg.continuousOn.isOpen_inter_preimage hUo Units.isOpen
  refine ⟨V, hVo, ⟨hx₀, hu⟩, inter_subset_left, fun p hp => ?_⟩
  obtain ⟨u, hu'⟩ := hp.2
  have hinv : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (g p) :=
    hu' ▸ contDiffAt_ring_inverse ℝ u
  have hgp : ContDiffAt ℝ ∞ g p := hg.contDiffAt (hUo.mem_nhds hp.1)
  exact (hinv.comp p hgp).contDiffWithinAt

private theorem conj_ring_inverse_coords {T : FloerTarget} (L : T.E →L[ℝ] T.E)
    (z₁ z₂ b₁ b₂ : T.M)
    (hz₁ : z₁ ∈ (extChartAt T.I b₁).source) (hz₂ : z₂ ∈ (extChartAt T.I b₂).source) :
    Ring.inverse ((T.toCoords b₂ z₂).comp (L.comp (T.fromCoords b₁ z₁))) =
      (T.toCoords b₁ z₁).comp ((Ring.inverse L).comp (T.fromCoords b₂ z₂)) := by
  classical
  let c₁ : (T.E →L[ℝ] T.E)ˣ :=
    ⟨T.toCoords b₁ z₁, T.fromCoords b₁ z₁,
      by ext v; exact Coefficient.to_from b₁ z₁ hz₁ v,
      by ext v; exact Coefficient.from_to b₁ z₁ hz₁ v⟩
  let c₂ : (T.E →L[ℝ] T.E)ˣ :=
    ⟨T.toCoords b₂ z₂, T.fromCoords b₂ z₂,
      by ext v; exact Coefficient.to_from b₂ z₂ hz₂ v,
      by ext v; exact Coefficient.from_to b₂ z₂ hz₂ v⟩
  rcases em (IsUnit L) with hL | hL
  · obtain ⟨uL, rfl⟩ := hL
    have hmul : ((c₂ * uL * c₁⁻¹ : (T.E →L[ℝ] T.E)ˣ) : T.E →L[ℝ] T.E) =
        (T.toCoords b₂ z₂).comp ((uL : T.E →L[ℝ] T.E).comp (T.fromCoords b₁ z₁)) := by
      ext v; rfl
    rw [← hmul, Ring.inverse_unit, Ring.inverse_unit]
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    ext v; rfl
  · have hnot : ¬ IsUnit ((T.toCoords b₂ z₂).comp (L.comp (T.fromCoords b₁ z₁))) := by
      intro hu
      apply hL
      have hL_eq : L = (c₂⁻¹ : (T.E →L[ℝ] T.E)ˣ) *
          ((T.toCoords b₂ z₂).comp (L.comp (T.fromCoords b₁ z₁))) *
          (c₁ : (T.E →L[ℝ] T.E)ˣ) := by
        ext v
        change L v = T.fromCoords b₂ z₂ (T.toCoords b₂ z₂ (L (T.fromCoords b₁ z₁ (T.toCoords b₁ z₁ v))))
        rw [Coefficient.from_to b₁ z₁ hz₁, Coefficient.from_to b₂ z₂ hz₂]
      rw [hL_eq]
      exact c₂⁻¹.isUnit.mul (hu.mul c₁.isUnit)
    rw [Ring.inverse_non_unit _ hnot, Ring.inverse_non_unit _ hL]
    ext v; simp

private theorem smooth_M_src_patch {X : FloerCylinderInput}
    [FiniteDimensional ℝ X.target.E]
    (tr : FloerRealTransport X.target)
    (FU : FloerLocalUnitaryTransport X.path)
    (U : ℝ × PlaneCoord → X.target.M)
    (hUsmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) X.target.I ∞ U)
    (a_r s₀_r : ℝ)
    (hInDom : ∀ y : PlaneCoord, (y 1, U (a_r, y), U (s₀_r, y)) ∈ FU.dom)
    (hlift_eq : ∀ y : PlaneCoord, X.liftMap y = U (s₀_r, y))
    (b : X.target.M) (dim : ℕ) (frame : X.target.E ≃L[ℝ] (Fin dim → ℝ))
    (K : Set PlaneCoord) (hK_src : ∀ y ∈ K, U (s₀_r, y) ∈ (extChartAt X.target.I b).source) :
    ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧ ({s₀_r} ×ˢ K) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        (frame : X.target.E →L[ℝ] (Fin dim → ℝ)).comp
          ((X.target.toCoords b (X.liftMap p.2)).comp
            (((Ring.inverse (tr.map (U (s₀_r, p.2)) (U p))).comp
              ((FU.map (p.2 1) (U (a_r, p.2)) (U p)).comp
                (Ring.inverse (FU.map (p.2 1) (U (a_r, p.2)) (U (s₀_r, p.2)))))).comp
              ((X.target.fromCoords b (X.liftMap p.2)).comp
                (frame.symm : (Fin dim → ℝ) →L[ℝ] X.target.E))))) O := by
  classical
  let T := X.target
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : T2Space T.E := t2Space_of_metric
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  have hU_chart_cd : ∀ (c : T.M) (r₀ : ℝ) (y₀ : PlaneCoord),
      U (r₀, y₀) ∈ (extChartAt T.I c).source →
      ContDiffAt ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I c (U p)) (r₀, y₀) := by
    intro c r₀ y₀ hmem
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, T.E) ∞
        (fun p : ℝ × PlaneCoord => extChartAt T.I c (U p)) (r₀, y₀) :=
      (contMDiffAt_extChartAt' (I := T.I) (by rwa [extChartAt_source] at hmem)).comp (r₀, y₀)
        (hUsmooth (r₀, y₀))
    have h2 := (contMDiffAt_iff.1 h1).2
    have hrange : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) = univ := by
      ext ⟨r, y⟩; exact ⟨fun _ => trivial, fun _ => ⟨(r, y), rfl⟩⟩
    rw [hrange, contDiffWithinAt_univ] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine contDiffOn_open_of_local ?_
  rintro ⟨r₀, y₀⟩ ⟨hr₀, hy₀⟩
  change r₀ = s₀_r at hr₀
  rw [hr₀]
  have hy₀_src : U (s₀_r, y₀) ∈ (extChartAt T.I b).source := hK_src y₀ hy₀
  let a₀ : T.M := U (a_r, y₀)
  have ha₀_src : a₀ ∈ (extChartAt T.I a₀).source := mem_extChartAt_source a₀
  let W₀ : Set (ℝ × PlaneCoord) :=
    (U ⁻¹' (extChartAt T.I b).source) ∩
    ((fun p : ℝ × PlaneCoord => U (s₀_r, p.2)) ⁻¹' (extChartAt T.I b).source) ∩
    ((fun p : ℝ × PlaneCoord => U (a_r, p.2)) ⁻¹' (extChartAt T.I a₀).source)
  have hW₀_open : IsOpen W₀ :=
    (((isOpen_extChartAt_source (I := T.I) b).preimage hUsmooth.continuous).inter
      ((isOpen_extChartAt_source (I := T.I) b).preimage
        (hUsmooth.continuous.comp (continuous_const.prod_mk continuous_snd)))).inter
      ((isOpen_extChartAt_source (I := T.I) a₀).preimage
        (hUsmooth.continuous.comp (continuous_const.prod_mk continuous_snd)))
  have hW₀_mem : (s₀_r, y₀) ∈ W₀ := ⟨⟨hy₀_src, hy₀_src⟩, ha₀_src⟩
  have hUc_r : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I b (U p)) W₀ :=
    fun p hp => (hU_chart_cd b p.1 p.2 hp.1.1).contDiffWithinAt
  have hUc_s₀ : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I b (U (s₀_r, p.2))) W₀ :=
    fun p hp =>
      (ContDiffAt.comp (g := fun q : ℝ × PlaneCoord => extChartAt T.I b (U q)) p
        (hU_chart_cd b s₀_r p.2 hp.1.2)
        (contDiffAt_const.prod contDiffAt_snd)).contDiffWithinAt
  have hUc_a : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I a₀ (U (a_r, p.2))) W₀ :=
    fun p hp =>
      (ContDiffAt.comp (g := fun q : ℝ × PlaneCoord => extChartAt T.I a₀ (U q)) p
        (hU_chart_cd a₀ a_r p.2 hp.2)
        (contDiffAt_const.prod contDiffAt_snd)).contDiffWithinAt
  have hy1_cd : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => p.2 1) W₀ :=
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hPcd⟩ :=
    tr.smooth_in_charts (U (s₀_r, y₀)) (U (s₀_r, y₀)) (tr.diag_mem _) b b hy₀_src hy₀_src
  let G_P : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cP tr b b (extChartAt T.I b (U (s₀_r, p.2)), extChartAt T.I b (U p))
  have hG_P_id : G_P (s₀_r, y₀) = ContinuousLinearMap.id ℝ T.E := by
    dsimp only [G_P]
    rw [cP_point tr b b hy₀_src hy₀_src, tr.map_diag, ContinuousLinearMap.id_comp]
    ext v
    exact Coefficient.to_from b (U (s₀_r, y₀)) hy₀_src v
  let cU_fn : ℝ × T.E × T.E → (T.E →L[ℝ] T.E) := fun z =>
    let m₁ := (extChartAt T.I a₀).symm z.2.1
    let m₂ := (extChartAt T.I b).symm z.2.2
    (T.toCoords b m₂).comp ((FU.map z.1 m₁ m₂).comp (T.fromCoords a₀ m₁))
  let domU : Set (ℝ × T.E × T.E) :=
    {z | z.2.1 ∈ (extChartAt T.I a₀).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
      (z.1, (extChartAt T.I a₀).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ FU.dom}
  have hdomU_open : IsOpen domU := by
    have h1 : IsOpen {z : ℝ × T.E × T.E | z.2.1 ∈ (extChartAt T.I a₀).target} :=
      (isOpen_extChartAt_target (I := T.I) a₀).preimage (continuous_fst.comp continuous_snd)
    have h2 : IsOpen {z : ℝ × T.E × T.E | z.2.2 ∈ (extChartAt T.I b).target} :=
      (isOpen_extChartAt_target (I := T.I) b).preimage (continuous_snd.comp continuous_snd)
    have h3 : ContinuousOn (fun z : ℝ × T.E × T.E =>
        (z.1, (extChartAt T.I a₀).symm z.2.1, (extChartAt T.I b).symm z.2.2))
        ({z | z.2.1 ∈ (extChartAt T.I a₀).target} ∩ {z | z.2.2 ∈ (extChartAt T.I b).target}) :=
      continuous_fst.continuousOn.prod
        (((continuousOn_extChartAt_symm (I := T.I) a₀).comp (continuous_fst.comp continuous_snd).continuousOn
          (fun z hz => hz.1)).prod
        ((continuousOn_extChartAt_symm (I := T.I) b).comp (continuous_snd.comp continuous_snd).continuousOn
          (fun z hz => hz.2)))
    have h3' := h3.isOpen_inter_preimage (h1.inter h2) FU.isOpen_dom
    convert h3' using 1
    ext z; simp [domU, and_assoc]
  have hz₀_mem : (y₀ 1, extChartAt T.I a₀ a₀, extChartAt T.I b (U (s₀_r, y₀))) ∈ domU := by
    refine ⟨(extChartAt T.I a₀).map_source ha₀_src, (extChartAt T.I b).map_source hy₀_src, ?_⟩
    rw [(extChartAt T.I a₀).left_inv ha₀_src, (extChartAt T.I b).left_inv hy₀_src]
    exact hInDom y₀
  let W₀a : Set (ℝ × PlaneCoord) :=
    W₀ ∩ ((fun p : ℝ × PlaneCoord => (extChartAt T.I b (U (s₀_r, p.2)), extChartAt T.I b (U p))) ⁻¹' (V₁ ×ˢ V₂))
  have hW₀a_open : IsOpen W₀a :=
    (hUc_s₀.continuousOn.prod hUc_r.continuousOn).isOpen_inter_preimage hW₀_open (hV₁.prod hV₂)
  have hW₀a_mem : (s₀_r, y₀) ∈ W₀a := ⟨hW₀_mem, hm₁, hm₂⟩
  let W₀b : Set (ℝ × PlaneCoord) :=
    W₀a ∩ ((fun p : ℝ × PlaneCoord => (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U p))) ⁻¹' domU)
  have hW₀b_open : IsOpen W₀b :=
    ((hy1_cd.continuousOn.prod (hUc_a.continuousOn.prod hUc_r.continuousOn)).mono
      inter_subset_left).isOpen_inter_preimage hW₀a_open hdomU_open
  have hW₀b_mem : (s₀_r, y₀) ∈ W₀b := ⟨hW₀a_mem, hz₀_mem⟩
  let W₁ : Set (ℝ × PlaneCoord) :=
    W₀b ∩ ((fun p : ℝ × PlaneCoord => (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U (s₀_r, p.2)))) ⁻¹' domU)
  have hW₁_open : IsOpen W₁ :=
    ((hy1_cd.continuousOn.prod (hUc_a.continuousOn.prod hUc_s₀.continuousOn)).mono
      (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hW₀b_open hdomU_open
  have hW₁_mem : (s₀_r, y₀) ∈ W₁ := ⟨hW₀b_mem, hz₀_mem⟩
  have hW₁_sub : W₁ ⊆ W₀ := inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  let G_Ur : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cU_fn (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U p))
  let G_Us₀ : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cU_fn (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U (s₀_r, p.2)))
  have hG_P : ContDiffOn ℝ ∞ G_P W₁ :=
    hPcd.comp ((hUc_s₀.prod hUc_r).mono hW₁_sub) (fun p hp => hp.1.1.2)
  have hG_Ur : ContDiffOn ℝ ∞ G_Ur W₁ :=
    (FU.smooth_in_charts a₀ b).comp ((hy1_cd.prod (hUc_a.prod hUc_r)).mono hW₁_sub)
      (fun p hp => hp.1.2)
  have hG_Us₀ : ContDiffOn ℝ ∞ G_Us₀ W₁ :=
    (FU.smooth_in_charts a₀ b).comp ((hy1_cd.prod (hUc_a.prod hUc_s₀)).mono hW₁_sub)
      (fun p hp => hp.2)
  have hG_Us₀_unit : IsUnit (G_Us₀ (s₀_r, y₀)) := by
    have hUunit : IsUnit (FU.map (y₀ 1) a₀ (U (s₀_r, y₀))) :=
      FU.map_unit (y₀ 1) _ _ (hInDom y₀)
    have hto_b : IsUnit (T.toCoords b (U (s₀_r, y₀))) := by
      refine ⟨⟨T.toCoords b (U (s₀_r, y₀)), T.fromCoords b (U (s₀_r, y₀)), ?_, ?_⟩, rfl⟩
      · ext v; exact Coefficient.to_from b (U (s₀_r, y₀)) hy₀_src v
      · ext v; exact Coefficient.from_to b (U (s₀_r, y₀)) hy₀_src v
    have hfrom_a : IsUnit (T.fromCoords a₀ a₀) := by
      refine ⟨⟨T.fromCoords a₀ a₀, T.toCoords a₀ a₀, ?_, ?_⟩, rfl⟩
      · ext v; exact Coefficient.from_to a₀ a₀ ha₀_src v
      · ext v; exact Coefficient.to_from a₀ a₀ ha₀_src v
    have heq : G_Us₀ (s₀_r, y₀) =
        (T.toCoords b (U (s₀_r, y₀))).comp
          ((FU.map (y₀ 1) a₀ (U (s₀_r, y₀))).comp (T.fromCoords a₀ a₀)) := by
      dsimp only [G_Us₀, cU_fn]
      rw [(extChartAt T.I a₀).left_inv ha₀_src, (extChartAt T.I b).left_inv hy₀_src]
    rw [heq]
    exact hto_b.mul (hUunit.mul hfrom_a)
  obtain ⟨W₂, hW₂_open, hW₂_mem, hW₂_sub, hG_P_inv⟩ :=
    contDiffOn_ring_inverse_open hW₁_open hG_P hW₁_mem (by rw [hG_P_id]; exact isUnit_one)
  obtain ⟨W₃, hW₃_open, hW₃_mem, hW₃_sub, hG_Us₀_inv⟩ :=
    contDiffOn_ring_inverse_open hW₂_open (hG_Us₀.mono hW₂_sub) hW₂_mem hG_Us₀_unit
  have hprod_cd : ContDiffOn ℝ ∞
      (fun p => (Ring.inverse (G_P p)).comp ((G_Ur p).comp (Ring.inverse (G_Us₀ p)))) W₃ :=
    (hG_P_inv.mono hW₃_sub).clm_comp ((hG_Ur.mono (hW₃_sub.trans hW₂_sub)).clm_comp hG_Us₀_inv)
  have hframe_cd : ContDiffOn ℝ ∞
      (fun p => (frame : T.E →L[ℝ] (Fin dim → ℝ)).comp
        (((Ring.inverse (G_P p)).comp ((G_Ur p).comp (Ring.inverse (G_Us₀ p)))).comp
          (frame.symm : (Fin dim → ℝ) →L[ℝ] T.E))) W₃ :=
    contDiffOn_const.clm_comp (hprod_cd.clm_comp contDiffOn_const)
  refine ⟨W₃, hW₃_open, hW₃_mem, hframe_cd.congr fun p hp => ?_⟩
  have hp0 : p ∈ W₀ := hW₁_sub (hW₂_sub (hW₃_sub hp))
  have hr : U p ∈ (extChartAt T.I b).source := hp0.1.1
  have hs₀p : U (s₀_r, p.2) ∈ (extChartAt T.I b).source := hp0.1.2
  have ha_p : U (a_r, p.2) ∈ (extChartAt T.I a₀).source := hp0.2
  rw [hlift_eq p.2]
  congr 1
  have hGP_eq : G_P p = (T.toCoords b (U p)).comp
      ((tr.map (U (s₀_r, p.2)) (U p)).comp (T.fromCoords b (U (s₀_r, p.2)))) :=
    cP_point tr b b hs₀p hr
  have hGUr_eq : G_Ur p = (T.toCoords b (U p)).comp
      ((FU.map (p.2 1) (U (a_r, p.2)) (U p)).comp (T.fromCoords a₀ (U (a_r, p.2)))) := by
    dsimp only [G_Ur, cU_fn]
    rw [(extChartAt T.I a₀).left_inv ha_p, (extChartAt T.I b).left_inv hr]
  have hGUs₀_eq : G_Us₀ p = (T.toCoords b (U (s₀_r, p.2))).comp
      ((FU.map (p.2 1) (U (a_r, p.2)) (U (s₀_r, p.2))).comp (T.fromCoords a₀ (U (a_r, p.2)))) := by
    dsimp only [G_Us₀, cU_fn]
    rw [(extChartAt T.I a₀).left_inv ha_p, (extChartAt T.I b).left_inv hs₀p]
  rw [hGP_eq, hGUr_eq, hGUs₀_eq,
    conj_ring_inverse_coords _ _ _ _ _ hs₀p hr,
    conj_ring_inverse_coords _ _ _ _ _ ha_p hs₀p]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, T]
  rw [Coefficient.from_to b (U p) hr, Coefficient.from_to a₀ (U (a_r, p.2)) ha_p]

private theorem smooth_M_tgt_patch {X : FloerCylinderInput}
    [FiniteDimensional ℝ X.target.E]
    (tr : FloerRealTransport X.target)
    (FU : FloerLocalUnitaryTransport X.path)
    (U : ℝ × PlaneCoord → X.target.M)
    (hUsmooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) X.target.I ∞ U)
    (a_r s₀_r : ℝ)
    (hInDom : ∀ y : PlaneCoord, (y 1, U (a_r, y), U (s₀_r, y)) ∈ FU.dom)
    (hlift_eq : ∀ y : PlaneCoord, X.liftMap y = U (s₀_r, y))
    (b : X.target.M) (dim : ℕ) (frame : X.target.E ≃L[ℝ] (Fin dim → ℝ))
    (K : Set PlaneCoord) (hK_src : ∀ y ∈ K, U (s₀_r, y) ∈ (extChartAt X.target.I b).source) :
    ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧ ({s₀_r} ×ˢ K) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        (frame : X.target.E →L[ℝ] (Fin dim → ℝ)).comp
          ((X.target.toCoords b (X.liftMap p.2)).comp
            (((Ring.inverse (tr.complexMap (X.path.J (p.2 1)) (X.path.J (p.2 1))
                (U (s₀_r, p.2)) (U p))).comp
              ((FU.map (p.2 1) (U (a_r, p.2)) (U p)).comp
                (Ring.inverse (FU.map (p.2 1) (U (a_r, p.2)) (U (s₀_r, p.2)))))).comp
              ((X.target.fromCoords b (X.liftMap p.2)).comp
                (frame.symm : (Fin dim → ℝ) →L[ℝ] X.target.E))))) O := by
  classical
  let T := X.target
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : T2Space T.E := t2Space_of_metric
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  have hU_chart_cd : ∀ (c : T.M) (r₀ : ℝ) (y₀ : PlaneCoord),
      U (r₀, y₀) ∈ (extChartAt T.I c).source →
      ContDiffAt ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I c (U p)) (r₀, y₀) := by
    intro c r₀ y₀ hmem
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, T.E) ∞
        (fun p : ℝ × PlaneCoord => extChartAt T.I c (U p)) (r₀, y₀) :=
      (contMDiffAt_extChartAt' (I := T.I) (by rwa [extChartAt_source] at hmem)).comp (r₀, y₀)
        (hUsmooth (r₀, y₀))
    have h2 := (contMDiffAt_iff.1 h1).2
    have hrange : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) = univ := by
      ext ⟨r, y⟩; exact ⟨fun _ => trivial, fun _ => ⟨(r, y), rfl⟩⟩
    rw [hrange, contDiffWithinAt_univ] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine contDiffOn_open_of_local ?_
  rintro ⟨r₀, y₀⟩ ⟨hr₀, hy₀⟩
  change r₀ = s₀_r at hr₀
  rw [hr₀]
  have hy₀_src : U (s₀_r, y₀) ∈ (extChartAt T.I b).source := hK_src y₀ hy₀
  let a₀ : T.M := U (a_r, y₀)
  have ha₀_src : a₀ ∈ (extChartAt T.I a₀).source := mem_extChartAt_source a₀
  let W₀ : Set (ℝ × PlaneCoord) :=
    (U ⁻¹' (extChartAt T.I b).source) ∩
    ((fun p : ℝ × PlaneCoord => U (s₀_r, p.2)) ⁻¹' (extChartAt T.I b).source) ∩
    ((fun p : ℝ × PlaneCoord => U (a_r, p.2)) ⁻¹' (extChartAt T.I a₀).source)
  have hW₀_open : IsOpen W₀ :=
    (((isOpen_extChartAt_source (I := T.I) b).preimage hUsmooth.continuous).inter
      ((isOpen_extChartAt_source (I := T.I) b).preimage
        (hUsmooth.continuous.comp (continuous_const.prod_mk continuous_snd)))).inter
      ((isOpen_extChartAt_source (I := T.I) a₀).preimage
        (hUsmooth.continuous.comp (continuous_const.prod_mk continuous_snd)))
  have hW₀_mem : (s₀_r, y₀) ∈ W₀ := ⟨⟨hy₀_src, hy₀_src⟩, ha₀_src⟩
  have hUc_r : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I b (U p)) W₀ :=
    fun p hp => (hU_chart_cd b p.1 p.2 hp.1.1).contDiffWithinAt
  have hUc_s₀ : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I b (U (s₀_r, p.2))) W₀ :=
    fun p hp =>
      (ContDiffAt.comp (g := fun q : ℝ × PlaneCoord => extChartAt T.I b (U q)) p
        (hU_chart_cd b s₀_r p.2 hp.1.2)
        (contDiffAt_const.prod contDiffAt_snd)).contDiffWithinAt
  have hUc_a : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => extChartAt T.I a₀ (U (a_r, p.2))) W₀ :=
    fun p hp =>
      (ContDiffAt.comp (g := fun q : ℝ × PlaneCoord => extChartAt T.I a₀ (U q)) p
        (hU_chart_cd a₀ a_r p.2 hp.2)
        (contDiffAt_const.prod contDiffAt_snd)).contDiffWithinAt
  have hy1_cd : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => p.2 1) W₀ :=
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  obtain ⟨V₁, V₂, hV₁, hV₂, hm₁, hm₂, hPcd⟩ :=
    tr.smooth_in_charts (U (s₀_r, y₀)) (U (s₀_r, y₀)) (tr.diag_mem _) b b hy₀_src hy₀_src
  let G_P : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cP tr b b (extChartAt T.I b (U (s₀_r, p.2)), extChartAt T.I b (U p))
  have hJcd_on := Connection.corrected_complex_joint_smooth X b
  let G_Jr : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    X.complexAt (p.2 1) b (extChartAt T.I b (U p))
  let G_Js₀ : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    X.complexAt (p.2 1) b (extChartAt T.I b (U (s₀_r, p.2)))
  let G_Pc : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    (1 / 2 : ℝ) • (G_P p - (G_Jr p).comp ((G_P p).comp (G_Js₀ p)))
  have hG_Pc_id : G_Pc (s₀_r, y₀) = ContinuousLinearMap.id ℝ T.E := by
    dsimp only [G_Pc, G_P, G_Jr, G_Js₀, FloerCylinderInput.complexAt]
    rw [cP_point tr b b hy₀_src hy₀_src, tr.map_diag, ContinuousLinearMap.id_comp]
    change (1 / 2 : ℝ) • ((T.toCoords b (U (s₀_r, y₀))).comp (T.fromCoords b (U (s₀_r, y₀))) -
      ((T.toCoords b ((extChartAt T.I b).symm (extChartAt T.I b (U (s₀_r, y₀))))).comp
        (((X.path.J (y₀ 1)).endo _).comp (T.fromCoords b _))).comp
      (((T.toCoords b (U (s₀_r, y₀))).comp (T.fromCoords b (U (s₀_r, y₀)))).comp
        ((T.toCoords b _).comp (((X.path.J (y₀ 1)).endo _).comp (T.fromCoords b _))))) = _
    rw [(extChartAt T.I b).left_inv hy₀_src]
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [Coefficient.to_from b (U (s₀_r, y₀)) hy₀_src,
      Coefficient.from_to b (U (s₀_r, y₀)) hy₀_src]
    change (1 / 2 : ℝ) • (v - T.toCoords b (U (s₀_r, y₀))
      ((X.path.J (y₀ 1)).endo (U (s₀_r, y₀))
        (T.fromCoords b (U (s₀_r, y₀))
          (T.toCoords b (U (s₀_r, y₀))
            ((X.path.J (y₀ 1)).endo (U (s₀_r, y₀))
              (T.fromCoords b (U (s₀_r, y₀)) v)))))) = v
    rw [Coefficient.from_to b (U (s₀_r, y₀)) hy₀_src,
      (X.path.J (y₀ 1)).sq (U (s₀_r, y₀)),
      map_neg, Coefficient.to_from b (U (s₀_r, y₀)) hy₀_src,
      sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
    norm_num
  let cU_fn : ℝ × T.E × T.E → (T.E →L[ℝ] T.E) := fun z =>
    let m₁ := (extChartAt T.I a₀).symm z.2.1
    let m₂ := (extChartAt T.I b).symm z.2.2
    (T.toCoords b m₂).comp ((FU.map z.1 m₁ m₂).comp (T.fromCoords a₀ m₁))
  let domU : Set (ℝ × T.E × T.E) :=
    {z | z.2.1 ∈ (extChartAt T.I a₀).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
      (z.1, (extChartAt T.I a₀).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ FU.dom}
  have hdomU_open : IsOpen domU := by
    have h1 : IsOpen {z : ℝ × T.E × T.E | z.2.1 ∈ (extChartAt T.I a₀).target} :=
      (isOpen_extChartAt_target (I := T.I) a₀).preimage (continuous_fst.comp continuous_snd)
    have h2 : IsOpen {z : ℝ × T.E × T.E | z.2.2 ∈ (extChartAt T.I b).target} :=
      (isOpen_extChartAt_target (I := T.I) b).preimage (continuous_snd.comp continuous_snd)
    have h3 : ContinuousOn (fun z : ℝ × T.E × T.E =>
        (z.1, (extChartAt T.I a₀).symm z.2.1, (extChartAt T.I b).symm z.2.2))
        ({z | z.2.1 ∈ (extChartAt T.I a₀).target} ∩ {z | z.2.2 ∈ (extChartAt T.I b).target}) :=
      continuous_fst.continuousOn.prod
        (((continuousOn_extChartAt_symm (I := T.I) a₀).comp (continuous_fst.comp continuous_snd).continuousOn
          (fun z hz => hz.1)).prod
        ((continuousOn_extChartAt_symm (I := T.I) b).comp (continuous_snd.comp continuous_snd).continuousOn
          (fun z hz => hz.2)))
    have h3' := h3.isOpen_inter_preimage (h1.inter h2) FU.isOpen_dom
    convert h3' using 1
    ext z; simp [domU, and_assoc]
  have hz₀_mem : (y₀ 1, extChartAt T.I a₀ a₀, extChartAt T.I b (U (s₀_r, y₀))) ∈ domU := by
    refine ⟨(extChartAt T.I a₀).map_source ha₀_src, (extChartAt T.I b).map_source hy₀_src, ?_⟩
    rw [(extChartAt T.I a₀).left_inv ha₀_src, (extChartAt T.I b).left_inv hy₀_src]
    exact hInDom y₀
  let W₀a : Set (ℝ × PlaneCoord) :=
    W₀ ∩ ((fun p : ℝ × PlaneCoord => (extChartAt T.I b (U (s₀_r, p.2)), extChartAt T.I b (U p))) ⁻¹' (V₁ ×ˢ V₂))
  have hW₀a_open : IsOpen W₀a :=
    (hUc_s₀.continuousOn.prod hUc_r.continuousOn).isOpen_inter_preimage hW₀_open (hV₁.prod hV₂)
  have hW₀a_mem : (s₀_r, y₀) ∈ W₀a := ⟨hW₀_mem, hm₁, hm₂⟩
  let W₀b : Set (ℝ × PlaneCoord) :=
    W₀a ∩ ((fun p : ℝ × PlaneCoord => (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U p))) ⁻¹' domU)
  have hW₀b_open : IsOpen W₀b :=
    ((hy1_cd.continuousOn.prod (hUc_a.continuousOn.prod hUc_r.continuousOn)).mono
      inter_subset_left).isOpen_inter_preimage hW₀a_open hdomU_open
  have hW₀b_mem : (s₀_r, y₀) ∈ W₀b := ⟨hW₀a_mem, hz₀_mem⟩
  let W₁ : Set (ℝ × PlaneCoord) :=
    W₀b ∩ ((fun p : ℝ × PlaneCoord => (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U (s₀_r, p.2)))) ⁻¹' domU)
  have hW₁_open : IsOpen W₁ :=
    ((hy1_cd.continuousOn.prod (hUc_a.continuousOn.prod hUc_s₀.continuousOn)).mono
      (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hW₀b_open hdomU_open
  have hW₁_mem : (s₀_r, y₀) ∈ W₁ := ⟨hW₀b_mem, hz₀_mem⟩
  have hW₁_sub : W₁ ⊆ W₀ := inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  let G_Ur : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cU_fn (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U p))
  let G_Us₀ : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun p =>
    cU_fn (p.2 1, extChartAt T.I a₀ (U (a_r, p.2)), extChartAt T.I b (U (s₀_r, p.2)))
  have hG_P : ContDiffOn ℝ ∞ G_P W₁ :=
    hPcd.comp ((hUc_s₀.prod hUc_r).mono hW₁_sub) (fun p hp => hp.1.1.2)
  have hG_Jr : ContDiffOn ℝ ∞ G_Jr W₁ :=
    hJcd_on.comp ((hy1_cd.prod hUc_r).mono hW₁_sub)
      (fun p hp => ⟨mem_univ _, (extChartAt T.I b).map_source (hW₁_sub hp).1.1⟩)
  have hG_Js₀ : ContDiffOn ℝ ∞ G_Js₀ W₁ :=
    hJcd_on.comp ((hy1_cd.prod hUc_s₀).mono hW₁_sub)
      (fun p hp => ⟨mem_univ _, (extChartAt T.I b).map_source (hW₁_sub hp).1.2⟩)
  have hG_Pc : ContDiffOn ℝ ∞ G_Pc W₁ :=
    contDiffOn_const.smul (hG_P.sub (hG_Jr.clm_comp (hG_P.clm_comp hG_Js₀)))
  have hG_Ur : ContDiffOn ℝ ∞ G_Ur W₁ :=
    (FU.smooth_in_charts a₀ b).comp ((hy1_cd.prod (hUc_a.prod hUc_r)).mono hW₁_sub)
      (fun p hp => hp.1.2)
  have hG_Us₀ : ContDiffOn ℝ ∞ G_Us₀ W₁ :=
    (FU.smooth_in_charts a₀ b).comp ((hy1_cd.prod (hUc_a.prod hUc_s₀)).mono hW₁_sub)
      (fun p hp => hp.2)
  have hG_Us₀_unit : IsUnit (G_Us₀ (s₀_r, y₀)) := by
    have hUunit : IsUnit (FU.map (y₀ 1) a₀ (U (s₀_r, y₀))) :=
      FU.map_unit (y₀ 1) _ _ (hInDom y₀)
    have hto_b : IsUnit (T.toCoords b (U (s₀_r, y₀))) := by
      refine ⟨⟨T.toCoords b (U (s₀_r, y₀)), T.fromCoords b (U (s₀_r, y₀)), ?_, ?_⟩, rfl⟩
      · ext v; exact Coefficient.to_from b (U (s₀_r, y₀)) hy₀_src v
      · ext v; exact Coefficient.from_to b (U (s₀_r, y₀)) hy₀_src v
    have hfrom_a : IsUnit (T.fromCoords a₀ a₀) := by
      refine ⟨⟨T.fromCoords a₀ a₀, T.toCoords a₀ a₀, ?_, ?_⟩, rfl⟩
      · ext v; exact Coefficient.from_to a₀ a₀ ha₀_src v
      · ext v; exact Coefficient.to_from a₀ a₀ ha₀_src v
    have heq : G_Us₀ (s₀_r, y₀) =
        (T.toCoords b (U (s₀_r, y₀))).comp
          ((FU.map (y₀ 1) a₀ (U (s₀_r, y₀))).comp (T.fromCoords a₀ a₀)) := by
      dsimp only [G_Us₀, cU_fn]
      rw [(extChartAt T.I a₀).left_inv ha₀_src, (extChartAt T.I b).left_inv hy₀_src]
    rw [heq]
    exact hto_b.mul (hUunit.mul hfrom_a)
  obtain ⟨W₂, hW₂_open, hW₂_mem, hW₂_sub, hG_Pc_inv⟩ :=
    contDiffOn_ring_inverse_open hW₁_open hG_Pc hW₁_mem (by rw [hG_Pc_id]; exact isUnit_one)
  obtain ⟨W₃, hW₃_open, hW₃_mem, hW₃_sub, hG_Us₀_inv⟩ :=
    contDiffOn_ring_inverse_open hW₂_open (hG_Us₀.mono hW₂_sub) hW₂_mem hG_Us₀_unit
  have hprod_cd : ContDiffOn ℝ ∞
      (fun p => (Ring.inverse (G_Pc p)).comp ((G_Ur p).comp (Ring.inverse (G_Us₀ p)))) W₃ :=
    (hG_Pc_inv.mono hW₃_sub).clm_comp ((hG_Ur.mono (hW₃_sub.trans hW₂_sub)).clm_comp hG_Us₀_inv)
  have hframe_cd : ContDiffOn ℝ ∞
      (fun p => (frame : T.E →L[ℝ] (Fin dim → ℝ)).comp
        (((Ring.inverse (G_Pc p)).comp ((G_Ur p).comp (Ring.inverse (G_Us₀ p)))).comp
          (frame.symm : (Fin dim → ℝ) →L[ℝ] T.E))) W₃ :=
    contDiffOn_const.clm_comp (hprod_cd.clm_comp contDiffOn_const)
  refine ⟨W₃, hW₃_open, hW₃_mem, hframe_cd.congr fun p hp => ?_⟩
  have hp0 : p ∈ W₀ := hW₁_sub (hW₂_sub (hW₃_sub hp))
  have hr : U p ∈ (extChartAt T.I b).source := hp0.1.1
  have hs₀p : U (s₀_r, p.2) ∈ (extChartAt T.I b).source := hp0.1.2
  have ha_p : U (a_r, p.2) ∈ (extChartAt T.I a₀).source := hp0.2
  rw [hlift_eq p.2]
  congr 1
  have hGPc_eq : G_Pc p = (T.toCoords b (U p)).comp
      ((tr.complexMap (X.path.J (p.2 1)) (X.path.J (p.2 1))
          (U (s₀_r, p.2)) (U p)).comp (T.fromCoords b (U (s₀_r, p.2)))) := by
    dsimp only [G_Pc, G_P, G_Jr, G_Js₀, FloerCylinderInput.complexAt,
      FloerRealTransport.complexMap]
    rw [cP_point tr b b hs₀p hr]
    ext v
    change (1 / 2 : ℝ) • (T.toCoords b (U p) (tr.map (U (s₀_r, p.2)) (U p)
        (T.fromCoords b (U (s₀_r, p.2)) v)) -
      T.toCoords b ((extChartAt T.I b).symm (extChartAt T.I b (U p)))
        ((X.path.J (p.2 1)).endo _
          (T.fromCoords b _ (T.toCoords b (U p) (tr.map (U (s₀_r, p.2)) (U p)
            (T.fromCoords b (U (s₀_r, p.2)) (T.toCoords b _
              ((X.path.J (p.2 1)).endo _ (T.fromCoords b _ v))))))))) = _
    rw [(extChartAt T.I b).left_inv hr, (extChartAt T.I b).left_inv hs₀p,
      Coefficient.from_to b (U p) hr, Coefficient.from_to b (U (s₀_r, p.2)) hs₀p]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply]
    rfl
  have hGUr_eq : G_Ur p = (T.toCoords b (U p)).comp
      ((FU.map (p.2 1) (U (a_r, p.2)) (U p)).comp (T.fromCoords a₀ (U (a_r, p.2)))) := by
    dsimp only [G_Ur, cU_fn]
    rw [(extChartAt T.I a₀).left_inv ha_p, (extChartAt T.I b).left_inv hr]
  have hGUs₀_eq : G_Us₀ p = (T.toCoords b (U (s₀_r, p.2))).comp
      ((FU.map (p.2 1) (U (a_r, p.2)) (U (s₀_r, p.2))).comp (T.fromCoords a₀ (U (a_r, p.2)))) := by
    dsimp only [G_Us₀, cU_fn]
    rw [(extChartAt T.I a₀).left_inv ha_p, (extChartAt T.I b).left_inv hs₀p]
  rw [hGPc_eq, hGUr_eq, hGUs₀_eq,
    conj_ring_inverse_coords _ _ _ _ _ hs₀p hr,
    conj_ring_inverse_coords _ _ _ _ _ ha_p hs₀p]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, T]
  rw [Coefficient.from_to b (U p) hr, Coefficient.from_to a₀ (U (a_r, p.2)) ha_p]

private theorem cast_unitary_dom_map {T : FloerTarget} {p q : FloerEnd T}
    {P₁ P₂ : FloerCylinderPath T p q} (h : P₁ = P₂) (FU : FloerLocalUnitaryTransport P₁) :
    (h ▸ FU).dom = FU.dom ∧ (h ▸ FU).map = FU.map := by
  subst h; exact ⟨rfl, rfl⟩

/-! ### 4. Operator-norm continuity on each subinterval `[F.pts i.castSucc, F.pts i.succ]` -/

private theorem continuousOn_op_subinterval {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {endCut : ℝ}
    {u : unitInterval → FloerCylinderMap T p q}
    (hu : FloerSmoothEndFixedMapLoop m endCut u)
    (F : FloerPiecewiseUnitaryTransport m endCut u)
    (M : UnitaryLoopModels m F) (i : Fin F.N) :
    ContinuousOn (fun s => conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm)
      (Icc (F.pts i.castSucc) (F.pts i.succ)) := by
  classical
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := (m.stage.path.J 0).finite
  haveI : T2Space T.E := t2Space_of_metric
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  obtain ⟨hu0, -, -, ⟨U, hUsmooth, hUeq⟩, hfixed⟩ := hu
  let I_i : Set unitInterval := Icc (F.pts i.castSucc) (F.pts i.succ)
  let P : unitInterval → (m.W →L[ℝ] m.Y) :=
    fun s => conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm
  let st := M.stage
  intro s₀ hs₀
  have hlo₀ : F.pts i.castSucc ≤ s₀ := hs₀.1
  have hhi₀ : s₀ ≤ F.pts i.succ := hs₀.2
  -- Local geometric trivialization centered at `(st s₀).includeData`
  let x₀ : FloerParameterFiber T p q k δ := (st s₀).includeData
  obtain ⟨V, hVopen, hx₀V, ⟨g⟩⟩ :=
    FloerLinearization.Continuity.Trivialization.proved T p q k δ x₀
  let td := mkTrivOpData (st s₀) V hVopen hx₀V g
  have hinc_cont : @Continuous unitInterval (FloerParameterFiber T p q k δ) inferInstance
      (FloerOperatorTopology T p q k δ) (fun s => (st s).includeData) := by
    letI := FloerStage.standard T p q k δ m.R
    letI := FloerOperatorTopology T p q k δ
    exact (FloerStage.continuous_includeData (T := T) (p := p) (q := q) (k := k) (δ := δ)
      (R := m.R)).comp M.cont_stage
  have hpreV_open : IsOpen ((fun s => (st s).includeData) ⁻¹' V) :=
    @IsOpen.preimage _ _ inferInstance (FloerOperatorTopology T p q k δ) _ hinc_cont V hVopen
  have hs₀_preV : s₀ ∈ (fun s => (st s).includeData) ⁻¹' V := hx₀V
  -- Comparison isomorphisms at every `s` with `(st s).includeData ∈ V`
  have hcmp : ∀ (s : unitInterval) (hsV : (st s).includeData ∈ V),
      ∃ (e : M.Ws s ≃L[ℝ] g.toTrivialization.Ws ⟨(st s).includeData, hsV⟩)
        (f : M.Ys s ≃L[ℝ] g.toTrivialization.Ys ⟨(st s).includeData, hsV⟩),
        (M.src s).Compares (g.toTrivialization.srcModel ⟨(st s).includeData, hsV⟩) e ∧
        (M.tgt s).Compares (g.toTrivialization.tgtModel ⟨(st s).includeData, hsV⟩) f ∧
        ∀ w, f (M.op s w) = td.D ⟨(st s).includeData, hsV⟩ (e w) := fun s hsV =>
    FloerDerivative.comparison (st s).includeData.1 (M.Ws s) (M.Ys s)
      (g.toTrivialization.Ws ⟨(st s).includeData, hsV⟩)
      (g.toTrivialization.Ys ⟨(st s).includeData, hsV⟩)
      (M.src s) (M.tgt s)
      (g.toTrivialization.srcModel ⟨(st s).includeData, hsV⟩)
      (g.toTrivialization.tgtModel ⟨(st s).includeData, hsV⟩)
      (M.op s) (td.D ⟨(st s).includeData, hsV⟩) (M.models s) (td.models ⟨(st s).includeData, hsV⟩)
  let A_at : ∀ (s : unitInterval) (hsV : (st s).includeData ∈ V), m.W ≃L[ℝ] g.W := fun s hsV =>
    (M.Φ s).trans ((hcmp s hsV).choose.trans
      (g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩).symm)
  let B_at : ∀ (s : unitInterval) (hsV : (st s).includeData ∈ V), m.Y ≃L[ℝ] g.Y := fun s hsV =>
    (M.Ψ s).trans ((hcmp s hsV).choose_spec.choose.trans
      (g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩).symm)
  have hP_factor : ∀ (s : unitInterval) (hsV : (st s).includeData ∈ V),
      P s = ((B_at s hsV).symm : g.Y →L[ℝ] m.Y).comp
        ((g.toTrivialization.pull td.D ⟨(st s).includeData, hsV⟩).comp
          (A_at s hsV : m.W →L[ℝ] g.W)) := by
    intro s hsV
    let e := (hcmp s hsV).choose
    let f := (hcmp s hsV).choose_spec.choose
    have hc : ∀ w, f (M.op s w) = td.D ⟨(st s).includeData, hsV⟩ (e w) :=
      (hcmp s hsV).choose_spec.choose_spec.2.2
    ext w
    change (M.Ψ s).symm (M.op s (M.Φ s w)) =
      (M.Ψ s).symm (f.symm (g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩
        ((g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩).symm
          (td.D ⟨(st s).includeData, hsV⟩
            (g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩
              ((g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩).symm (e (M.Φ s w))))))))
    rw [(g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩).apply_symm_apply,
      (g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩).apply_symm_apply,
      ← hc, f.symm_apply_apply]
  -- Define smooth end-identity fibrewise multipliers `M_src` and `M_tgt` on `ℝ × PlaneCoord`
  let a : unitInterval := F.pts i.castSucc
  let M_src : ℝ → PlaneCoord → (T.E →L[ℝ] T.E) := fun r y =>
    (Ring.inverse (g.transport.map (U (s₀.1, y)) (U (r, y)))).comp
      ((F.U.map (y 1) (U (a.1, y)) (U (r, y))).comp
        (Ring.inverse (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y)))))
  let M_tgt : ℝ → PlaneCoord → (T.E →L[ℝ] T.E) := fun r y =>
    (Ring.inverse (g.transport.complexMap (m.stage.path.J (y 1)) (m.stage.path.J (y 1))
        (U (s₀.1, y)) (U (r, y)))).comp
      ((F.U.map (y 1) (U (a.1, y)) (U (r, y))).comp
        (Ring.inverse (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y)))))
  have hcomplex_diag : ∀ (r' : ℝ) (z : T.M),
      g.transport.complexMap (m.stage.path.J r') (m.stage.path.J r') z z =
        ContinuousLinearMap.id ℝ T.E := by
    intro r' z
    ext v
    unfold FloerRealTransport.complexMap
    simp only [g.transport.map_diag, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    let Jv : T.E := (m.stage.path.J r').endo z ((m.stage.path.J r').endo z v)
    have hJ2 : Jv = -v := (m.stage.path.J r').sq z v
    change (1 / 2 : ℝ) • (v - Jv) = v
    rw [hJ2, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
    norm_num
  have hM_src_id : ∀ y, M_src s₀.1 y = ContinuousLinearMap.id ℝ T.E := by
    intro y
    dsimp only [M_src]
    have hunit : IsUnit (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y))) := by
      rw [hUeq a y, hUeq s₀ y]
      exact F.U.map_unit (y 1) _ _ (F.inDom i s₀ hlo₀ hhi₀ y)
    rw [g.transport.map_diag]
    have h1 : Ring.inverse (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
      change Ring.inverse (1 : T.E →L[ℝ] T.E) = 1; exact @Ring.inverse_one (T.E →L[ℝ] T.E) _
    rw [h1, ContinuousLinearMap.id_comp]
    exact Ring.mul_inverse_cancel _ hunit
  have hM_tgt_id : ∀ y, M_tgt s₀.1 y = ContinuousLinearMap.id ℝ T.E := by
    intro y
    dsimp only [M_tgt]
    have hunit : IsUnit (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y))) := by
      rw [hUeq a y, hUeq s₀ y]
      exact F.U.map_unit (y 1) _ _ (F.inDom i s₀ hlo₀ hhi₀ y)
    rw [hcomplex_diag]
    have h1 : Ring.inverse (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
      change Ring.inverse (1 : T.E →L[ℝ] T.E) = 1; exact @Ring.inverse_one (T.E →L[ℝ] T.E) _
    rw [h1, ContinuousLinearMap.id_comp]
    exact Ring.mul_inverse_cancel _ hunit
  have hM_src_end : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
      M_src s.1 y = ContinuousLinearMap.id ℝ T.E := by
    intro s y hy
    dsimp only [M_src]
    have hs_eq : U (s.1, y) = floerPoint m.stage.map y := (hUeq s y).trans (hfixed s y hy)
    have hs₀_eq : U (s₀.1, y) = floerPoint m.stage.map y := (hUeq s₀ y).trans (hfixed s₀ y hy)
    have ha_eq : U (a.1, y) = floerPoint m.stage.map y := (hUeq a y).trans (hfixed a y hy)
    rw [hs_eq, hs₀_eq, ha_eq, g.transport.map_diag, F.U.map_diag]
    have h1 : Ring.inverse (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
      change Ring.inverse (1 : T.E →L[ℝ] T.E) = 1; exact @Ring.inverse_one (T.E →L[ℝ] T.E) _
    rw [h1, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp]
  have hM_tgt_end : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
      M_tgt s.1 y = ContinuousLinearMap.id ℝ T.E := by
    intro s y hy
    dsimp only [M_tgt]
    have hs_eq : U (s.1, y) = floerPoint m.stage.map y := (hUeq s y).trans (hfixed s y hy)
    have hs₀_eq : U (s₀.1, y) = floerPoint m.stage.map y := (hUeq s₀ y).trans (hfixed s₀ y hy)
    have ha_eq : U (a.1, y) = floerPoint m.stage.map y := (hUeq a y).trans (hfixed a y hy)
    rw [hs_eq, hs₀_eq, ha_eq, hcomplex_diag, F.U.map_diag]
    have h1 : Ring.inverse (ContinuousLinearMap.id ℝ T.E) = ContinuousLinearMap.id ℝ T.E := by
      change Ring.inverse (1 : T.E →L[ℝ] T.E) = 1; exact @Ring.inverse_one (T.E →L[ℝ] T.E) _
    rw [h1, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp]
  -- Pick nested norm choice for `x₀.1.raw`
  obtain ⟨N⟩ := nestedNormChoice_nonempty x₀.1.raw endCut
  have hpath_eq : m.stage.path = x₀.1.raw.path := by
    change m.stage.path = (st s₀).path
    dsimp only [st]
    rw [M.stage_eq s₀]
  let hFU_cast : FloerLocalUnitaryTransport x₀.1.raw.path :=
    hpath_eq ▸ F.U
  have hFU_dm := cast_unitary_dom_map hpath_eq F.U
  have hInDom_x₀ : ∀ y : PlaneCoord, (y 1, U (a.1, y), U (s₀.1, y)) ∈ hFU_cast.dom := by
    intro y
    have h := F.inDom i s₀ hlo₀ hhi₀ y
    rw [← hUeq a y, ← hUeq s₀ y] at h
    exact hFU_dm.1.symm ▸ h
  have hlift_x₀ : ∀ y : PlaneCoord, x₀.1.raw.liftMap y = U (s₀.1, y) := by
    intro y
    change floerPoint (st s₀).map y = U (s₀.1, y)
    dsimp only [st]
    rw [M.stage_eq s₀]
    exact (hUeq s₀ y).symm
  -- Smoothness in charts of `M_src` and `M_tgt` on each patch `j : Fin N.c.m`
  have hM_src_smooth : ∀ j : Fin N.c.m, ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        ((N.c.patch j).frame : x₀.1.raw.target.E →L[ℝ] (Fin (N.c.patch j).dim → ℝ)).comp
          ((x₀.1.raw.target.toCoords (N.c.patch j).base (x₀.1.raw.liftMap p.2)).comp
            ((M_src p.1 p.2).comp
              ((x₀.1.raw.target.fromCoords (N.c.patch j).base (x₀.1.raw.liftMap p.2)).comp
                ((N.c.patch j).frame.symm : (Fin (N.c.patch j).dim → ℝ) →L[ℝ] x₀.1.raw.target.E))))) O := by
    intro j
    have hK_src : ∀ y ∈ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region,
        U (s₀.1, y) ∈ (extChartAt x₀.1.raw.target.I (N.c.patch j).base).source := by
      intro y hy
      have h := (N.c'.patch (Fin.cast N.m_eq.symm j)).inPatch hy
      rw [N.base_eq j] at h
      change x₀.1.raw.liftMap y ∈ (extChartAt x₀.1.raw.target.I (N.c.patch j).base).source at h
      rwa [hlift_x₀ y] at h
    have hres := smooth_M_src_patch (X := x₀.1.raw) g.transport hFU_cast U hUsmooth a.1 s₀.1
      hInDom_x₀ hlift_x₀ (N.c.patch j).base (N.c.patch j).dim (N.c.patch j).frame
      (closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) hK_src
    have hmap_eq : hFU_cast.map = F.U.map := hFU_dm.2
    simpa only [M_src, hmap_eq] using hres
  have hM_tgt_smooth : ∀ j : Fin N.c.m, ∃ O : Set (ℝ × PlaneCoord), IsOpen O ∧
      ({s₀.1} ×ˢ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord =>
        ((N.c.patch j).frame : x₀.1.raw.target.E →L[ℝ] (Fin (N.c.patch j).dim → ℝ)).comp
          ((x₀.1.raw.target.toCoords (N.c.patch j).base (x₀.1.raw.liftMap p.2)).comp
            ((M_tgt p.1 p.2).comp
              ((x₀.1.raw.target.fromCoords (N.c.patch j).base (x₀.1.raw.liftMap p.2)).comp
                ((N.c.patch j).frame.symm : (Fin (N.c.patch j).dim → ℝ) →L[ℝ] x₀.1.raw.target.E))))) O := by
    intro j
    have hK_src : ∀ y ∈ closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region,
        U (s₀.1, y) ∈ (extChartAt x₀.1.raw.target.I (N.c.patch j).base).source := by
      intro y hy
      have h := (N.c'.patch (Fin.cast N.m_eq.symm j)).inPatch hy
      rw [N.base_eq j] at h
      change x₀.1.raw.liftMap y ∈ (extChartAt x₀.1.raw.target.I (N.c.patch j).base).source at h
      rwa [hlift_x₀ y] at h
    have hres := smooth_M_tgt_patch (X := x₀.1.raw) g.transport hFU_cast U hUsmooth a.1 s₀.1
      hInDom_x₀ hlift_x₀ (N.c.patch j).base (N.c.patch j).dim (N.c.patch j).frame
      (closure (N.c'.patch (Fin.cast N.m_eq.symm j)).region) hK_src
    have hmap_eq : hFU_cast.map = F.U.map := hFU_dm.2
    simpa only [M_tgt, hpath_eq, hmap_eq] using hres
  -- Helper: relate `A_at s hsV ∘ (A_at s₀ hx₀V).symm` to `M_src s.1`
  have hTW_rep : ∀ (s : unitInterval) (hs : s ∈ I_i) (hsV : (st s).includeData ∈ V)
      (w : g.W) (ξ : FloerAlong x₀.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∃ ξ' : FloerAlong x₀.1.raw,
        g.toTrivialization.srcRef.rel (A_at s hsV ((A_at s₀ hx₀V).symm w)) ξ' ∧
        AEEqOnPlane ξ' (fun y => M_src s.1 y (ξ y)) := by
    intro s hs hsV w ξ hξ
    let w_m : m.W := (A_at s₀ hx₀V).symm w
    obtain ⟨ξ_m, hξ_m⟩ := m.src.isRealization.exists_rep w_m
    -- At `s₀`: both `fun y => F.σ s₀ y (ξ_m y)` and `ξ` represent `srcIso x₀ w` in `srcModel x₀`
    have hrep_s₀_1 : (g.toTrivialization.srcModel ⟨x₀, hx₀V⟩).rel
        (g.toTrivialization.srcIso ⟨x₀, hx₀V⟩ w) (fun y => F.σ s₀ y (ξ_m y)) := by
      have h1 := (hcmp s₀ hx₀V).choose_spec.choose_spec.1 (M.Φ s₀ w_m) _ (M.src_rep s₀ w_m ξ_m hξ_m)
      have h2 : g.toTrivialization.srcIso ⟨x₀, hx₀V⟩ w = (hcmp s₀ hx₀V).choose (M.Φ s₀ w_m) := by
        dsimp only [w_m, A_at]
        simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      rwa [h2]
    have hrep_s₀_2 : (g.toTrivialization.srcModel ⟨x₀, hx₀V⟩).rel
        (g.toTrivialization.srcIso ⟨x₀, hx₀V⟩ w) ξ := by
      have h1 := g.toTrivialization.src_rep ⟨x₀, hx₀V⟩ w ξ hξ
      have htr : floerTransportSection (g.toTrivialization.srcTransport ⟨x₀, hx₀V⟩) ξ = ξ := by
        funext y
        change g.toTrivialization.srcTransport ⟨x₀, hx₀V⟩ y (ξ y) = ξ y
        have h := g.srcTransport_eq ⟨x₀, hx₀V⟩ y (ξ y)
        change g.toTrivialization.srcTransport ⟨x₀, hx₀V⟩ y (ξ y) =
          g.transport.map _ _ (ξ y) at h
        rw [h, g.transport.map_diag, ContinuousLinearMap.id_apply]
      rwa [htr] at h1
    have hae_s₀ : AEEqOnPlane (fun y => F.σ s₀ y (ξ_m y)) ξ :=
      sourceModel_rel_ae_eq (g.toTrivialization.srcModel ⟨x₀, hx₀V⟩) hrep_s₀_1 hrep_s₀_2
    -- At `s`: pick representative `ξ'` of `A_at s hsV w_m` in `srcRef`
    obtain ⟨ξ', hξ'⟩ := g.toTrivialization.srcRef.isRealization.exists_rep (A_at s hsV w_m)
    have hrep_s_1 : (g.toTrivialization.srcModel ⟨(st s).includeData, hsV⟩).rel
        (g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩ (A_at s hsV w_m))
        (floerTransportSection (g.toTrivialization.srcTransport ⟨(st s).includeData, hsV⟩) ξ') :=
      g.toTrivialization.src_rep ⟨(st s).includeData, hsV⟩ (A_at s hsV w_m) ξ' hξ'
    have hrep_s_2 : (g.toTrivialization.srcModel ⟨(st s).includeData, hsV⟩).rel
        (g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩ (A_at s hsV w_m))
        (fun y => F.σ s y (ξ_m y)) := by
      have h1 := (hcmp s hsV).choose_spec.choose_spec.1 (M.Φ s w_m) _ (M.src_rep s w_m ξ_m hξ_m)
      have h2 : g.toTrivialization.srcIso ⟨(st s).includeData, hsV⟩ (A_at s hsV w_m) =
          (hcmp s hsV).choose (M.Φ s w_m) := by
        dsimp only [A_at]
        simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
      rwa [h2]
    have hae_s := sourceModel_rel_ae_eq (g.toTrivialization.srcModel ⟨(st s).includeData, hsV⟩)
      hrep_s_1 hrep_s_2
    refine ⟨ξ', hξ', ?_⟩
    filter_upwards [hae_s₀, hae_s] with y hy₀ hy
    have hσ_s : F.σ s y (ξ_m y) =
        F.U.map (y 1) (U (a.1, y)) (U (s.1, y))
          (Ring.inverse (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y))) (ξ y)) := by
      have h1 : F.σ s y (ξ_m y) =
          F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s) y) (F.σ a y (ξ_m y)) :=
        F.σ_step i s hs.1 hs.2 y (ξ_m y)
      have h2 : F.σ s₀ y (ξ_m y) =
          F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y) (F.σ a y (ξ_m y)) :=
        F.σ_step i s₀ hlo₀ hhi₀ y (ξ_m y)
      have hunit : IsUnit (F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y)) :=
        F.U.map_unit (y 1) _ _ (F.inDom i s₀ hlo₀ hhi₀ y)
      have h3 : F.σ a y (ξ_m y) =
          Ring.inverse (F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y)) (ξ y) := by
        rw [← hy₀, h2]
        have hinv := Ring.inverse_mul_cancel _ hunit
        exact (congrArg (fun L : T.E →L[ℝ] T.E => L (F.σ a y (ξ_m y))) hinv).symm
      rw [h1, h3, hUeq a y, hUeq s y, hUeq s₀ y]
    let tr : T.E ≃L[ℝ] T.E := g.toTrivialization.srcTransport ⟨(st s).includeData, hsV⟩ y
    have htr_eq : (tr : T.E →L[ℝ] T.E) = g.transport.map (U (s₀.1, y)) (U (s.1, y)) := by
      ext v
      have h := g.srcTransport_eq ⟨(st s).includeData, hsV⟩ y v
      change tr v = g.transport.map (floerPoint (st s₀).map y) (floerPoint (st s).map y) v at h
      dsimp only [st] at h
      exact h.trans (by rw [M.stage_eq s₀, M.stage_eq s, hUeq s₀ y, hUeq s y])
    have htr_symm : (tr.symm : T.E →L[ℝ] T.E) =
        Ring.inverse (g.transport.map (U (s₀.1, y)) (U (s.1, y))) := by
      rw [← htr_eq, ring_inverse_cle]
    have hξ'_eq : ξ' y = tr.symm (F.σ s y (ξ_m y)) := by
      have h1 : tr (ξ' y) = F.σ s y (ξ_m y) := hy
      rw [← h1, tr.symm_apply_apply]
    rw [hξ'_eq]
    change (tr.symm : T.E →L[ℝ] T.E) (F.σ s y (ξ_m y)) = M_src s.1 y (ξ y)
    rw [htr_symm, hσ_s]
    rfl
  -- Helper: relate `B_at s hsV ∘ (B_at s₀ hx₀V).symm` to `M_tgt s.1`
  have hTY_rep : ∀ (s : unitInterval) (hs : s ∈ I_i) (hsV : (st s).includeData ∈ V)
      (w : g.Y) (η : FloerForms x₀.1.raw), g.toTrivialization.tgtRef.rel w η →
      ∃ η' : FloerForms x₀.1.raw,
        g.toTrivialization.tgtRef.rel (B_at s hsV ((B_at s₀ hx₀V).symm w)) η' ∧
        AEEqOnPlane η' (fun y => (M_tgt s.1 y).comp (η y)) := by
    intro s hs hsV w η hη
    let w_m : m.Y := (B_at s₀ hx₀V).symm w
    obtain ⟨η_m, hη_m⟩ := m.tgt.isRealization.exists_rep w_m
    have hrep_s₀_1 : (g.toTrivialization.tgtModel ⟨x₀, hx₀V⟩).rel
        (g.toTrivialization.tgtIso ⟨x₀, hx₀V⟩ w)
        (fun y => (F.σ s₀ y : T.E →L[ℝ] T.E).comp (η_m y)) := by
      have h1 := (hcmp s₀ hx₀V).choose_spec.choose_spec.2.1 (M.Ψ s₀ w_m) _ (M.tgt_rep s₀ w_m η_m hη_m)
      have h2 : g.toTrivialization.tgtIso ⟨x₀, hx₀V⟩ w =
          (hcmp s₀ hx₀V).choose_spec.choose (M.Ψ s₀ w_m) := by
        dsimp only [w_m, B_at]
        simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      rwa [h2]
    have hrep_s₀_2 : (g.toTrivialization.tgtModel ⟨x₀, hx₀V⟩).rel
        (g.toTrivialization.tgtIso ⟨x₀, hx₀V⟩ w) η := by
      have h1 := g.toTrivialization.tgt_rep ⟨x₀, hx₀V⟩ w η hη
      have htr : floerTransportForm (g.toTrivialization.tgtTransport ⟨x₀, hx₀V⟩) η = η := by
        funext y
        ext v
        change g.toTrivialization.tgtTransport ⟨x₀, hx₀V⟩ y (η y v) = η y v
        have h := g.tgtTransport_eq ⟨x₀, hx₀V⟩ y (η y v)
        change g.toTrivialization.tgtTransport ⟨x₀, hx₀V⟩ y (η y v) =
          g.transport.complexMap ((st s₀).path.J (y 1)) ((st s₀).path.J (y 1))
            (floerPoint (st s₀).map y) (floerPoint (st s₀).map y) (η y v) at h
        dsimp only [st] at h
        rw [M.stage_eq s₀] at h
        rw [h, hcomplex_diag, ContinuousLinearMap.id_apply]
      rwa [htr] at h1
    have hae_s₀ : AEEqOnPlane (fun y => (F.σ s₀ y : T.E →L[ℝ] T.E).comp (η_m y)) η :=
      targetModel_rel_ae_eq (g.toTrivialization.tgtModel ⟨x₀, hx₀V⟩) hrep_s₀_1 hrep_s₀_2
    obtain ⟨η', hη'⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep (B_at s hsV w_m)
    have hrep_s_1 : (g.toTrivialization.tgtModel ⟨(st s).includeData, hsV⟩).rel
        (g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩ (B_at s hsV w_m))
        (floerTransportForm (g.toTrivialization.tgtTransport ⟨(st s).includeData, hsV⟩) η') :=
      g.toTrivialization.tgt_rep ⟨(st s).includeData, hsV⟩ (B_at s hsV w_m) η' hη'
    have hrep_s_2 : (g.toTrivialization.tgtModel ⟨(st s).includeData, hsV⟩).rel
        (g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩ (B_at s hsV w_m))
        (fun y => (F.σ s y : T.E →L[ℝ] T.E).comp (η_m y)) := by
      have h1 := (hcmp s hsV).choose_spec.choose_spec.2.1 (M.Ψ s w_m) _ (M.tgt_rep s w_m η_m hη_m)
      have h2 : g.toTrivialization.tgtIso ⟨(st s).includeData, hsV⟩ (B_at s hsV w_m) =
          (hcmp s hsV).choose_spec.choose (M.Ψ s w_m) := by
        dsimp only [B_at]
        simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
      rwa [h2]
    have hae_s := targetModel_rel_ae_eq (g.toTrivialization.tgtModel ⟨(st s).includeData, hsV⟩)
      hrep_s_1 hrep_s_2
    refine ⟨η', hη', ?_⟩
    filter_upwards [hae_s₀, hae_s] with y hy₀ hy
    ext v
    have hσ_s : F.σ s y (η_m y v) =
        F.U.map (y 1) (U (a.1, y)) (U (s.1, y))
          (Ring.inverse (F.U.map (y 1) (U (a.1, y)) (U (s₀.1, y))) (η y v)) := by
      have h1 : F.σ s y (η_m y v) =
          F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s) y) (F.σ a y (η_m y v)) :=
        F.σ_step i s hs.1 hs.2 y (η_m y v)
      have h2 : F.σ s₀ y (η_m y v) =
          F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y) (F.σ a y (η_m y v)) :=
        F.σ_step i s₀ hlo₀ hhi₀ y (η_m y v)
      have hunit : IsUnit (F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y)) :=
        F.U.map_unit (y 1) _ _ (F.inDom i s₀ hlo₀ hhi₀ y)
      have h3 : F.σ a y (η_m y v) =
          Ring.inverse (F.U.map (y 1) (floerPoint (u a) y) (floerPoint (u s₀) y)) (η y v) := by
        have hv₀ : F.σ s₀ y (η_m y v) = η y v := congrArg (fun L => L v) hy₀
        rw [← hv₀, h2]
        have hinv := Ring.inverse_mul_cancel _ hunit
        exact (congrArg (fun L : T.E →L[ℝ] T.E => L (F.σ a y (η_m y v))) hinv).symm
      rw [h1, h3, hUeq a y, hUeq s y, hUeq s₀ y]
    let tr : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport ⟨(st s).includeData, hsV⟩ y
    have htr_eq : (tr : T.E →L[ℝ] T.E) =
        g.transport.complexMap (m.stage.path.J (y 1)) (m.stage.path.J (y 1))
          (U (s₀.1, y)) (U (s.1, y)) := by
      ext z
      have h := g.tgtTransport_eq ⟨(st s).includeData, hsV⟩ y z
      change tr z = g.transport.complexMap ((st s₀).path.J (y 1)) ((st s).path.J (y 1))
          (floerPoint (st s₀).map y) (floerPoint (st s).map y) z at h
      dsimp only [st] at h
      exact h.trans (by rw [M.stage_eq s₀, M.stage_eq s, hUeq s₀ y, hUeq s y])
    have htr_symm : (tr.symm : T.E →L[ℝ] T.E) =
        Ring.inverse (g.transport.complexMap (m.stage.path.J (y 1)) (m.stage.path.J (y 1))
          (U (s₀.1, y)) (U (s.1, y))) := by
      rw [← htr_eq, ring_inverse_cle]
    have hη'_eq : η' y v = tr.symm (F.σ s y (η_m y v)) := by
      have h1 : tr (η' y v) = F.σ s y (η_m y v) := congrArg (fun L => L v) hy
      rw [← h1, tr.symm_apply_apply]
    rw [hη'_eq]
    change (tr.symm : T.E →L[ℝ] T.E) (F.σ s y (η_m y v)) = M_tgt s.1 y (η y v)
    rw [htr_symm, hσ_s]
    rfl
  -- Define totalized maps on `unitInterval` (agreeing with `A_at, B_at, pull` on `preV`)
  let T_W : unitInterval → (g.W →L[ℝ] g.W) := fun s =>
    if hsV : (st s).includeData ∈ V then
      ((A_at s hsV : m.W →L[ℝ] g.W).comp ((A_at s₀ hx₀V).symm : g.W →L[ℝ] m.W))
    else ContinuousLinearMap.id ℝ g.W
  let T_Y : unitInterval → (g.Y →L[ℝ] g.Y) := fun s =>
    if hsV : (st s).includeData ∈ V then
      ((B_at s hsV : m.Y →L[ℝ] g.Y).comp ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y))
    else ContinuousLinearMap.id ℝ g.Y
  let Q : unitInterval → (g.W →L[ℝ] g.Y) := fun s =>
    if hsV : (st s).includeData ∈ V then
      g.toTrivialization.pull td.D ⟨(st s).includeData, hsV⟩
    else 0
  have h4k : 4 ≤ x₀.1.raw.k := by
    have h : 6 ≤ x₀.1.raw.k := m.stage.small.1; omega
  have h4k' : 4 ≤ x₀.1.raw.k - 1 := by
    have h : 6 ≤ x₀.1.raw.k := m.stage.small.1; omega
  have hTW_tendsto : Tendsto T_W (𝓝[I_i] s₀) (𝓝 (ContinuousLinearMap.id ℝ g.W)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ_s, hδ_s, hbound⟩ := source_multiplier_opNorm_small N g.toTrivialization.srcRef h4k
      M_src hM_src_id hM_src_end hM_src_smooth (half_pos hε)
    have hball : ∀ᶠ s in 𝓝[I_i] s₀, |s.1 - s₀.1| < δ_s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ_s)
    have hpreV : ∀ᶠ s in 𝓝[I_i] s₀, (st s).includeData ∈ V :=
      nhdsWithin_le_nhds (hpreV_open.mem_nhds hs₀_preV)
    filter_upwards [self_mem_nhdsWithin, hball, hpreV] with s hsI hs_dist hsV
    rw [dist_eq_norm]
    have hTW_eq : T_W s = ((A_at s hsV : m.W →L[ℝ] g.W).comp ((A_at s₀ hx₀V).symm : g.W →L[ℝ] m.W)) :=
      dif_pos hsV
    rw [hTW_eq]
    exact lt_of_le_of_lt (hbound s hs_dist _ (hTW_rep s hsI hsV)) (half_lt_self hε)
  have hTY_tendsto : Tendsto T_Y (𝓝[I_i] s₀) (𝓝 (ContinuousLinearMap.id ℝ g.Y)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ_s, hδ_s, hbound⟩ := target_multiplier_opNorm_small N g.toTrivialization.tgtRef h4k'
      M_tgt hM_tgt_id hM_tgt_end hM_tgt_smooth (half_pos hε)
    have hball : ∀ᶠ s in 𝓝[I_i] s₀, |s.1 - s₀.1| < δ_s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ_s)
    have hpreV : ∀ᶠ s in 𝓝[I_i] s₀, (st s).includeData ∈ V :=
      nhdsWithin_le_nhds (hpreV_open.mem_nhds hs₀_preV)
    filter_upwards [self_mem_nhdsWithin, hball, hpreV] with s hsI hs_dist hsV
    rw [dist_eq_norm]
    have hTY_eq : T_Y s = ((B_at s hsV : m.Y →L[ℝ] g.Y).comp ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y)) :=
      dif_pos hsV
    rw [hTY_eq]
    exact lt_of_le_of_lt (hbound s hs_dist _ (hTY_rep s hsI hsV)) (half_lt_self hε)
  have hQ_tendsto : Tendsto Q (𝓝[I_i] s₀)
      (𝓝 (g.toTrivialization.pull td.D ⟨x₀, hx₀V⟩)) := by
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    have hsub_cont : Continuous (fun s : ((fun s => (st s).includeData) ⁻¹' V) =>
        g.toTrivialization.pull td.D ⟨(st s.1).includeData, s.2⟩) :=
      td.pull_cont.comp (Continuous.subtype_mk (hinc_cont.comp continuous_subtype_val) _)
    have h1 := hsub_cont.continuousAt (x := ⟨s₀, hs₀_preV⟩)
    rw [ContinuousAt, nhds_subtype_eq_comap] at h1
    have h2 : Tendsto Q (𝓝 s₀) (𝓝 (g.toTrivialization.pull td.D ⟨x₀, hx₀V⟩)) := by
      rw [Filter.tendsto_iff_eventually]
      intro P_ev hP_ev
      have h3 := (Filter.tendsto_iff_eventually.1 h1) hP_ev
      rw [Filter.eventually_comap] at h3
      filter_upwards [h3, hpreV_open.mem_nhds hs₀_preV] with s hs1 hs2
      have h4 := hs1 ⟨s, hs2⟩ rfl
      change (st s).includeData ∈ V at hs2
      simpa only [Q, dif_pos hs2] using h4
    exact h2.mono_left nhdsWithin_le_nhds
  have hA_tendsto : Tendsto (fun s => (T_W s).comp (A_at s₀ hx₀V : m.W →L[ℝ] g.W))
      (𝓝[I_i] s₀) (𝓝 (A_at s₀ hx₀V : m.W →L[ℝ] g.W)) := by
    simpa only [ContinuousLinearMap.id_comp] using
      tendsto_clm_comp hTW_tendsto tendsto_const_nhds
  have hBinv_tendsto : Tendsto
      (fun s => ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y).comp (Ring.inverse (T_Y s)))
      (𝓝[I_i] s₀) (𝓝 ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y)) := by
    simpa only [ContinuousLinearMap.comp_id] using
      tendsto_clm_comp tendsto_const_nhds (tendsto_clm_ring_inverse hTY_tendsto)
  have hcomb : Tendsto
      (fun s => (((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y).comp (Ring.inverse (T_Y s))).comp
        ((Q s).comp ((T_W s).comp (A_at s₀ hx₀V : m.W →L[ℝ] g.W))))
      (𝓝[I_i] s₀)
      (𝓝 (((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y).comp
        ((g.toTrivialization.pull td.D ⟨x₀, hx₀V⟩).comp (A_at s₀ hx₀V : m.W →L[ℝ] g.W)))) :=
    tendsto_clm_comp hBinv_tendsto (tendsto_clm_comp hQ_tendsto hA_tendsto)
  rw [← hP_factor s₀ hx₀V] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hpreV_open.mem_nhds hs₀_preV)] with s hsV
  change (st s).includeData ∈ V at hsV
  change _ = P s
  rw [hP_factor s hsV]
  have h1 : (T_W s).comp (A_at s₀ hx₀V : m.W →L[ℝ] g.W) = (A_at s hsV : m.W →L[ℝ] g.W) := by
    dsimp only [T_W]; rw [dif_pos hsV]
    ext w; simp
  have h2 : ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y).comp (Ring.inverse (T_Y s)) =
      ((B_at s hsV).symm : g.Y →L[ℝ] m.Y) := by
    dsimp only [T_Y]; rw [dif_pos hsV]
    have hTY_cle : ((B_at s hsV : m.Y →L[ℝ] g.Y).comp ((B_at s₀ hx₀V).symm : g.Y →L[ℝ] m.Y)) =
        (((B_at s₀ hx₀V).symm.trans (B_at s hsV)) : g.Y →L[ℝ] g.Y) := rfl
    rw [hTY_cle, ring_inverse_cle]
    ext y
    simp
  have h3 : Q s = g.toTrivialization.pull td.D ⟨(st s).includeData, hsV⟩ := dif_pos hsV
  rw [h1, h2, h3]

private theorem continuous_op_of_subintervals {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {endCut : ℝ}
    {u : unitInterval → FloerCylinderMap T p q}
    (hu : FloerSmoothEndFixedMapLoop m endCut u)
    (F : FloerPiecewiseUnitaryTransport m endCut u)
    (M : UnitaryLoopModels m F) :
    Continuous (fun s => conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm) := by
  let P : unitInterval → (m.W →L[ℝ] m.Y) :=
    fun s => conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm
  rw [continuous_iff_isClosed]
  intro C hC
  have hcov : P ⁻¹' C = ⋃ i : Fin F.N, (Icc (F.pts i.castSucc) (F.pts i.succ) ∩ P ⁻¹' C) := by
    ext s
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hsC
      obtain ⟨i, hlo, hhi⟩ := exists_subinterval F.hN F.pts F.pts_zero F.pts_last F.pts_mono s
      exact ⟨i, ⟨hlo, hhi⟩, hsC⟩
    · rintro ⟨_, _, hsC⟩
      exact hsC
  rw [hcov]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hcont := continuousOn_op_subinterval m hu F M i
  have hpre : IsClosed {s : Icc (F.pts i.castSucc) (F.pts i.succ) | P s.1 ∈ C} :=
    hC.preimage hcont.restrict
  have himg : Subtype.val '' {s : Icc (F.pts i.castSucc) (F.pts i.succ) | P s.1 ∈ C} =
      Icc (F.pts i.castSucc) (F.pts i.succ) ∩ P ⁻¹' C := by
    ext s
    simp only [mem_image, mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨a, ha⟩, haC, rfl⟩; exact ⟨ha, haC⟩
    · rintro ⟨ha, haC⟩; exact ⟨⟨s, ha⟩, haC, rfl⟩
  rw [← himg]
  exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hpre

/-! ### 5. Main theorem: `FloerUnitaryLoopFromPiecewiseField` -/

/-- Main target theorem for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_FAMILY`. -/
theorem proved : FloerUnitaryLoopFromPiecewiseField := by
  intro T p q k δ m hm endCut u hu F
  let M := buildUnitaryLoopModels m hu F
  let P : unitInterval → (m.W →L[ℝ] m.Y) :=
    fun s => conjugated (M.op s) (M.Φ s).symm (M.Ψ s).symm
  have hP_cont : Continuous P := continuous_op_of_subintervals m hu F M
  have hdata0 : (M.stage 0).includeData.1 = m.stage.includeData.1 :=
    includeData_eq_of_eq (M.stage 0) m.stage (by rw [M.stage_eq 0])
      (by rw [M.stage_eq 0]; exact hu.1)
  have hsrc_zero : ∀ (w : m.W) (ξ : PlaneCoord → T.E),
      (M.src 0).rel (M.Φ 0 w) ξ → m.src.rel w ξ := by
    intro w ξ hξ
    have h4k : 4 ≤ m.stage.includeData.1.raw.k := by
      have h : 6 ≤ m.stage.includeData.1.raw.k := m.stage.small.1; omega
    have hmem0 : ξ ∈ (M.src 0).choice.sourceCarrier := (M.src 0).isRealization.rep_mem _ ξ hξ
    have hmem_m : ξ ∈ m.src.choice.sourceCarrier := by
      have hcast := source_rel_cast hdata0 HEq.rfl hξ
      have hmem1 : ξ ∈ alongSet m.stage.includeData.1 (hdata0 ▸ M.src 0).choice
          m.stage.includeData.1.raw.k :=
        (hdata0 ▸ M.src 0).isRealization.rep_mem _ ξ hcast
      exact alongSet_change (x := m.stage.includeData.1) (hdata0 ▸ M.src 0).choice
        m.src.choice m.stage.includeData.1.raw.k h4k le_rfl hmem1
    obtain ⟨w', hw'⟩ := m.src.isRealization.surj ξ hmem_m
    have hrel' : (M.src 0).rel (M.Φ 0 w') ξ := by
      have h := M.src_rep 0 w' ξ hw'
      have heq : (fun y => F.σ 0 y (ξ y)) = ξ := funext fun y => by rw [F.σ_zero y]; rfl
      rwa [heq] at h
    have hweq : w' = w := (M.Φ 0).injective ((M.src 0).rel_injective hrel' hξ)
    rwa [← hweq]
  have htgt_zero : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      (M.tgt 0).rel (M.Ψ 0 w) η → m.tgt.rel w η := by
    intro w η hη
    have h4k' : 4 ≤ m.stage.includeData.1.raw.k - 1 := by
      have h : 6 ≤ m.stage.includeData.1.raw.k := m.stage.small.1; omega
    have hcast := target_rel_cast hdata0 HEq.rfl hη
    have hmem1 : η ∈ (hdata0 ▸ M.tgt 0).choice.targetCarrier :=
      (hdata0 ▸ M.tgt 0).isRealization.rep_mem _ η hcast
    have hmem_m : η ∈ m.tgt.choice.targetCarrier := by
      refine ⟨hmem1.1, hmem1.2.1, fun d => ?_⟩
      have hper_d : IsPeriodicAE (fun y => η y (planeDir d)) :=
        hmem1.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy
      have hsub := alongSet_change (x := m.stage.includeData.1) (hdata0 ▸ M.tgt 0).choice
        m.tgt.choice (m.stage.includeData.1.raw.k - 1) h4k' (Nat.sub_le _ _) ⟨hper_d, hmem1.2.2 d⟩
      exact hsub.2
    obtain ⟨w', hw'⟩ := m.tgt.isRealization.surj η hmem_m
    have hrel' : (M.tgt 0).rel (M.Ψ 0 w') η := by
      have h := M.tgt_rep 0 w' η hw'
      have heq : (fun y => (F.σ 0 y : T.E →L[ℝ] T.E).comp (η y)) = η :=
        funext fun y => ContinuousLinearMap.ext fun v => by rw [F.σ_zero y]; rfl
      rwa [heq] at h
    have hweq : w' = w := (M.Ψ 0).injective ((M.tgt 0).rel_injective hrel' hη)
    rwa [← hweq]
  let conj0 : Conjugation m.op (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y) :=
    mkConjugation m.op (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm
  let conj1 : Conjugation m.op M.gaugeW M.gaugeY :=
    mkConjugation m.op M.gaugeW M.gaugeY m.fredholm
  let path : Path
      (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y),
        conj0.fredholm⟩ : FamilyDet.Locus m.W m.Y)
      (⟨conjugated m.op M.gaugeW M.gaugeY, conj1.fredholm⟩ : FamilyDet.Locus m.W m.Y) :=
    { toFun := fun s => ⟨P s, fredholmCondition_conj (M.Φ s) (M.Ψ s) (M.op s) (M.fred s)⟩
      continuous_toFun := hP_cont.subtype_mk _
      source' := Subtype.ext M.op_zero
      target' := Subtype.ext M.op_one }
  let fam : FloerDataFamily m m m.W m.Y
      (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y)
      M.gaugeW M.gaugeY (fun s => (path s).val) :=
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := m.R
      stage := M.stage
      path_zero := by rw [M.stage_eq 0]
      map_zero := by rw [M.stage_eq 0]; exact hu.1
      path_one := by rw [M.stage_eq 1]
      map_one := by rw [M.stage_eq 1]; exact hu.2.1
      minWeight := δ
      minWeight_pos := m.stage.small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI := FloerStage.standard T p q k δ m.R
        letI := tau T p q k δ
        exact continuous_induced_dom.comp M.cont_stage
      Ws := M.Ws
      normedWs := M.normedWs
      spaceWs := M.spaceWs
      Ys := M.Ys
      normedYs := M.normedYs
      spaceYs := M.spaceYs
      src := M.src
      tgt := M.tgt
      op := M.op
      models := M.models
      Φ := M.Φ
      Ψ := M.Ψ
      srcTransport := F.σ
      tgtTransport := F.σ
      srcTransport_zero := F.σ_zero
      tgtTransport_zero := F.σ_zero
      continuous_srcTransport := by
        have heq : (fun t => (M.stage t).map) = u := funext fun t => by rw [M.stage_eq t]
        rw [heq]; exact F.σ_continuous
      continuous_tgtTransport := by
        have heq : (fun t => (M.stage t).map) = u := funext fun t => by rw [M.stage_eq t]
        rw [heq]; exact F.σ_continuous
      src_rep := fun t w ξ hξ => M.src_rep t w ξ (hsrc_zero w ξ hξ)
      tgt_rep := fun t w η hη => M.tgt_rep t w η (htgt_zero w η hη)
      entry_rep := fun w ξ hξ => by
        have h := M.src_rep 0 w ξ hξ
        have heq : (fun y => F.σ 0 y (ξ y)) = ξ := funext fun y => by rw [F.σ_zero y]; rfl
        rwa [heq] at h
      exit_rep := fun w η hη => by
        have h := M.tgt_rep 0 w η hη
        have heq : (fun y => (F.σ 0 y : T.E →L[ℝ] T.E).comp (η y)) = η :=
          funext fun y => ContinuousLinearMap.ext fun v => by rw [F.σ_zero y]; rfl
        rwa [heq] at h
      entry_rep' := M.entry_rep'
      exit_rep' := M.exit_rep'
      path_eq := fun _ => rfl }
  refine ⟨
    { smooth_map := hm
      gaugeW := M.gaugeW
      gaugeY := M.gaugeY
      conj0 := conj0
      conj1 := conj1
      path := path
      family := fam
      weight_const := fun _ => rfl
      endCut := endCut
      map_smooth := fun s => by
        change FloerMapSmoothEndConstant (M.stage s).map
        rw [M.stage_eq s]
        exact map_smooth_of_loop hm hu s
      end_fixed := fun s y hy => by
        change (M.stage s).path.H (y 1) = m.stage.path.H (y 1) ∧
          (M.stage s).path.J (y 1) = m.stage.path.J (y 1) ∧
          floerPoint (M.stage s).map y = floerPoint m.stage.map y
        rw [M.stage_eq s]
        exact ⟨rfl, rfl, hu.2.2.2.2 s y hy⟩
      transport_eq := fun _ _ => rfl
      transport_periodic := F.σ_periodic
      transport_smooth_in_y := fun s x₁ x₂ => by
        have heq : (M.stage s).map = u s := by rw [M.stage_eq s]
        change ContDiffOn ℝ ∞ (fun y => floerFibreCoord x₁ x₂ (floerPoint m.stage.map y)
          (floerPoint (M.stage s).map y) (F.σ s y : T.E →L[ℝ] T.E))
          {y | floerPoint m.stage.map y ∈ (extChartAt T.I x₁).source ∧
            floerPoint (M.stage s).map y ∈ (extChartAt T.I x₂).source}
        rw [heq]
        exact F.σ_smooth_in_y s x₁ x₂
      transport_complex := fun s y v => by
        change F.σ s y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
          ((M.stage s).path.J (y 1)).endo (floerPoint (M.stage s).map y) (F.σ s y v)
        rw [M.stage_eq s]
        exact F.σ_complex s y v
      transport_symp := fun s y v w => by
        change T.σ.omega (floerPoint (M.stage s).map y) (F.σ s y v) (F.σ s y w) =
          T.σ.omega (floerPoint m.stage.map y) v w
        rw [M.stage_eq s]
        exact F.σ_symp s y v w
      transport_end_id := F.σ_end_id },
    fun s => by
      change (M.stage s).path = m.stage.path ∧ (M.stage s).map = u s
      rw [M.stage_eq s]
      exact ⟨rfl, rfl⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family

end
