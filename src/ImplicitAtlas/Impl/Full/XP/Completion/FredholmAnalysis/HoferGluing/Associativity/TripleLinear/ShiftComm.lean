import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm

/-!
# Shift-cutoff transfer on Sobolev carriers and `FloerWeakEquation` commutator

Given `FloerOperatorDatum` instances `x_a, x_b` over the same `FloerTarget` with equal `(k, δ)`,
a shift `c₀ : ℝ`, and a smooth axial profile `ψ : ℝ → ℝ` with `tsupport ψ ⊆ I_s` where `x_b`
agrees with `x_a` shifted by `c₀`:
1. Defines `commForm X ψ ξ` (the `(0, 1)`-form commutator `[D, ψ](ξ)`).
2. Proves pointwise `(H, J, u)` agreement on each of the three pieces of a `TripleGluingFamily`.
3. Proves `IsLocalSobolev`, `IsFloerTail`, `sourceCarrier`, and `targetCarrier` membership for
   shifted cutoffs and `commForm`.
4. Proves the exact weak-equation commutator identity `floerWeakEquation_shiftCutoff`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
  ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (inward tube_local sourceSpace_sub targetSpace_sub alongSet_change four_le_order four_le_pred_order
    tail_glue)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDeriv_comp_add_right isFloerTail_shift isChartSobolevVec_smul_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (connection_unique gAt gAt_symm gAt_pos metricAt_eq fromCoords_toCoords toCoords_fromCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

section CommFormDef

/-- Pointwise `(0, 1)`-form commutator `[D, ψ](ξ)` for an axial smooth cutoff `ψ : ℝ → ℝ`:
`v ↦ (deriv ψ (y 1) / 2) • (v 1 • ξ y - v 0 • J(y 1)(u y)(ξ y))`. -/
def commForm (X : FloerCylinderInput) (ψ : ℝ → ℝ) (ξ : FloerAlong X) : FloerForms X :=
  fun y =>
    let v0 : X.target.E := ξ y
    let v1 : X.target.E := (X.path.J (y 1)).endo (X.liftMap y) (ξ y)
    let p1 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let p0 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    (deriv ψ (y 1) / 2) • (p1.smulRight v0 - p0.smulRight v1)

theorem commForm_apply_dir1 (X : FloerCylinderInput) (ψ : ℝ → ℝ) (ξ : FloerAlong X)
    (y : PlaneCoord) :
    commForm X ψ ξ y (planeDir 1) = (deriv ψ (y 1) / 2) • ξ y := by
  have h1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 1) = 1 := by
    simp [planeDir]
  have h0 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 1) = 0 := by
    simp [planeDir]
  simp only [commForm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, h1, h0, one_smul, zero_smul, sub_zero]

theorem commForm_apply_dir0 (X : FloerCylinderInput) (ψ : ℝ → ℝ) (ξ : FloerAlong X)
    (y : PlaneCoord) :
    commForm X ψ ξ y (planeDir 0) =
      -(deriv ψ (y 1) / 2) • ((X.path.J (y 1)).endo (X.liftMap y) (ξ y)) := by
  have h1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 0) = 0 := by
    simp [planeDir]
  have h0 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 0) = 1 := by
    simp [planeDir]
  simp only [commForm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, h1, h0, one_smul, zero_smul, zero_sub,
    smul_neg, neg_smul]

theorem commForm_antiLinear (X : FloerCylinderInput) (ψ : ℝ → ℝ) (ξ : FloerAlong X) :
    AntiLinearForm X (commForm X ψ ξ) := by
  refine Eventually.of_forall fun y v => ?_
  have hr0 : (planeRot v) 0 = v 1 := by simp [planeRot, planeDir]
  have hr1 : (planeRot v) 1 = -(v 0) := by simp [planeRot, planeDir]
  have hp0 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeRot v) = v 1 := hr0
  have hp1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeRot v) = -(v 0) := hr1
  have hv0 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) v = v 0 := rfl
  have hv1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) v = v 1 := rfl
  simp only [commForm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, hp0, hp1, hv0, hv1, _root_.map_smul, map_sub,
    (X.path.J (y 1)).sq, neg_smul, smul_neg]
  module

theorem commForm_periodic (X : FloerCylinderInput) (ψ : ℝ → ℝ) {ξ : FloerAlong X}
    (hper : IsPeriodicAE ξ) : IsPeriodicAE (commForm X ψ ξ) := by
  filter_upwards [hper] with y hy
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have hu : X.liftMap (y + planeDir 0) = X.liftMap y := by
    change X.map.u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
      X.map.u ((y 0 : FloerTime), y 1)
    have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
      have he : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
      rw [he, QuotientAddGroup.eq]
      refine ⟨-1, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_one_mul]; ring
    rw [h0, h1]
  ext v
  have hJ : ((X.path.J (y 1)).endo (X.liftMap (y + planeDir 0)) (ξ y) : X.target.E) =
      ((X.path.J (y 1)).endo (X.liftMap y) (ξ y) : X.target.E) := by
    have key : ∀ m₁ m₂ : X.target.M, m₁ = m₂ →
        ((X.path.J (y 1)).endo m₁ (ξ y) : X.target.E) =
        ((X.path.J (y 1)).endo m₂ (ξ y) : X.target.E) := by
      rintro _ _ rfl; rfl
    exact key _ _ hu
  simp only [commForm, h1, hy, hJ]

end CommFormDef

section TripleAgreement

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
  (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

private theorem endConst_u_pos {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ}
    {R₀ : ℕ} (hS : IsSmoothEndConstantAt m R₀) (t : FloerTime) {x : ℝ} (hx : (R₀ : ℝ) ≤ x) :
    m.stage.map.u (t, x) = p'.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h := hS.2 !₂[t₀, x] (by
      change (R₀ : ℝ) ≤ |x|
      rw [abs_of_nonneg (le_trans (Nat.cast_nonneg _) hx)]; exact hx)
    have h0 : (!₂[t₀, x] : PlaneCoord) 0 = t₀ := rfl
    have h1 : (!₂[t₀, x] : PlaneCoord) 1 = x := rfl
    rw [h0, h1, if_pos (le_trans (Nat.cast_nonneg _) hx)] at h
    exact h

private theorem endConst_u_neg {p' q' : FloerEnd T} {m : FloerModelledDatum T p' q' k δ}
    {R₀ : ℕ} (hS : IsSmoothEndConstantAt m R₀) (t : FloerTime) {x : ℝ} (hx : x ≤ -(R₀ : ℝ))
    (hneg : x < 0) :
    m.stage.map.u (t, x) = q'.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h := hS.2 !₂[t₀, x] (by
      change (R₀ : ℝ) ≤ |x|
      rw [abs_of_neg hneg]; linarith)
    have h0 : (!₂[t₀, x] : PlaneCoord) 0 = t₀ := rfl
    have h1 : (!₂[t₀, x] : PlaneCoord) 1 = x := rfl
    rw [h0, h1, if_neg (not_le.mpr hneg)] at h
    exact h

/-- Piece 1 agreement: on `x ≥ c₂ + R₀ + 1`, `F.family.stage τ` agrees with `D.m₁` shifted by `c₁`. -/
theorem triple_agrees_piece1 (τ : Interval)
    (hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).1 - (F.c τ).2.1)
    (hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).2.1 - (F.c τ).2.2) :
    ∀ x : ℝ, (F.c τ).2.1 + (D.R₀ : ℝ) + 1 ≤ x →
      (F.family.stage τ).path.H x = D.m₁.stage.path.H (x - (F.c τ).1) ∧
      (F.family.stage τ).path.J x = D.m₁.stage.path.J (x - (F.c τ).1) ∧
      ∀ t : FloerTime, (F.family.stage τ).map.u (t, x) = D.m₁.stage.map.u (t, x - (F.c τ).1) := by
  let c := F.c τ
  let mid₁₂ := (c.1 + c.2.1) / 2
  let mid₂₃ := (c.2.1 + c.2.2) / 2
  have htrip := F.stage_triple τ
  dsimp only [IsTripleGluedPair] at htrip
  intro x hx
  by_cases hge : mid₁₂ ≤ x
  · exact ⟨(htrip.1 x hge).1, (htrip.1 x hge).2, fun t => htrip.2.2.2.1 t x hge⟩
  · have hle : x ≤ mid₁₂ := le_of_not_ge hge
    have hge₂₃ : mid₂₃ ≤ x := by dsimp only [mid₂₃]; linarith
    have h1_neg : x - c.1 ≤ -(D.R₀ : ℝ) := by dsimp only [mid₁₂] at hle; linarith
    have h1_lt0 : x - c.1 < 0 := by dsimp only [mid₁₂] at hle; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h2_pos : (D.R₀ : ℝ) ≤ x - c.2.1 := by linarith
    have h1R : x - c.1 ≤ -(D.m₁.R : ℝ) := h1_neg.trans (by
      have : (D.m₁.R : ℝ) ≤ (D.R₀ : ℝ) := by exact_mod_cast D.hR₁
      linarith)
    have h2R : (D.m₂.R : ℝ) ≤ x - c.2.1 := (by exact_mod_cast D.hR₂ : (D.m₂.R : ℝ) ≤ D.R₀).trans h2_pos
    have hH2 := (htrip.2.1 x hge₂₃ hle).1
    have hJ2 := (htrip.2.1 x hge₂₃ hle).2
    have hR1 := D.m₁.stage.left (x - c.1) h1R
    have hR2 := D.m₂.stage.right (x - c.2.1) h2R
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [hH2, hR2.1, hR1.1]
    · rw [hJ2, hR2.2, hR1.2, D.h₁₂]
    · rw [htrip.2.2.2.2.1 t x hge₂₃ hle, endConst_u_pos D.hSmooth₂ t h2_pos,
        endConst_u_neg D.hSmooth₁ t h1_neg h1_lt0]

/-- Piece 2 agreement: on `c₃ + R₀ + 1 ≤ x ≤ c₁ - R₀ - 1`, `F.family.stage τ` agrees with `D.m₂`
shifted by `c₂`. -/
theorem triple_agrees_piece2 (τ : Interval)
    (hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).1 - (F.c τ).2.1)
    (hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).2.1 - (F.c τ).2.2) :
    ∀ x : ℝ, (F.c τ).2.2 + (D.R₀ : ℝ) + 1 ≤ x → x ≤ (F.c τ).1 - (D.R₀ : ℝ) - 1 →
      (F.family.stage τ).path.H x = D.m₂.stage.path.H (x - (F.c τ).2.1) ∧
      (F.family.stage τ).path.J x = D.m₂.stage.path.J (x - (F.c τ).2.1) ∧
      ∀ t : FloerTime, (F.family.stage τ).map.u (t, x) = D.m₂.stage.map.u (t, x - (F.c τ).2.1) := by
  let c := F.c τ
  let mid₁₂ := (c.1 + c.2.1) / 2
  let mid₂₃ := (c.2.1 + c.2.2) / 2
  have htrip := F.stage_triple τ
  dsimp only [IsTripleGluedPair] at htrip
  intro x hxlo hxhi
  by_cases h1 : mid₁₂ ≤ x
  · have h1_neg : x - c.1 ≤ -(D.R₀ : ℝ) := by linarith
    have h1_lt0 : x - c.1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h2_pos : (D.R₀ : ℝ) ≤ x - c.2.1 := by dsimp only [mid₁₂] at h1; linarith
    have h1R : x - c.1 ≤ -(D.m₁.R : ℝ) := h1_neg.trans (by
      have hleR : (D.m₁.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₁
      linarith)
    have h2R : (D.m₂.R : ℝ) ≤ x - c.2.1 := (by exact_mod_cast D.hR₂ : (D.m₂.R : ℝ) ≤ D.R₀).trans h2_pos
    have hR1 := D.m₁.stage.left (x - c.1) h1R
    have hR2 := D.m₂.stage.right (x - c.2.1) h2R
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [(htrip.1 x h1).1, hR1.1, hR2.1]
    · rw [(htrip.1 x h1).2, hR1.2, hR2.2, D.h₁₂]
    · rw [htrip.2.2.2.1 t x h1, endConst_u_neg D.hSmooth₁ t h1_neg h1_lt0,
        endConst_u_pos D.hSmooth₂ t h2_pos]
  · by_cases h2 : mid₂₃ ≤ x
    · exact ⟨(htrip.2.1 x h2 (le_of_not_ge h1)).1, (htrip.2.1 x h2 (le_of_not_ge h1)).2,
        fun t => htrip.2.2.2.2.1 t x h2 (le_of_not_ge h1)⟩
    · have hle₂₃ : x ≤ mid₂₃ := le_of_not_ge h2
      have h2_neg : x - c.2.1 ≤ -(D.R₀ : ℝ) := by dsimp only [mid₂₃] at hle₂₃; linarith
      have h2_lt0 : x - c.2.1 < 0 := by dsimp only [mid₂₃] at hle₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      have h3_pos : (D.R₀ : ℝ) ≤ x - c.2.2 := by linarith
      have h2R : x - c.2.1 ≤ -(D.m₂.R : ℝ) := h2_neg.trans (by
        have hleR : (D.m₂.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₂
        linarith)
      have h3R : (D.m₃.R : ℝ) ≤ x - c.2.2 := (by exact_mod_cast D.hR₃ : (D.m₃.R : ℝ) ≤ D.R₀).trans h3_pos
      have hR2 := D.m₂.stage.left (x - c.2.1) h2R
      have hR3 := D.m₃.stage.right (x - c.2.2) h3R
      refine ⟨?_, ?_, fun t => ?_⟩
      · rw [(htrip.2.2.1 x hle₂₃).1, hR3.1, hR2.1]
      · rw [(htrip.2.2.1 x hle₂₃).2, hR3.2, hR2.2, D.h₂₃]
      · rw [htrip.2.2.2.2.2 t x hle₂₃, endConst_u_pos D.hSmooth₃ t h3_pos,
          endConst_u_neg D.hSmooth₂ t h2_neg h2_lt0]

/-- Piece 3 agreement: on `x ≤ c₂ - R₀ - 1`, `F.family.stage τ` agrees with `D.m₃` shifted by `c₃`. -/
theorem triple_agrees_piece3 (τ : Interval)
    (hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).1 - (F.c τ).2.1)
    (hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ (F.c τ).2.1 - (F.c τ).2.2) :
    ∀ x : ℝ, x ≤ (F.c τ).2.1 - (D.R₀ : ℝ) - 1 →
      (F.family.stage τ).path.H x = D.m₃.stage.path.H (x - (F.c τ).2.2) ∧
      (F.family.stage τ).path.J x = D.m₃.stage.path.J (x - (F.c τ).2.2) ∧
      ∀ t : FloerTime, (F.family.stage τ).map.u (t, x) = D.m₃.stage.map.u (t, x - (F.c τ).2.2) := by
  let c := F.c τ
  let mid₁₂ := (c.1 + c.2.1) / 2
  let mid₂₃ := (c.2.1 + c.2.2) / 2
  have htrip := F.stage_triple τ
  dsimp only [IsTripleGluedPair] at htrip
  intro x hx
  by_cases hle : x ≤ mid₂₃
  · exact ⟨(htrip.2.2.1 x hle).1, (htrip.2.2.1 x hle).2, fun t => htrip.2.2.2.2.2 t x hle⟩
  · have hge₂₃ : mid₂₃ ≤ x := le_of_not_ge hle
    have hle₁₂ : x ≤ mid₁₂ := by dsimp only [mid₁₂]; linarith
    have h2_neg : x - c.2.1 ≤ -(D.R₀ : ℝ) := by linarith
    have h2_lt0 : x - c.2.1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h3_pos : (D.R₀ : ℝ) ≤ x - c.2.2 := by dsimp only [mid₂₃] at hge₂₃; linarith
    have h2R : x - c.2.1 ≤ -(D.m₂.R : ℝ) := h2_neg.trans (by
      have hleR : (D.m₂.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₂
      linarith)
    have h3R : (D.m₃.R : ℝ) ≤ x - c.2.2 := (by exact_mod_cast D.hR₃ : (D.m₃.R : ℝ) ≤ D.R₀).trans h3_pos
    have hR2 := D.m₂.stage.left (x - c.2.1) h2R
    have hR3 := D.m₃.stage.right (x - c.2.2) h3R
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [(htrip.2.1 x hge₂₃ hle₁₂).1, hR2.1, hR3.1]
    · rw [(htrip.2.1 x hge₂₃ hle₁₂).2, hR2.2, hR3.2, D.h₂₃]
    · rw [htrip.2.2.2.2.1 t x hge₂₃ hle₁₂, endConst_u_neg D.hSmooth₂ t h2_neg h2_lt0,
        endConst_u_pos D.hSmooth₃ t h3_pos]

end TripleAgreement

section ShiftSobolev

private theorem chartWeakDerivWord_comp_add_right {U : Set PlaneCoord} {v : PlaneCoord} :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord ((fun y => y + v) '' U) w f g →
      chartWeakDerivWord U w (fun y => f (y + v)) (fun y => g (y + v))
  | [], _, _, h => by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
        (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
      have h1 := (measurePreserving_add_right (volume : Measure PlaneCoord) v).restrict_preimage_emb
        (Homeomorph.addRight v).measurableEmbedding ((fun y : PlaneCoord => y + v) '' U)
      rwa [Set.preimage_image_eq U (add_left_injective v)] at h1
    exact hmp.quasiMeasurePreserving.ae h
  | d :: w, _, _, ⟨hmid, hw, hd⟩ =>
    ⟨fun y => hmid (y + v), chartWeakDerivWord_comp_add_right w hw,
      chartWeakDeriv_comp_add_right hd⟩

private theorem isChartSobolev_comp_add_right {U : Set PlaneCoord} {v : PlaneCoord} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev ((fun y => y + v) '' U) m 2 f) :
    IsChartSobolev U m 2 (fun y => f (y + v)) := by
  obtain ⟨G, hG⟩ := hf
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
      (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
    have h1 := (measurePreserving_add_right (volume : Measure PlaneCoord) v).restrict_preimage_emb
      (Homeomorph.addRight v).measurableEmbedding ((fun y : PlaneCoord => y + v) '' U)
    rwa [Set.preimage_image_eq U (add_left_injective v)] at h1
  refine ⟨fun ab y => G ab (y + v), fun ab hab => ⟨?_, ?_⟩⟩
  · exact chartWeakDerivWord_comp_add_right (chartDirectionWord ab) (hG ab hab).1
  · exact (hG ab hab).2.comp_measurePreserving hmp

/-- Shift-and-cutoff preserves `IsLocalSobolev m` when `tsupport ψ ⊆ I_s` and `u_b(t, s) = u_a(t, s - c₀)`
on the open set `I_s`. -/
theorem isLocalSobolev_shiftCutoff {T : FloerTarget}
    {X_a : FloerCylinderInput} {X_b : FloerCylinderInput}
    (ht_a : X_a.target = T) (ht_b : X_b.target = T)
    (m : ℕ) (c₀ : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {I_s : Set ℝ} (hIo : IsOpen I_s) (hsupp : tsupport ψ ⊆ I_s)
    (hu : ∀ s ∈ I_s, ∀ t : FloerTime,
      (ht_b ▸ X_b.map.u (t, s)) = (ht_a ▸ X_a.map.u (t, s - c₀)))
    {f : PlaneCoord → T.E}
    (hf : X_a.IsLocalSobolev m (fun y => ht_a ▸ f y)) :
    X_b.IsLocalSobolev m (fun y => ht_b ▸ (ψ (y 1) • f (y - !₂[0, c₀]))) := by
  cases X_a with | mk T_a p_a q_a path_a map_a k_a δ_a sm_a =>
  cases X_b with | mk T_b p_b q_b path_b map_b k_b δ_b sm_b =>
  dsimp only at ht_a ht_b hu hf ⊢
  subst T_a
  subst T_b
  set X_a : FloerCylinderInput := ⟨T, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩
  set X_b : FloerCylinderInput := ⟨T, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩
  intro P i
  refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
  by_cases hts : y₀ 1 ∈ tsupport ψ
  · have hy₀I : y₀ 1 ∈ I_s := hsupp hts
    have hu_eq : ∀ y : PlaneCoord, y 1 ∈ I_s →
        X_b.map.outward true y = X_a.map.outward true (y + !₂[0, -c₀]) := by
      intro y hy
      have h0 : (y + !₂[0, -c₀]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, -c₀]) 1 = y 1 - c₀ := by simp; ring
      change X_b.map.u ((y 0 : FloerTime), y 1) =
        X_a.map.u (((y + !₂[0, -c₀]) 0 : FloerTime), (y + !₂[0, -c₀]) 1)
      rw [h0, h1]
      exact hu (y 1) hy (y 0 : FloerTime)
    have hopenI : IsOpen {y : PlaneCoord | y 1 ∈ I_s} :=
      hIo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hopenU : IsOpen {y : PlaneCoord | X_a.map.outward true (y + !₂[0, -c₀]) ∈
        (extChartAt X_a.target.I P.base).source} :=
      (isOpen_extChartAt_source P.base).preimage
        ((Tube.outward_cont X_a.map true).comp (continuous_id.add continuous_const))
    have hy₀_mem : y₀ ∈ {y : PlaneCoord | y 1 ∈ I_s} ∩
        {y : PlaneCoord | X_a.map.outward true (y + !₂[0, -c₀]) ∈
          (extChartAt X_a.target.I P.base).source} :=
      ⟨hy₀I, by
        show X_a.map.outward true (y₀ + !₂[0, -c₀]) ∈ (extChartAt X_a.target.I P.base).source
        rw [← hu_eq y₀ hy₀I]; exact P.inPatch hy₀⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (hopenI.inter hopenU) y₀ hy₀_mem
    let ρ : ℝ := r₁ / 2
    have hρ : 0 < ρ := by positivity
    let B : Set PlaneCoord := ball y₀ ρ
    let B_a : Set PlaneCoord := (fun y => y + !₂[0, -c₀]) '' B
    have hB_a_eq : B_a = ball (y₀ + !₂[0, -c₀]) ρ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
      · intro hx
        refine ⟨x - !₂[0, -c₀], ?_, sub_add_cancel _ _⟩
        rw [mem_ball, dist_eq_norm] at hx ⊢
        have hsub : (x - !₂[0, -c₀]) - y₀ = x - (y₀ + !₂[0, -c₀]) := by abel
        rwa [hsub]
    let P_a : FloerPatch X_a :=
      { base := P.base
        dim := P.dim
        frame := P.frame
        region := B_a
        isOpen_region := by rw [hB_a_eq]; exact isOpen_ball
        isCompact_closure := by
          rw [hB_a_eq]
          exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall
        inPatch := fun x hx => by
          rw [hB_a_eq, closure_ball _ hρ.ne'] at hx
          have hy : x - !₂[0, -c₀] ∈ ball y₀ r₁ := by
            rw [mem_ball, dist_eq_norm]
            rw [mem_closedBall, dist_eq_norm] at hx
            have hsub : (x - !₂[0, -c₀]) - y₀ = x - (y₀ + !₂[0, -c₀]) := by abel
            rw [hsub]; dsimp only [ρ] at hx; linarith
          have h2 : X_a.map.outward true ((x - !₂[0, -c₀]) + !₂[0, -c₀]) ∈
              (extChartAt X_a.target.I P.base).source := (hball₁ hy).2
          rwa [sub_add_cancel] at h2 }
    have hsob_a : IsChartSobolevVec B m 2 (fun y => P_a.expr f (y + !₂[0, -c₀])) := fun j =>
      isChartSobolev_comp_add_right (hf P_a j)
    have hsm := isChartSobolevVec_smul_smooth isOpen_ball
      ((isCompact_closedBall y₀ ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      (hψ.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff) hsob_a
    refine ⟨B, isOpen_ball, mem_ball_self hρ, ?_⟩
    have heq_B : (fun y => P.expr (fun z => ψ (z 1) • f (z - !₂[0, c₀])) y i) =ᵐ[volume.restrict B]
        fun y => ψ (y 1) * P_a.expr f (y + !₂[0, -c₀]) i := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy1 : y ∈ ball y₀ r₁ := mem_ball.mpr (lt_trans (mem_ball.mp hy) (by dsimp only [ρ]; linarith))
      have hshift : y - !₂[0, c₀] = y + !₂[0, -c₀] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
      have hlift : X_b.liftMap y = X_a.liftMap (y + !₂[0, -c₀]) := hu_eq y (hball₁ hy1).1
      simp only [FloerPatch.expr, P_a, hshift, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
      have htc : ∀ m₁ m₂ : X_a.target.M, m₁ = m₂ → ∀ v : X_a.target.E,
          X_b.toCoords P.base m₁ v = X_a.toCoords P.base m₂ v := by
        rintro m₁ _ rfl v; rfl
      exact congrArg (ψ (y 1) * ·)
        (congrFun (congrArg P.frame (htc _ _ hlift (f (y + !₂[0, -c₀])))) i)
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant B isOpen_ball m 2
      ⟨by norm_num, by norm_num⟩ _ _ heq_B.symm (hsm i)).1
  · have hopen_compl : IsOpen ((fun y : PlaneCoord => y 1) ⁻¹' (tsupport ψ)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen_compl y₀ hts
    refine ⟨ball y₀ r₀, isOpen_ball, mem_ball_self hr₀, ?_⟩
    have hzero : (fun y => P.expr (fun z => ψ (z 1) • f (z - !₂[0, c₀])) y i) =ᵐ[volume.restrict (ball y₀ r₀)]
        fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hψ0 : ψ (y 1) = 0 := image_eq_zero_of_nmem_tsupport (hball hy)
      simp only [FloerPatch.expr, hψ0, zero_smul, map_zero, Pi.zero_apply]
    obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin 1) (ball y₀ r₀) m 0
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ hzero _).2 (hG ab hab).1, (hG ab hab).2⟩⟩

/-- Periodicity of `X.tubeExpr b A g` from `planeDir 0`-periodicity of `g`. -/
theorem tubeExpr_periodic_of_periodic {X : FloerCylinderInput} (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (g : FloerAlong X)
    (hgp : Function.Periodic g (planeDir 0)) :
    Function.Periodic (X.tubeExpr b A g) (planeDir 0) := by
  intro y
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have hqt : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
    rw [h0, QuotientAddGroup.eq]
    exact ⟨-1, by simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_one_mul]; ring⟩
  have href : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
    cases b with
    | true => rfl
    | false => ext j; fin_cases j <;> simp [reflectAt, planeDir]
  have hout : X.map.outward b (y + planeDir 0) = X.map.outward b y := by
    unfold FloerCylinderMap.outward
    rw [hqt, h1]
  unfold FloerCylinderInput.tubeExpr
  rw [hqt, hout, href, hgp]

/-- Transport `IsFloerTail` across equal orbits and `HEq` tubes when the outward map and section agree
on `endStrip M`. -/
theorem isFloerTail_heq_transfer {T : FloerTarget} {m : ℕ} {δ M : ℝ}
    {o₁ o₂ : FloerEnd T} (ho : o₁ = o₂)
    (A₁ : FloerTube o₁) (A₂ : FloerTube o₂) (hA : HEq A₁ A₂)
    (u₁ u₂ : PlaneCoord → T.M) (f₁ f₂ : PlaneCoord → T.E)
    (hagree : ∀ y ∈ endStrip M, u₂ y = u₁ y ∧ f₂ y = f₁ y)
    (h1 : IsFloerTail m δ M (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A₁.n → ℝ) (A₁.log (y 0 : FloerTime)) (u₁ y) (f₁ y))) :
    IsFloerTail m δ M (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A₂.n → ℝ) (A₂.log (y 0 : FloerTime)) (u₂ y) (f₂ y)) := by
  cases ho
  cases eq_of_heq hA
  refine tail_congr ?_ h1
  filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' M).measurableSet] with y hy
  rw [(hagree y hy).1, (hagree y hy).2]

/-- An a.e.-periodic locally `W^{m,2}` section that vanishes on the far end `y 1 ≥ R` belongs to
`IsFloerTail m x.raw.δ c.cut` on end `b`. -/
theorem isFloerTail_of_zero_far {x : FloerOperatorDatum} {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    (c : FloerNormChoice x.raw) (b : Bool) (f : FloerAlong x.raw)
    (hper : IsPeriodicAE f) (hloc : x.raw.IsLocalSobolev m f)
    (R : ℝ) (hzero : ∀ y : PlaneCoord, R ≤ y 1 → f (reflectAt b y) = 0) :
    IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f) := by
  set g : FloerAlong x.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hg_loc : x.raw.IsLocalSobolev m g := by
    intro P i
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
      m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hloc P i)).1
    filter_upwards [ae_restrict_of_ae hgf] with y hy
    simp only [FloerPatch.expr, hy]
  have hg_zero : ∀ y : PlaneCoord, R ≤ y 1 → g (reflectAt b y) = 0 := by
    intro y hy
    have heq : reflectAt b y + (-⌊(reflectAt b y) 0⌋ : ℤ) • planeDir 0 =
        reflectAt b (y + (-⌊(reflectAt b y) 0⌋ : ℤ) • planeDir 0) := by
      cases b with
      | true => rfl
      | false =>
        ext j; fin_cases j <;> simp [reflectAt, planeDir]
    show f (reflectAt b y + (-⌊(reflectAt b y) 0⌋ : ℤ) • planeDir 0) = 0
    rw [heq]
    refine hzero _ ?_
    have h1 : (y + (-⌊(reflectAt b y) 0⌋ : ℤ) • planeDir 0) 1 = y 1 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]; simp [planeDir]
    rwa [h1]
  have hRfar : IsFloerTail m x.raw.δ (max c.cut (max R 0 + 1))
      (x.raw.tubeExpr b (c.tube b) g) := by
    refine ⟨fun _ _ _ => 0, fun i ab hab => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
    · have h0 : (fun y => x.raw.tubeExpr b (c.tube b) g y i) =ᵐ[volume.restrict (endStrip (max c.cut (max R 0 + 1)))]
          fun _ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' _).measurableSet] with y hy
        have hRy : R ≤ y 1 := by
          have hgt : max c.cut (max R 0 + 1) < y 1 := hy
          have h1 : R ≤ max R 0 := le_max_left R 0
          have h2 : max R 0 + 1 ≤ max c.cut (max R 0 + 1) := le_max_right _ _
          linarith
        simp only [FloerCylinderInput.tubeExpr, hg_zero y hRy, map_zero]
        rfl
      unfold chartWeakDerivMulti
      generalize chartDirectionWord ab = w
      induction w with
      | nil => exact h0
      | cons d w ih => exact ⟨fun _ => 0, ih, Seminorm.weakDeriv_zero _ d⟩
    · simp only [floerTailJetPow, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]
  obtain ⟨M', hM', hin⟩ := inward c b
  have hg_tail : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) g) :=
    tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c.tube b) g hgp)
      (fun z hz => tube_local hm hmk b (c.tube b) M' hin g hg_loc z hz)
      hRfar (le_max_left _ _)
  refine tail_congr ?_ hg_tail
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = Tube.refl1 y := fun y => by
        ext j; fin_cases j <;> simp [reflectAt, planeDir, Tube.refl1_zero, Tube.refl1_one]
        ring
      simpa only [href] using Tube.refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  filter_upwards [ae_restrict_of_ae hgf_ref] with y hy
  simp only [FloerCylinderInput.tubeExpr, hy]

/-- An a.e.-periodic locally `W^{m,2}` section whose far `b`-end agrees with a shifted `IsFloerTail`
section in the same tube belongs to `IsFloerTail m x_b.raw.δ c_b.cut`. -/
theorem isFloerTail_of_shift_far {x_a x_b : FloerOperatorDatum}
    (ht : x_a.raw.target = x_b.raw.target) (hk : x_a.raw.k = x_b.raw.k) (hδ : x_a.raw.δ = x_b.raw.δ)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x_b.raw.k)
    (b : Bool) (horb : HEq (floerOrbitAt x_a.raw.p x_a.raw.q b) (floerOrbitAt x_b.raw.p x_b.raw.q b))
    (c_a : FloerNormChoice x_a.raw) (c_b : FloerNormChoice x_b.raw)
    (htube : HEq (c_a.tube b) (c_b.tube b))
    (c₀ : ℝ) (hL_nonneg : 0 ≤ (if b then c₀ else -c₀))
    {ξ : FloerAlong x_a.raw} {f : FloerAlong x_b.raw}
    (hξ_tail : IsFloerTail m x_a.raw.δ c_a.cut (x_a.raw.tubeExpr b (c_a.tube b) ξ))
    (hper : IsPeriodicAE f) (hloc : x_b.raw.IsLocalSobolev m f)
    (R_far : ℝ)
    (hagree : ∀ y : PlaneCoord, R_far ≤ y 1 →
      HEq (x_b.raw.map.outward b y) (x_a.raw.map.outward b (y + !₂[0, -(if b then c₀ else -c₀)])) ∧
      HEq (f (reflectAt b y)) (ξ (reflectAt b (y + !₂[0, -(if b then c₀ else -c₀)])))) :
    IsFloerTail m x_b.raw.δ c_b.cut (x_b.raw.tubeExpr b (c_b.tube b) f) := by
  let L : ℝ := if b then c₀ else -c₀
  let M : ℝ := max c_b.cut (max R_far (c_a.cut + L + 1))
  have hL_le : c_a.cut + L ≤ M := le_trans (by linarith) (le_max_right _ _ |>.trans (le_max_right _ _))
  -- Shift `hξ_tail` from `c_a.cut` to `M`
  have hshift_a : IsFloerTail m x_a.raw.δ M
      (fun y => x_a.raw.tubeExpr b (c_a.tube b) ξ (y + !₂[0, -L])) :=
    isFloerTail_shift hL_nonneg hL_le hξ_tail
  -- Match `x_b.raw.tubeExpr b (c_b.tube b) f` with the shifted `x_a.raw.tubeExpr` on `endStrip M`
  have hfar_b : IsFloerTail m x_b.raw.δ M (x_b.raw.tubeExpr b (c_b.tube b) f) := by
    cases x_a with | mk raw_a w_a =>
    cases x_b with | mk raw_b w_b =>
    cases raw_a with | mk T_a p_a q_a path_a map_a k_a δ_a sm_a =>
    cases raw_b with | mk T_b p_b q_b path_b map_b k_b δ_b sm_b =>
    dsimp only at ht hk hδ horb htube hagree hshift_a ⊢
    subst ht; subst hk; subst hδ
    have horb' : floerOrbitAt p_a q_a b = floerOrbitAt p_b q_b b := eq_of_heq horb
    have hshift_a' : IsFloerTail m δ_a M (fun y =>
        mfderiv T_a.I 𝓘(ℝ, Fin (c_a.tube b).n → ℝ)
          ((c_a.tube b).log (y 0 : FloerTime))
          (map_a.outward b (y + !₂[0, -L])) (ξ (reflectAt b (y + !₂[0, -L])))) := by
      refine tail_congr (Eventually.of_forall fun y => ?_) hshift_a
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      unfold FloerCylinderInput.tubeExpr
      rw [h0]
    exact isFloerTail_heq_transfer horb' (c_a.tube b) (c_b.tube b) htube
      (fun y => map_a.outward b (y + !₂[0, -L])) (fun y => map_b.outward b y)
      (fun y => ξ (reflectAt b (y + !₂[0, -L]))) (fun y => f (reflectAt b y))
      (fun y hy => by
        have hRy : R_far ≤ y 1 := by
          have : max R_far (c_a.cut + L + 1) ≤ M := le_max_right _ _
          have : R_far ≤ max R_far (c_a.cut + L + 1) := le_max_left _ _
          linarith [show M < y 1 from hy]
        obtain ⟨hu, hf_eq⟩ := hagree y hRy
        exact ⟨eq_of_heq hu, eq_of_heq hf_eq⟩)
      hshift_a'
  -- Glue from `M` down to `c_b.cut` using `FloerModels.tail_glue`
  set g : FloerAlong x_b.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy; exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]; congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hg_loc : x_b.raw.IsLocalSobolev m g := by
    intro P i
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
      m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hloc P i)).1
    filter_upwards [ae_restrict_of_ae hgf] with y hy
    simp only [FloerPatch.expr, hy]
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = Tube.refl1 y := fun y => by
        ext j; fin_cases j <;> simp [reflectAt, planeDir, Tube.refl1_zero, Tube.refl1_one]; ring
      simpa only [href] using Tube.refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  have hfar_g : IsFloerTail m x_b.raw.δ M (x_b.raw.tubeExpr b (c_b.tube b) g) :=
    tail_congr (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy])
      hfar_b
  obtain ⟨M', hM', hin⟩ := inward c_b b
  have hg_tail : IsFloerTail m x_b.raw.δ c_b.cut (x_b.raw.tubeExpr b (c_b.tube b) g) :=
    tail_glue x_b.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c_b.tube b) g hgp)
      (fun z hz => tube_local hm hmk b (c_b.tube b) M' hin g hg_loc z hz)
      hfar_g (le_max_left _ _)
  exact tail_congr (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy])
    hg_tail

end ShiftSobolev

section WeakEquationCommutator

private theorem weakDeriv_mono' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨h.1.mono_set hUV, h.2.1.mono_set hUV, fun φ hφ => ?_⟩
  have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
  have hstep := h.2.2 φ hφV
  have h1 : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
    rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem (hUV hyU)]
    · rw [Set.indicator_of_not_mem hyU]
      by_cases hyV : y ∈ V
      · rw [Set.indicator_of_mem hyV]
        have hnt : y ∉ tsupport φ := fun ht => hyU (hφ.2.2 ht)
        have hfd : fderiv ℝ φ y = 0 := by by_contra hne; exact hnt (support_fderiv_subset ℝ hne)
        rw [hfd]; simp
      · rw [Set.indicator_of_not_mem hyV]
  have h2 : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y := by
    rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem (hUV hyU)]
    · rw [Set.indicator_of_not_mem hyU]
      by_cases hyV : y ∈ V
      · rw [Set.indicator_of_mem hyV, image_eq_zero_of_nmem_tsupport (fun ht => hyU (hφ.2.2 ht)), mul_zero]
      · rw [Set.indicator_of_not_mem hyV]
  rw [← h1, ← h2]
  exact hstep

private theorem principalValue_smul_add' {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (F.complexAt z.2 a (F.localMap a z)) L v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z) (c • ξ) D (c • dD + L) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L w := by
    intro w
    rw [floerPrincipalTensor_apply, floerPrincipalTensor_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, _root_.map_smul, smul_add]
    rw [smul_comm (w.1) c, smul_comm (FloerHamiltonianConvention.trajectory.coeff) c]
    abel
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

private theorem cylinderProject_snd_eq_commForm {F : FloerCylinderInput} (ψ : ℝ → ℝ)
    (ξ : FloerAlong F) (a : F.target.M) (y : PlaneCoord)
    (hy : F.liftMap y ∈ (F.localChart a).source) (v : PlaneCoord) :
    cylinderProject (F.complexAt (floerTS y).2 a (F.localMap a (floerTS y)))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ψ (y 1) • F.toCoords a (F.liftMap y) (ξ y)))
      (floerTS v) =
    F.toCoords a (F.liftMap y) (commForm F ψ ξ y v) := by
  have htar : F.localMap a (floerTS y) ∈ (F.localChart a).target :=
    (F.localChart a).map_source hy
  have hleft : (F.localChart a).symm (F.localMap a (floerTS y)) = F.liftMap y :=
    (F.localChart a).left_inv hy
  have hfc : F.fromCoords a (F.localMap a (floerTS y)) (F.toCoords a (F.liftMap y) (ξ y)) =
      ξ y := by
    have hm : F.liftMap y ∈ (chartAt F.target.B a).source := by
      simpa only [FloerCylinderInput.localChart, extChartAt_source] using hy
    exact fromCoords_toCoords F a hm (ξ y)
  have hcx : F.complexAt (y 1) a (F.localMap a (floerTS y)) (F.toCoords a (F.liftMap y) (ξ y)) =
      F.toCoords a (F.liftMap y) ((F.path.J (y 1)).endo (F.liftMap y) (ξ y)) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [hfc]
    have key : ∀ m₁ m₂ : F.target.M, m₁ = m₂ →
        (F.toCoords a m₁) ((F.path.J (y 1)).endo m₁ (ξ y)) =
        (F.toCoords a m₂) ((F.path.J (y 1)).endo m₂ (ξ y)) := by
      rintro _ _ rfl; rfl
    exact key _ _ hleft
  have hp0 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) v = v 0 := rfl
  have hp1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) v = v 1 := rfl
  have hsnd : ∀ p : ℝ × ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ p = p.2 := fun _ => rfl
  have hfst : ∀ p : ℝ × ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ p = p.1 := fun _ => rfl
  have hprod : ∀ p : ℝ × ℝ,
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)) p = (p.2, -p.1) :=
    fun _ => rfl
  dsimp only [floerTS] at hcx
  unfold cylinderProject commForm
  dsimp only [floerTS, cylinderRotation]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, hprod, hsnd, hfst,
    hp0, hp1, _root_.map_smul, map_sub, map_neg, neg_smul, smul_neg, hcx]
  have hdiv : (deriv ψ (y 1) / 2 : ℝ) = (1 / 2 : ℝ) * deriv ψ (y 1) := by ring
  rw [hdiv]
  module

private theorem corrected_eq_of_J_shift {T : FloerTarget}
    {p₁ q₁ p₂ q₂ : FloerEnd T}
    {path₁ : FloerCylinderPath T p₁ q₁} {map₁ : FloerCylinderMap T p₁ q₁} {k₁ : ℕ} {δ₁ : ℝ}
    {sm₁ : path₁.admissible k₁ δ₁}
    {path₂ : FloerCylinderPath T p₂ q₂} {map₂ : FloerCylinderMap T p₂ q₂} {k₂ : ℕ} {δ₂ : ℝ}
    {sm₂ : path₂.admissible k₂ δ₂}
    (C_a : FloerConnectionData ⟨T, p₁, q₁, path₁, map₁, k₁, δ₁, sm₁⟩)
    (C_b : FloerConnectionData ⟨T, p₂, q₂, path₂, map₂, k₂, δ₂, sm₂⟩)
    {s₁ s₂ : ℝ} (hJ : path₂.J s₂ = path₁.J s₁)
    (a : T.M) {y : T.E} (hy : y ∈ (extChartAt T.I a).target) :
    C_b.corrected s₂ a y = C_a.corrected s₁ a y := by
  let X_a : FloerCylinderInput := ⟨T, p₁, q₁, path₁, map₁, k₁, δ₁, sm₁⟩
  let X_b : FloerCylinderInput := ⟨T, p₂, q₂, path₂, map₂, k₂, δ₂, sm₂⟩
  have hcx : X_b.complexAt s₂ a = X_a.complexAt s₁ a := by
    funext z; unfold FloerCylinderInput.complexAt; exact congrArg (fun J => (X_b.toCoords a ((X_b.localChart a).symm z)).comp ((J.endo ((X_b.localChart a).symm z)).comp (X_b.fromCoords a z))) hJ
  have hm : X_b.metricAt s₂ a = X_a.metricAt s₁ a := by
    funext z v w; unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
    exact congrArg (fun J => T.σ.omega ((X_b.localChart a).symm z) (X_b.fromCoords a z v) (J.endo ((X_b.localChart a).symm z) (X_b.fromCoords a z w))) hJ
  have hl : C_b.lc s₂ a y = C_a.lc s₁ a y := by
    ext u v
    refine connection_unique X_b (gAt X_b s₂ a y) (gAt_symm X_b s₂ a hy)
      (fun _ hv => gAt_pos X_b s₂ a hy hv)
      (fun u v => C_b.lc s₂ a y u v) (fun u v => C_a.lc s₁ a y u v)
      (C_b.symmetric s₂ a y hy) (C_a.symmetric s₁ a y hy) (fun u p' q' => ?_) u v
    simp only [← metricAt_eq X_b s₂ a hy]
    rw [← C_b.metric s₂ a y hy, hm, ← C_a.metric s₁ a y hy]
  ext v w
  rw [FloerConnectionData.corrected_apply, FloerConnectionData.corrected_apply, hcx, hl]

private theorem firstJet_exists_of_isLocalSobolev
    (x : FloerOperatorDatum) {ξ : FloerAlong x.raw}
    (hξ_loc : x.raw.IsLocalSobolev x.raw.k ξ) (P : FloerPatch x.raw) :
    ∃ U V, P.IsFirstJet ξ U V := by
  have hk4 : 4 ≤ x.raw.k := le_trans (by norm_num) x.raw.small.1
  have huP := FloerOperatorBound.Solve.contDiffOn_uCoord x P
  obtain ⟨F, hF, hFe⟩ := FloerOperatorBound.Solve.exists_rep P.isOpen_region hk4 (hξ_loc P)
  let U : FloerColumns x.raw := FloerOperatorBound.Solve.cols P.uCoord
  let V : FloerColumns x.raw := FloerOperatorBound.Solve.cols (FloerOperatorBound.Solve.vf P F)
  have hcomp : ∀ (g : PlaneCoord → Fin P.dim → ℝ), ContDiffOn ℝ 1 g P.region →
      ∀ (d : Fin 2) (i : Fin P.dim), chartWeakDeriv P.region (planeDir d) (fun y => g y i)
        (fun y => fderiv ℝ g y (planeDir d) i) := by
    intro g hg d i
    refine FloerThickening.Bridge.weak_congr P.isOpen_region
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.extClassical_weak
        (v := planeDir d) P.isOpen_region (contDiffOn_pi.1 hg i)) EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
    have h1 := ((hg.contDiffAt (P.isOpen_region.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.dim => ℝ) i).hasFDerivAt).comp y h1
    exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) h2.fderiv
  have hUw : P.WeakColumns P.uCoord U := by
    intro d i
    refine FloerThickening.Bridge.weak_congr P.isOpen_region
      (hcomp _ ((P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)).contDiff.comp_contDiffOn huP) d i)
      EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
    have h1 := ((huP.contDiffAt (P.isOpen_region.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
    have h2 := ((P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)).hasFDerivAt).comp y h1
    exact congrFun (congrArg (fun L : PlaneCoord →L[ℝ] (Fin P.dim → ℝ) => L (planeDir d)) h2.fderiv) i
  have hVw : P.WeakColumns (P.vCoord ξ) V := by
    intro d i
    refine FloerThickening.Bridge.weak_congr P.isOpen_region (hcomp _ hF d i)
      (hFe.symm.mono fun y hy => congrFun hy i) ?_
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
    have h1 := ((hF.contDiffAt (P.isOpen_region.mem_nhds hy)).differentiableAt le_rfl).hasFDerivAt
    have h2 := ((P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).hasFDerivAt).comp y h1
    have hf := congrArg (fun L : PlaneCoord →L[ℝ] x.raw.target.E => P.frame (L (planeDir d)) i) h2.fderiv
    have hinv : P.frame ((P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E)
        (fderiv ℝ F y (planeDir d))) i = fderiv ℝ F y (planeDir d) i :=
      congrFun (P.frame.apply_symm_apply _) i
    rw [← hinv]
    exact hf.symm
  exact ⟨U, V, hUw, hVw⟩

private theorem local_derivFormula_off_tsupport
    {X_b : FloerCylinderInput} (C_b : FloerConnectionData X_b)
    (ψ : ℝ → ℝ) (ξ_s : FloerAlong X_b) (η_s : FloerForms X_b)
    (P : FloerPatch X_b) (U V : FloerColumns X_b)
    (hUV : P.IsFirstJet (fun y => ψ (y 1) • ξ_s y) U V)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ P.region) (hts : y₀ 1 ∉ tsupport ψ) :
    ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧ B ⊆ P.region ∧
      ∀ᵐ y ∂volume.restrict B, ∀ v : PlaneCoord,
        X_b.toCoords P.base (X_b.liftMap y)
            (ψ (y 1) • η_s y v + commForm X_b ψ ξ_s y v) =
          floerPrincipalValue C_b .trajectory P.base (floerTS y)
            (P.vCoord (fun y => ψ (y 1) • ξ_s y) y)
            (FloerColumns.atPoint (F := X_b) U y) (FloerColumns.atPoint (F := X_b) V y) (floerTS v) := by
  let ξ_b : FloerAlong X_b := fun y => ψ (y 1) • ξ_s y
  have hopen : IsOpen (P.region ∩ (fun y : PlaneCoord => y 1) ⁻¹' (tsupport ψ)ᶜ) :=
    P.isOpen_region.inter (isClosed_closure.isOpen_compl.preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀, hts⟩
  let B : Set PlaneCoord := ball y₀ r₀
  have hB_sub : B ⊆ P.region := fun y hy => (hball hy).1
  have hψ0 : ∀ y ∈ B, ψ (y 1) = 0 ∧ deriv ψ (y 1) = 0 := by
    intro y hy
    have hnt : y 1 ∉ tsupport ψ := (hball hy).2
    have h1 : ψ (y 1) = 0 := image_eq_zero_of_nmem_tsupport hnt
    have hev : ψ =ᶠ[𝓝 (y 1)] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with s hs
      exact image_eq_zero_of_nmem_tsupport hs
    exact ⟨h1, by rw [hev.deriv_eq]; exact deriv_const (y 1) (0 : ℝ)⟩
  have hV0 : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict B, V d y = 0 := by
    intro d
    have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict B, P.frame (V d y) i = 0 := by
      intro i
      have h1 : chartWeakDeriv B (planeDir d) (fun y => P.frame (P.vCoord ξ_b y) i)
          (fun y => P.frame (V d y) i) :=
        weakDeriv_mono' isOpen_ball P.isOpen_region hB_sub (hUV.2 d i)
      have h2 : chartWeakDeriv B (planeDir d) (fun y => P.frame (P.vCoord ξ_b y) i) (fun _ => 0) :=
        weakDeriv_congr_both' isOpen_ball (by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          simp only [ξ_b, (hψ0 y hy).1, zero_smul, FloerPatch.vCoord, map_zero, Pi.zero_apply])
          EventuallyEq.rfl (Seminorm.weakDeriv_zero B (planeDir d))
      exact weak_unique isOpen_ball h1 h2
    filter_upwards [ae_all_iff.mpr hcomp] with y hy
    exact P.frame.injective (by ext i; simp only [hy i, map_zero, Pi.zero_apply])
  refine ⟨B, isOpen_ball, mem_ball_self hr₀, hB_sub, ?_⟩
  filter_upwards [hV0 0, hV0 1, ae_restrict_mem isOpen_ball.measurableSet] with y hV0y hV1y hy
  intro v
  have hψy := hψ0 y hy
  have hξ0 : P.vCoord ξ_b y = 0 := by
    simp only [ξ_b, hψy.1, zero_smul, FloerPatch.vCoord, map_zero]
  have hVat0 : FloerColumns.atPoint (F := X_b) V y = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [FloerColumns.atPoint, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, hV0y, hV1y, smul_zero, add_zero,
      ContinuousLinearMap.zero_apply]
  have hη0 : ψ (y 1) • η_s y v + commForm X_b ψ ξ_s y v = 0 := by
    simp only [commForm, hψy.1, hψy.2, zero_div, zero_smul, add_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
  rw [hη0, hξ0, hVat0, map_zero]
  unfold floerPrincipalValue cylinderProject floerPrincipalTensor
  simp only [ContinuousLinearMap.zero_apply, map_zero, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_zero, add_zero, LinearMap.flip_apply]

private theorem shift_weak_congr_eq {B B_a : Set PlaneCoord} (hBo : IsOpen B) (v_sh : PlaneCoord)
    (hreg : B_a = (fun y => y + v_sh) '' B) (dir : PlaneCoord) {f_b g_b f_a g_a : PlaneCoord → ℝ}
    (hb : chartWeakDeriv B dir f_b g_b)
    (ha : chartWeakDeriv B_a dir f_a g_a)
    (hfg : (fun y => f_a (y + v_sh)) =ᵐ[volume.restrict B] f_b) :
    g_b =ᵐ[volume.restrict B] fun y => g_a (y + v_sh) := by
  subst hreg
  exact weak_unique hBo hb
    (weakDeriv_congr_both' hBo hfg EventuallyEq.rfl (chartWeakDeriv_comp_add_right ha))

private theorem shift_weak_mul_eq {B B_a : Set PlaneCoord} (hBo : IsOpen B) (c₀ : ℝ)
    (hreg : B_a = (fun y => y + !₂[0, -c₀]) '' B)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (d : Fin 2)
    {f_b g_b f_a g_a g_tgt : PlaneCoord → ℝ}
    (hb : chartWeakDeriv B (planeDir d) f_b g_b)
    (ha : chartWeakDeriv B_a (planeDir d) f_a g_a)
    (hf : (fun y => ψ (y 1) * f_a (y + !₂[0, -c₀])) =ᵐ[volume.restrict B] f_b)
    (hg : (fun y => ψ (y 1) * g_a (y + !₂[0, -c₀]) +
        (if d = 1 then deriv ψ (y 1) else 0) * f_a (y + !₂[0, -c₀])) =ᵐ[volume.restrict B] g_tgt) :
    g_b =ᵐ[volume.restrict B] g_tgt := by
  subst hreg
  have h2a := chartWeakDeriv_comp_add_right ha
  have h2m := weakDeriv_mul_smooth' hBo (hψ.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff) h2a
  have hfd : ∀ y : PlaneCoord,
      fderiv ℝ (fun z : PlaneCoord => ψ (z 1)) y (planeDir d) =
        if d = 1 then deriv ψ (y 1) else 0 := by
    intro y
    have h1' : HasFDerivAt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have h2' : HasDerivAt ψ (deriv ψ (y 1)) (y 1) :=
      (hψ.differentiable (by simp) (y 1)).hasDerivAt
    change fderiv ℝ (ψ ∘ ⇑(EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y (planeDir d) = _
    rw [(h2'.comp_hasFDerivAt y h1').fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hgm : (fun y => ψ (y 1) * g_a (y + !₂[0, -c₀]) +
      fderiv ℝ (fun z : PlaneCoord => ψ (z 1)) y (planeDir d) * f_a (y + !₂[0, -c₀]))
      =ᵐ[volume.restrict B] g_tgt := by
    filter_upwards [hg] with y hy
    simpa only [hfd y] using hy
  exact weak_unique hBo hb (weakDeriv_congr_both' hBo hf hgm h2m)

private theorem local_pointwise_shift_eq
    {T_a : FloerTarget}
    {p_a q_a p_b q_b : FloerEnd T_a}
    {path_a : FloerCylinderPath T_a p_a q_a} {map_a : FloerCylinderMap T_a p_a q_a}
    {k_a : ℕ} {δ_a : ℝ} {sm_a : path_a.admissible k_a δ_a}
    {path_b : FloerCylinderPath T_a p_b q_b} {map_b : FloerCylinderMap T_a p_b q_b}
    {k_b : ℕ} {δ_b : ℝ} {sm_b : path_b.admissible k_b δ_b}
    (C_a : FloerConnectionData ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩)
    (C_b : FloerConnectionData ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (c₀ : ℝ) (ψ : ℝ → ℝ)
    (ξ : FloerAlong ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩)
    (η : FloerForms ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩)
    (a : T_a.M)
    (U_a V_a : FloerColumns ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩)
    (U V : FloerColumns ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (y : PlaneCoord)
    (hsrc : FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y ∈
      (FloerCylinderInput.localChart ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ a).source)
    (hlift : FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y =
      FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
    (hH : path_b.H (y 1) = path_a.H (y 1 - c₀))
    (hJ : path_b.J (y 1) = path_a.J (y 1 - c₀))
    (hU0 : U 0 y = U_a 0 (y + !₂[0, -c₀]))
    (hU1 : U 1 y = U_a 1 (y + !₂[0, -c₀]))
    (hV0 : V 0 y = ψ (y 1) • V_a 0 (y + !₂[0, -c₀]))
    (hV1 : V 1 y = ψ (y 1) • V_a 1 (y + !₂[0, -c₀]) +
      deriv ψ (y 1) • FloerCylinderInput.toCoords ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ a
        (FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
        (ξ (y + !₂[0, -c₀])))
    (hday : ∀ v : PlaneCoord,
      FloerCylinderInput.toCoords ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ a
          (FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
          (η (y + !₂[0, -c₀]) v) =
        floerPrincipalValue C_a .trajectory a (floerTS (y + !₂[0, -c₀]))
          (FloerCylinderInput.toCoords ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ a
            (FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
            (ξ (y + !₂[0, -c₀])))
          (FloerColumns.atPoint (F := ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩) U_a (y + !₂[0, -c₀]))
          (FloerColumns.atPoint (F := ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩) V_a (y + !₂[0, -c₀]))
          (floerTS v))
    (v : PlaneCoord) :
    FloerCylinderInput.toCoords ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ a
        (FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y)
        (ψ (y 1) • η (y - !₂[0, c₀]) v +
          commForm ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ ψ
            (fun z => ξ (z - !₂[0, c₀])) y v) =
      floerPrincipalValue C_b .trajectory a (floerTS y)
        (FloerCylinderInput.toCoords ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ a
          (FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y)
          (ψ (y 1) • ξ (y - !₂[0, c₀])))
        (FloerColumns.atPoint (F := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩) U y)
        (FloerColumns.atPoint (F := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩) V y)
        (floerTS v) := by
  let X_a : FloerCylinderInput := ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩
  let X_b : FloerCylinderInput := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩
  let ξ_s : FloerAlong X_b := fun z => ξ (z - !₂[0, c₀])
  have hsh : y - !₂[0, c₀] = y + !₂[0, -c₀] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
  have htar : X_b.localMap a (floerTS y) ∈ (X_b.localChart a).target :=
    (X_b.localChart a).map_source hsrc
  have hcorr : C_b.corrected (y 1) a (X_b.localMap a (floerTS y)) =
      C_a.corrected (y 1 - c₀) a (X_b.localMap a (floerTS y)) :=
    corrected_eq_of_J_shift C_a C_b hJ a htar
  have hcx : X_b.complexAt (y 1) a = X_a.complexAt (y 1 - c₀) a := by
    funext z; unfold FloerCylinderInput.complexAt; rw [hJ]; rfl
  have hfld : X_b.fieldAt (y 0, y 1) a = X_a.fieldAt (y 0, y 1 - c₀) a := by
    funext z; unfold FloerCylinderInput.fieldAt; rw [hH]; rfl
  have htor : C_b.torsion (y 1) a (X_b.localMap a (floerTS y)) =
      C_a.torsion (y 1 - c₀) a (X_b.localMap a (floerTS y)) := by
    ext a' b'
    rw [FloerConnectionData.torsion_apply, FloerConnectionData.torsion_apply, hcorr]
  have hlm : X_b.localMap a (floerTS y) = X_a.localMap a (floerTS (y + !₂[0, -c₀])) := by
    change X_b.localChart a (X_b.liftMap y) = X_a.localChart a (X_a.liftMap (y + !₂[0, -c₀]))
    rw [hlift]
  have hvc_s : X_b.toCoords a (X_b.liftMap y) (ξ_s y) =
      X_a.toCoords a (X_a.liftMap (y + !₂[0, -c₀])) (ξ (y + !₂[0, -c₀])) := by
    change X_b.toCoords a (X_b.liftMap y) (ξ (y - !₂[0, c₀])) = _
    rw [hsh, hlift]; rfl
  have hvc_b : X_b.toCoords a (X_b.liftMap y) (ψ (y 1) • ξ_s y) =
      ψ (y 1) • X_b.toCoords a (X_b.liftMap y) (ξ_s y) := by
    rw [_root_.map_smul]
  have hU_at : FloerColumns.atPoint (F := X_b) U y =
      FloerColumns.atPoint (F := X_a) U_a (y + !₂[0, -c₀]) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (U 0 y) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (U 1 y)) w =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (U_a 0 (y + !₂[0, -c₀])) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (U_a 1 (y + !₂[0, -c₀]))) w
    rw [hU0, hU1]
  have hV_at : FloerColumns.atPoint (F := X_b) V y =
      ψ (y 1) • FloerColumns.atPoint (F := X_a) V_a (y + !₂[0, -c₀]) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv ψ (y 1) • X_b.toCoords a (X_b.liftMap y) (ξ_s y)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ) w = w.1 := rfl
    have hsnd : (ContinuousLinearMap.snd ℝ ℝ ℝ) w = w.2 := rfl
    change ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (V 0 y) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (V 1 y)) w =
      (ψ (y 1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (V_a 0 (y + !₂[0, -c₀])) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (V_a 1 (y + !₂[0, -c₀]))) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv ψ (y 1) • X_b.toCoords a (X_b.liftMap y) (ξ_s y))) w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hfst, hsnd, hV0, hV1, smul_add, hvc_s]
    rw [smul_comm (w.1) (ψ (y 1)), smul_comm (w.2) (ψ (y 1))]
    abel
  have hpv_eq : floerPrincipalValue C_b .trajectory a (floerTS y)
        (X_b.toCoords a (X_b.liftMap y) (ξ_s y))
        (FloerColumns.atPoint (F := X_b) U y)
        (FloerColumns.atPoint (F := X_a) V_a (y + !₂[0, -c₀])) (floerTS v) =
      floerPrincipalValue C_a .trajectory a (floerTS (y + !₂[0, -c₀]))
        (X_a.toCoords a (X_a.liftMap (y + !₂[0, -c₀])) (ξ (y + !₂[0, -c₀])))
        (FloerColumns.atPoint (F := X_a) U_a (y + !₂[0, -c₀]))
        (FloerColumns.atPoint (F := X_a) V_a (y + !₂[0, -c₀])) (floerTS v) := by
    have hts0 : (y + !₂[0, -c₀]) 0 = y 0 := by simp
    have hts1 : (y + !₂[0, -c₀]) 1 = y 1 - c₀ := by simp; ring
    dsimp only [floerTS, X_a, X_b] at hlm hcx hfld hcorr htor
    rw [hts0, hts1] at hlm
    rw [hvc_s, hU_at]
    unfold floerPrincipalValue floerPrincipalTensor
    dsimp only [floerTS]
    rw [hts0, hts1, ← hlm, hcx, hfld, hcorr, htor]
  rw [hvc_b, hV_at, principalValue_smul_add', hpv_eq, ← hday v,
    cylinderProject_snd_eq_commForm ψ ξ_s a y hsrc v]
  rw [map_add, _root_.map_smul, hsh, hlift]
  rfl

private def shiftedBallPatch
    {T_a : FloerTarget}
    {p_a q_a p_b q_b : FloerEnd T_a}
    {path_a : FloerCylinderPath T_a p_a q_a} {map_a : FloerCylinderMap T_a p_a q_a}
    {k_a : ℕ} {δ_a : ℝ} {sm_a : path_a.admissible k_a δ_a}
    {path_b : FloerCylinderPath T_a p_b q_b} {map_b : FloerCylinderMap T_a p_b q_b}
    {k_b : ℕ} {δ_b : ℝ} {sm_b : path_b.admissible k_b δ_b}
    (P : FloerPatch ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (c₀ : ℝ) {I_s : Set ℝ} {y₀ : PlaneCoord} {ρ r₁ : ℝ} (hρ : 0 < ρ)
    (hball₁ : ball y₀ r₁ ⊆ P.region ∩ {y : PlaneCoord | y 1 ∈ I_s})
    (hBcl_sub : closure (ball y₀ ρ) ⊆ ball y₀ r₁)
    (hu_eq : ∀ y : PlaneCoord, y 1 ∈ I_s →
      FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y =
      FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀])) :
    FloerPatch ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ :=
  have hB_a_eq : (fun y : PlaneCoord => y + !₂[0, -c₀]) '' ball y₀ ρ = ball (y₀ + !₂[0, -c₀]) ρ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa only [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
    · intro hx
      refine ⟨x - !₂[0, -c₀], ?_, sub_add_cancel _ _⟩
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hsub : (x - !₂[0, -c₀]) - y₀ = x - (y₀ + !₂[0, -c₀]) := by abel
      rwa [hsub]
  { base := P.base
    dim := P.dim
    frame := P.frame
    region := (fun y : PlaneCoord => y + !₂[0, -c₀]) '' ball y₀ ρ
    isOpen_region := by rw [hB_a_eq]; exact isOpen_ball
    isCompact_closure := by
      rw [hB_a_eq]
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    inPatch := fun x hx => by
      rw [hB_a_eq, closure_ball _ hρ.ne'] at hx
      have hycl : x - !₂[0, -c₀] ∈ closure (ball y₀ ρ) := by
        rw [closure_ball _ hρ.ne', mem_closedBall, dist_eq_norm]
        rw [mem_closedBall, dist_eq_norm] at hx
        have hsub : (x - !₂[0, -c₀]) - y₀ = x - (y₀ + !₂[0, -c₀]) := by abel
        rwa [hsub]
      have hy1 := hball₁ (hBcl_sub hycl)
      have heq := hu_eq (x - !₂[0, -c₀]) hy1.2
      rw [sub_add_cancel] at heq
      change FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ x ∈
        (extChartAt T_a.I P.base).source
      rw [← heq]
      exact P.inPatch (subset_closure hy1.1) }

private theorem shiftedBallPatch_U_eq
    {T_a : FloerTarget}
    {p_a q_a p_b q_b : FloerEnd T_a}
    {path_a : FloerCylinderPath T_a p_a q_a} {map_a : FloerCylinderMap T_a p_a q_a}
    {k_a : ℕ} {δ_a : ℝ} {sm_a : path_a.admissible k_a δ_a}
    {path_b : FloerCylinderPath T_a p_b q_b} {map_b : FloerCylinderMap T_a p_b q_b}
    {k_b : ℕ} {δ_b : ℝ} {sm_b : path_b.admissible k_b δ_b}
    (P : FloerPatch ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (c₀ : ℝ) {I_s : Set ℝ} {y₀ : PlaneCoord} {ρ r₁ : ℝ} (hρ : 0 < ρ)
    (hball₁ : ball y₀ r₁ ⊆ P.region ∩ {y : PlaneCoord | y 1 ∈ I_s})
    (hBcl_sub : closure (ball y₀ ρ) ⊆ ball y₀ r₁)
    (hu_eq : ∀ y : PlaneCoord, y 1 ∈ I_s →
      FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y =
      FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
    {U : FloerColumns ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩}
    {U_a : FloerColumns ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩}
    (hU : P.WeakColumns P.uCoord U)
    (hU_a : (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).WeakColumns
      (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).uCoord U_a)
    (d : Fin 2) :
    ∀ᵐ y ∂volume.restrict (ball y₀ ρ), U d y = U_a d (y + !₂[0, -c₀]) := by
  let B : Set PlaneCoord := ball y₀ ρ
  have hBo : IsOpen B := isOpen_ball
  have hB_sub : B ⊆ P.region := fun y hy => (hball₁ (hBcl_sub (subset_closure hy))).1
  have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict B,
      P.frame (U d y) i = P.frame (U_a d (y + !₂[0, -c₀])) i := by
    intro i
    have hb := weakDeriv_mono' (U := B) hBo P.isOpen_region hB_sub (hU d i)
    have ha := hU_a d i
    have hfg : (fun y => (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).frame
        ((shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).uCoord (y + !₂[0, -c₀])) i)
        =ᵐ[volume.restrict B] (fun y => P.frame (P.uCoord y) i) := by
      filter_upwards [ae_restrict_mem hBo.measurableSet] with y hy
      have h1' := hu_eq y (hball₁ (hBcl_sub (subset_closure hy))).2
      show P.frame (extChartAt T_a.I P.base
        (FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))) i =
        P.frame (extChartAt T_a.I P.base
        (FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y)) i
      rw [h1']
    have hres := shift_weak_congr_eq hBo !₂[0, -c₀] rfl (planeDir d) hb ha hfg
    filter_upwards [hres] with y hy
    exact hy
  filter_upwards [ae_all_iff.mpr hcomp] with y hy
  exact P.frame.injective (funext hy)

private theorem shiftedBallPatch_V_eq
    {T_a : FloerTarget}
    {p_a q_a p_b q_b : FloerEnd T_a}
    {path_a : FloerCylinderPath T_a p_a q_a} {map_a : FloerCylinderMap T_a p_a q_a}
    {k_a : ℕ} {δ_a : ℝ} {sm_a : path_a.admissible k_a δ_a}
    {path_b : FloerCylinderPath T_a p_b q_b} {map_b : FloerCylinderMap T_a p_b q_b}
    {k_b : ℕ} {δ_b : ℝ} {sm_b : path_b.admissible k_b δ_b}
    (P : FloerPatch ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (c₀ : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {I_s : Set ℝ} {y₀ : PlaneCoord} {ρ r₁ : ℝ} (hρ : 0 < ρ)
    (hball₁ : ball y₀ r₁ ⊆ P.region ∩ {y : PlaneCoord | y 1 ∈ I_s})
    (hBcl_sub : closure (ball y₀ ρ) ⊆ ball y₀ r₁)
    (hu_eq : ∀ y : PlaneCoord, y 1 ∈ I_s →
      FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y =
      FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
    {ξ : FloerAlong ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩}
    {V : FloerColumns ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩}
    {V_a : FloerColumns ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩}
    (hV : P.WeakColumns (P.vCoord (fun y => ψ (y 1) • ξ (y - !₂[0, c₀]))) V)
    (hV_a : (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).WeakColumns
      ((shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).vCoord ξ) V_a)
    (d : Fin 2) :
    ∀ᵐ y ∂volume.restrict (ball y₀ ρ),
      V d y = ψ (y 1) • V_a d (y + !₂[0, -c₀]) +
        (if d = 1 then deriv ψ (y 1) •
          (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).vCoord ξ (y + !₂[0, -c₀]) else 0) := by
  let B : Set PlaneCoord := ball y₀ ρ
  have hBo : IsOpen B := isOpen_ball
  have hB_sub : B ⊆ P.region := fun y hy => (hball₁ (hBcl_sub (subset_closure hy))).1
  have hcomp : ∀ i : Fin P.dim, ∀ᵐ y ∂volume.restrict B,
      P.frame (V d y) i =
        P.frame (ψ (y 1) • V_a d (y + !₂[0, -c₀]) +
          (if d = 1 then deriv ψ (y 1) •
            (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).vCoord ξ (y + !₂[0, -c₀]) else 0)) i := by
    intro i
    have hb := weakDeriv_mono' (U := B) hBo P.isOpen_region hB_sub (hV d i)
    have ha := hV_a d i
    refine shift_weak_mul_eq hBo c₀ rfl hψ d hb ha ?_ ?_
    · filter_upwards [ae_restrict_mem hBo.measurableSet] with y hy
      have hlift := hu_eq y (hball₁ (hBcl_sub (subset_closure hy))).2
      have hsh : y - !₂[0, c₀] = y + !₂[0, -c₀] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
      show ψ (y 1) * P.frame (FloerCylinderInput.toCoords ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩
          P.base (FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]))
          (ξ (y + !₂[0, -c₀]))) i =
        P.frame (FloerCylinderInput.toCoords ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩
          P.base (FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y)
          (ψ (y 1) • ξ (y - !₂[0, c₀]))) i
      rw [hsh, _root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, hlift]
      rfl
    · filter_upwards with y
      have hfr : ∀ v : T_a.E,
          (shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq).frame v = P.frame v := fun _ => rfl
      fin_cases d <;> simp [hfr, map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hcomp] with y hy
  exact P.frame.injective (funext hy)

private theorem local_derivFormula_on_tsupport
    {T_a : FloerTarget}
    {p_a q_a p_b q_b : FloerEnd T_a}
    {path_a : FloerCylinderPath T_a p_a q_a} {map_a : FloerCylinderMap T_a p_a q_a}
    {k_a : ℕ} {δ_a : ℝ} {sm_a : path_a.admissible k_a δ_a}
    {path_b : FloerCylinderPath T_a p_b q_b} {map_b : FloerCylinderMap T_a p_b q_b}
    {k_b : ℕ} {δ_b : ℝ} {sm_b : path_b.admissible k_b δ_b}
    (C_a : FloerConnectionData ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩)
    (C_b : FloerConnectionData ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (c₀ : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {I_s : Set ℝ} (hIo : IsOpen I_s) (hsupp : tsupport ψ ⊆ I_s)
    (hagree' : ∀ s ∈ I_s,
      path_b.H s = path_a.H (s - c₀) ∧
      path_b.J s = path_a.J (s - c₀) ∧
      ∀ t : FloerTime, map_b.u (t, s) = map_a.u (t, s - c₀))
    {ξ : FloerAlong ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩}
    {η : FloerForms ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩}
    (hweq : FloerWeakEquation C_a .trajectory ξ η)
    (P : FloerPatch ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (U V : FloerColumns ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩)
    (hUV : P.IsFirstJet (fun y => ψ (y 1) • ξ (y - !₂[0, c₀])) U V)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ P.region) (hts : y₀ 1 ∈ tsupport ψ) :
    ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧ B ⊆ P.region ∧
      ∀ᵐ y ∂volume.restrict B, ∀ v : PlaneCoord,
        FloerCylinderInput.toCoords ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ P.base
            (FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y)
            (ψ (y 1) • η (y - !₂[0, c₀]) v +
              commForm ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ ψ
                (fun y => ξ (y - !₂[0, c₀])) y v) =
          floerPrincipalValue C_b .trajectory P.base (floerTS y)
            (P.vCoord (fun y => ψ (y 1) • ξ (y - !₂[0, c₀])) y)
            (FloerColumns.atPoint (F := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩) U y)
            (FloerColumns.atPoint (F := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩) V y)
            (floerTS v) := by
  have hy₀I : y₀ 1 ∈ I_s := hsupp hts
  have hu_eq : ∀ y : PlaneCoord, y 1 ∈ I_s →
      FloerCylinderInput.liftMap ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩ y =
      FloerCylinderInput.liftMap ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩ (y + !₂[0, -c₀]) := by
    intro y hy
    have h0 : (y + !₂[0, -c₀]) 0 = y 0 := by simp
    have h1 : (y + !₂[0, -c₀]) 1 = y 1 - c₀ := by simp; ring
    change map_b.u ((y 0 : FloerTime), y 1) =
      map_a.u (((y + !₂[0, -c₀]) 0 : FloerTime), (y + !₂[0, -c₀]) 1)
    rw [h0, h1]
    exact (hagree' (y 1) hy).2.2 (y 0 : FloerTime)
  have hopen : IsOpen (P.region ∩ {y : PlaneCoord | y 1 ∈ I_s}) :=
    P.isOpen_region.inter (hIo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hy₀, hy₀I⟩
  let ρ : ℝ := r₁ / 2
  have hρ : 0 < ρ := by positivity
  let B : Set PlaneCoord := ball y₀ ρ
  have hBo : IsOpen B := isOpen_ball
  have hBcl_sub : closure B ⊆ ball y₀ r₁ := fun y hy =>
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (closure_ball_subset_closedBall hy))
      (by dsimp only [ρ]; linarith))
  have hB_sub : B ⊆ P.region := fun y hy => (hball₁ (hBcl_sub (subset_closure hy))).1
  let P_a := shiftedBallPatch P c₀ hρ hball₁ hBcl_sub hu_eq
  obtain ⟨⟨U_a, V_a, hjet_a⟩, hform_a⟩ := hweq P_a
  have hda := hform_a U_a V_a hjet_a
  have hU_eq := shiftedBallPatch_U_eq P c₀ hρ hball₁ hBcl_sub hu_eq hUV.1 hjet_a.1
  have hV_eq := shiftedBallPatch_V_eq P c₀ hψ hρ hball₁ hBcl_sub hu_eq hUV.2 hjet_a.2
  have hmp_B : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, -c₀]) (volume.restrict B)
      (volume.restrict P_a.region) := by
    have h1 := (measurePreserving_add_right (volume : Measure PlaneCoord) !₂[0, -c₀]).restrict_preimage_emb
      (Homeomorph.addRight !₂[0, -c₀]).measurableEmbedding P_a.region
    rwa [show (fun y : PlaneCoord => y + !₂[0, -c₀]) ⁻¹' P_a.region = B from
      Set.preimage_image_eq B (add_left_injective !₂[0, -c₀])] at h1
  have hda_B := hmp_B.quasiMeasurePreserving.ae hda
  refine ⟨B, hBo, mem_ball_self hρ, hB_sub, ?_⟩
  filter_upwards [hda_B, hU_eq 0, hU_eq 1, hV_eq 0, hV_eq 1,
    ae_restrict_mem hBo.measurableSet] with y hday hU0 hU1 hV0 hV1 hyB
  intro v
  have hyI : y 1 ∈ I_s := (hball₁ (hBcl_sub (subset_closure hyB))).2
  exact local_pointwise_shift_eq C_a C_b c₀ ψ ξ η P.base U_a V_a U V y
    (P.inPatch (subset_closure (hB_sub hyB))) (hu_eq y hyI)
    (hagree' (y 1) hyI).1 (hagree' (y 1) hyI).2.1
    hU0 hU1 (by simpa only [Fin.reduceEq, ↓reduceIte, add_zero] using hV0)
    (by simpa only [↓reduceIte] using hV1) hday v

/-- Exact weak-equation commutator under shifting by `c₀` and multiplying by a smooth axial
cutoff `ψ` with `tsupport ψ ⊆ I_s` (where `x_b` agrees with `x_a` shifted by `c₀`). -/
theorem floerWeakEquation_shiftCutoff
    {x_a x_b : FloerOperatorDatum}
    (ht : x_a.raw.target = x_b.raw.target)
    (C_a : FloerConnectionData x_a.raw) (C_b : FloerConnectionData x_b.raw)
    (c₀ : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {I_s : Set ℝ} (hIo : IsOpen I_s) (hsupp : tsupport ψ ⊆ I_s)
    (hagree : ∀ s ∈ I_s,
      HEq (x_b.raw.path.H s) (x_a.raw.path.H (s - c₀)) ∧
      HEq (x_b.raw.path.J s) (x_a.raw.path.J (s - c₀)) ∧
      ∀ t : FloerTime, HEq (x_b.raw.map.u (t, s)) (x_a.raw.map.u (t, s - c₀)))
    {ξ : FloerAlong x_a.raw} {η : FloerForms x_a.raw}
    (hξ_loc : x_a.raw.IsLocalSobolev x_a.raw.k ξ)
    (hk_le : x_b.raw.k ≤ x_a.raw.k)
    (hweq : FloerWeakEquation C_a .trajectory ξ η) :
    let ξ_s : FloerAlong x_b.raw := fun y => ht ▸ ξ (y - !₂[0, c₀])
    let ξ_b : FloerAlong x_b.raw := fun y => ψ (y 1) • ξ_s y
    let η_b : FloerForms x_b.raw := fun y =>
      ψ (y 1) • (ht ▸ η (y - !₂[0, c₀])) + commForm x_b.raw ψ ξ_s y
    FloerWeakEquation C_b .trajectory ξ_b η_b := by
  cases x_a with | mk raw_a w_a =>
  cases x_b with | mk raw_b w_b =>
  cases raw_a with | mk T_a p_a q_a path_a map_a k_a δ_a sm_a =>
  cases raw_b with | mk T_b p_b q_b path_b map_b k_b δ_b sm_b =>
  dsimp only at ht hagree hξ_loc hk_le hweq ⊢
  subst ht
  let X_a : FloerCylinderInput := ⟨T_a, p_a, q_a, path_a, map_a, k_a, δ_a, sm_a⟩
  let X_b : FloerCylinderInput := ⟨T_a, p_b, q_b, path_b, map_b, k_b, δ_b, sm_b⟩
  let ξ_s : FloerAlong X_b := fun y => ξ (y - !₂[0, c₀])
  let ξ_b : FloerAlong X_b := fun y => ψ (y 1) • ξ_s y
  let η_b : FloerForms X_b := fun y => ψ (y 1) • η (y - !₂[0, c₀]) + commForm X_b ψ ξ_s y
  have hagree' : ∀ s ∈ I_s,
      path_b.H s = path_a.H (s - c₀) ∧
      path_b.J s = path_a.J (s - c₀) ∧
      ∀ t : FloerTime, map_b.u (t, s) = map_a.u (t, s - c₀) := fun s hs =>
    ⟨eq_of_heq (hagree s hs).1, eq_of_heq (hagree s hs).2.1, fun t => eq_of_heq ((hagree s hs).2.2 t)⟩
  have hξ_loc_b : X_b.IsLocalSobolev k_b ξ_b := by
    have hξ_kb : X_a.IsLocalSobolev k_b ξ := fun P j => by
      obtain ⟨G, hG⟩ := hξ_loc P j
      exact ⟨G, fun ab hab => hG ab (by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega)⟩
    exact isLocalSobolev_shiftCutoff (X_a := X_a) (X_b := X_b) rfl rfl k_b c₀ hψ hIo hsupp
      (fun s hs t => (hagree' s hs).2.2 t) hξ_kb
  intro P
  refine ⟨firstJet_exists_of_isLocalSobolev ⟨X_b, w_b⟩ hξ_loc_b P, fun U V hUV => ?_⟩
  have hlocal : ∀ y₀ ∈ P.region, ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧ B ⊆ P.region ∧
      ∀ᵐ y ∂volume.restrict B, ∀ v : PlaneCoord,
        X_b.toCoords P.base (X_b.liftMap y) (η_b y v) =
          floerPrincipalValue C_b .trajectory P.base (floerTS y) (P.vCoord ξ_b y)
            (FloerColumns.atPoint (F := X_b) U y) (FloerColumns.atPoint (F := X_b) V y) (floerTS v) := by
    intro y₀ hy₀
    by_cases hts : y₀ 1 ∈ tsupport ψ
    · exact local_derivFormula_on_tsupport C_a C_b c₀ hψ hIo hsupp hagree' hweq P U V hUV hy₀ hts
    · exact local_derivFormula_off_tsupport C_b ψ ξ_s (fun y => η (y - !₂[0, c₀])) P U V hUV hy₀ hts
  -- Patch together the countable open cover of `P.region`
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  choose B hBo hyB hBsub hBae using fun y : P.region => hlocal y.1 y.2
  have hcov : P.region ⊆ ⋃ y : P.region, B y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩
  obtain ⟨s, hs_cnt, hscov⟩ := TopologicalSpace.isOpen_iUnion_countable B hBo
  have hae_s : ∀ᵐ y ∂volume.restrict (⋃ i ∈ s, B i), ∀ v : PlaneCoord,
      X_b.toCoords P.base (X_b.liftMap y) (η_b y v) =
        floerPrincipalValue C_b .trajectory P.base (floerTS y) (P.vCoord ξ_b y)
          (FloerColumns.atPoint (F := X_b) U y) (FloerColumns.atPoint (F := X_b) V y) (floerTS v) := by
    have h1 : ∀ i ∈ s, ∀ᵐ y : PlaneCoord, y ∈ B i → ∀ v : PlaneCoord,
        X_b.toCoords P.base (X_b.liftMap y) (η_b y v) =
          floerPrincipalValue C_b .trajectory P.base (floerTS y) (P.vCoord ξ_b y)
            (FloerColumns.atPoint (F := X_b) U y) (FloerColumns.atPoint (F := X_b) V y) (floerTS v) :=
      fun i _ => (ae_restrict_iff' (hBo i).measurableSet).mp (hBae i)
    rw [ae_restrict_iff' (MeasurableSet.biUnion hs_cnt fun i _ => (hBo i).measurableSet)]
    filter_upwards [(ae_ball_iff hs_cnt).mpr h1] with y hy hyU
    obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp hyU
    exact hy i his hyi
  exact ae_mono (Measure.restrict_mono (hcov.trans hscov.symm.subset) le_rfl) hae_s

end WeakEquationCommutator

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
