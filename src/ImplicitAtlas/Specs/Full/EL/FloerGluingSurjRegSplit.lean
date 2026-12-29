import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjSplit

/-!
# Regularized flat split specification for `XT3_FA2_HOFER_GLUE_LINEAR_SURJ` ([FH93, Prop. 9]; Pardon §C.7)

Fixes the missing neck `W^{k,2}` regularity hypothesis in `FloerGluingRightInv` (where
`gluingNeckFormNorm` evaluates `chartSobolevNormVec gluingNeckBox k 2`, which degenerates to `0`
outside `W^{k,2}`) by adding `IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η)` as:

1. an explicit conclusion in `FloerGluingPreglueDefectReg` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_REG`),
2. an explicit hypothesis in `FloerGluingRightInvReg` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_RINV_REG`).
-/

open scoped Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- Subgoal 1 (regularized): Preglued kernel elements have arbitrarily small neck-supported defect
under `stabilizedValue d.glued.op L₃` at sufficiently long necks, with explicit `W^{k,2}`
regularity on `gluingNeckBox` in tube coordinates. -/
def FloerGluingPreglueDefectReg : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (δ_err : ℝ), 0 < δ_err →
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
            ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
              d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
              (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) ∧
              IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) ∧
              gluingNeckFormNorm d A η ≤ δ_err * ‖x‖

/-- Subgoal 2 (regularized): At sufficiently long necks, `stabilizedValue d.glued.op L₃` is
surjective and admits a uniformly `L²`-bounded right inverse on neck-supported `(0, 1)`-forms
whose tube expression lies in `W^{k,2}(gluingNeckBox)`. -/
def FloerGluingRightInvReg : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          Function.Surjective (stabilizedValue d.glued.op L₃) ∧
          ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            d.glued.tgt.rel y η →
            (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
            IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) →
            ∃ w : Aux (C₁.n + C₂.n) × d.glued.W,
              stabilizedValue d.glued.op L₃ w = y ∧
              gluedL2NormSq d hL2 I w ≤ C * (gluingNeckFormNorm d A η) ^ 2

end ImplicitAtlas.Full.EL

end
