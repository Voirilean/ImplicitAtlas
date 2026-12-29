import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjSplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT` ([FH93, Prop. 9]; Pardon §C.7)

Decomposes `FloerGluingPreglueDefect` into two independent flat pointwise-in-`x` sub-goals:

1. `FloerGluingPreglueDefectOutside` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_OUTSIDE`):
   For each fixed kernel element `x ∈ K₁ × K₂`, at long necks the preglued defect
   `stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)` admits a representative `η`
   vanishing outside the gluing neck (`2 < |y 1| → η y = 0`).
2. `FloerGluingPreglueDefectDecay` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_DECAY`):
   For each fixed kernel element `x ∈ K₁ × K₂` and tolerance `ε > 0`, at long necks any
   representative `η` of the preglued defect has `gluingNeckTubeExpr d A η` in `W^{k,2}` on
   `gluingNeckBox` with `gluingNeckFormNorm d A η ≤ ε`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- Subgoal 1: For each fixed `x ∈ K₁ × K₂`, at long necks the preglued defect admits a
representative vanishing outside the gluing neck `|s| ≤ 2`. -/
def FloerGluingPreglueDefectOutside : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L),
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
            d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
            (∀ y : PlaneCoord, 2 < |y 1| → η y = 0)

/-- Subgoal 2: For each fixed `x ∈ K₁ × K₂` and `ε > 0`, at long necks any representative `η` of
the preglued defect has `gluingNeckTubeExpr d A η ∈ W^{k,2}(gluingNeckBox)` with neck norm at most
`ε`. -/
def FloerGluingPreglueDefectDecay : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
      (ε : ℝ), 0 < ε →
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
            d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η →
            IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) ∧
            gluingNeckFormNorm d A η ≤ ε

end ImplicitAtlas.Full.EL

end
