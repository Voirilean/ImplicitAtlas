import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_MODELS :
    (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
        ∃ m : FloerSourceModel x W, m.choice = c) ∧
    (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
      ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace Y ∧
        ∃ m : FloerTargetModel x Y, m.choice = c) ∧
    (∀ (x : FloerOperatorDatum) (W₁ W₂ : Type) [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
      [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
      (m₁ : FloerSourceModel x W₁) (m₂ : FloerSourceModel x W₂),
      ∃! e : W₁ ≃L[ℝ] W₂, m₁.Compares m₂ e) ∧
    (∀ (x : FloerOperatorDatum) (Y₁ Y₂ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      (m₁ : FloerTargetModel x Y₁) (m₂ : FloerTargetModel x Y₂),
      ∃! e : Y₁ ≃L[ℝ] Y₂, m₁.Compares m₂ e) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.proved
