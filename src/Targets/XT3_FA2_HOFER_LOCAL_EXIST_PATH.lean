import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST_PATH :
    (∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃)) →
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (γ : unitInterval → FloerStage T p q k δ R),
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ →
      ∀ (m m' : FloerModelledDatum T p q k δ),
        m.stage.path = (γ 0).path → m.stage.map = (γ 0).map →
        m'.stage.path = (γ 1).path → m'.stage.map = (γ 1).map →
        Nonempty (FloerTransport m m') :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path.proved
