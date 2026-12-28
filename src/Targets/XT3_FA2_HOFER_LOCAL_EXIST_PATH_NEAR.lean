import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST_PATH_NEAR :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (γ : unitInterval → FloerStage T p q k δ R),
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ →
      ∀ a : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
        ∀ s ∈ U, ∀ t ∈ U, ∀ (m m' : FloerModelledDatum T p q k δ),
          m.stage.path = (γ s).path → m.stage.map = (γ s).map →
          m'.stage.path = (γ t).path → m'.stage.map = (γ t).map →
          Nonempty (FloerTransport m m') :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic.proved
