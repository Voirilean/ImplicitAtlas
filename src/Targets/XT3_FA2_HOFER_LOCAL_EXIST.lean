import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST :
    (∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃)) →
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (base m : FloerModelledDatum T p q k δ),
      floerRelativeClass m.stage.map = floerRelativeClass base.stage.map →
        Nonempty (FloerTransport m base) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.proved
