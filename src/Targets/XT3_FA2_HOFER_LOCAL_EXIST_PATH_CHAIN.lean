import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST_PATH_CHAIN :
    ∀ (rel : unitInterval → unitInterval → Prop),
      (∀ s t u, rel s t → rel t u → rel s u) →
      (∀ a, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
        ∀ s ∈ U, ∀ t ∈ U, rel s t) →
      rel 0 1 :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic.proved
