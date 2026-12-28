import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST_WEIGHT :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ δ' : ℝ),
      0 < δ' → δ' ≤ δ →
      ∀ (m base : FloerModelledDatum T p q k δ)
        (m' base' : FloerModelledDatum T p q k δ'),
        m'.stage.path = m.stage.path → m'.stage.map = m.stage.map →
        base'.stage.path = base.stage.path → base'.stage.map = base.stage.map →
        FloerTransport m' base' → Nonempty (FloerTransport m base) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.proved
