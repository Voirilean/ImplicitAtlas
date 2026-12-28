import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_LOOP :
    (∀ h : FamilyDet.PathLifting, FloerOrientationCoherent h) →
    (∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m m' : FloerModelledDatum T p q k δ) (t : FloerTransport m m'),
        ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm) →
    (∀ h : FamilyDet.PathLifting, FloerTransportPathIndependent h) →
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
      t.orientation h = LinearEquiv.refl ℤ m.orientation :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality.proved
