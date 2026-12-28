import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff

theorem verify_XT3_FA2_HOFER_LOCAL_EXIST_SMOOTH :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (s : FloerStage T p q k δ R),
      Nontrivial T.E →
      ∃ (U : FloerCylinderMap T p q) (_ : U.weighted k δ)
        (γ : unitInterval → FloerStage T p q k δ R),
        @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
          (FloerStage.standard T p q k δ R) γ ∧
        (γ 0).path = s.path ∧ (γ 0).map = s.map ∧
        (γ 1).path = s.path ∧ (γ 1).map = U ∧
        floerRelativeClass U = floerRelativeClass s.map ∧
        (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true)) ∧
        (∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
          U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.proved
