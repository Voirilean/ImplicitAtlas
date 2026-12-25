import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Unique
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_unique :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b), stableRange g n → KSInjective F b →
    ∀ x : NodalLinear.Sol D, D.Adm x → D.Hom x → D.ZeroSol x :=
  fun g n F b D hst hks x hadm hh => NodalLinear.injective D hst hks x hadm hh

end
