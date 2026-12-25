import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Unique
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_unique {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
    (hg : stableRange g n) (hKS : KSInjective F b) (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) :
    D.ZeroSol x :=
  homogeneous_unique D hg hKS x hadm hh
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
