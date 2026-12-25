import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Solve.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.VectorCohomology.Basic

/-!
# Existence of local classifying maps at a smooth Kodaira–Spencer injective fibre

Kodaira–Spencer completeness theorem (Acta Math. 100 (1958)), in the form used for families of
stable marked curves: if the fibre of `F` over `b` is smooth and the Kodaira–Spencer map at `b` is
injective, then every family `Q` with a fibre isomorphic to it is locally classified by `F`.

The nonlinear Cousin problem is solved under a bounded generation statement for the first
cohomology of vector fields vanishing at the marked points, and that statement holds by
Riemann–Roch.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- A Kodaira–Spencer injective family with smooth fibre over `b` locally classifies every family
with an isomorphic fibre. -/
theorem exists_classification :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e) :=
  fun g n hg F b hn hks Q c e =>
    classification_of_h1_bound g n hg F b hn hks vector_h1_bound Q c e

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
