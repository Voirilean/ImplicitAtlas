import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Basic

/-!
# Properness of the isomorphism functor for nodal families

Deligne–Mumford, Theorem (1.11): near `b` the graph of every fibre isomorphism lies in a given
neighbourhood of the graph of some automorphism of the central fibre.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper

theorem isom_proper_nodal : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
      (∀ γ, IsOpen (W γ)) →
      (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
      ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
        ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
            ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ :=
  Assembly.isom_proper_of_limit NoCollapse.smooth_points_limit

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper
