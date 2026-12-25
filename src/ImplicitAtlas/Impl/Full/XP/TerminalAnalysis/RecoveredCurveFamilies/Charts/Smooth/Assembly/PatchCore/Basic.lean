import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

/-!
# Projections of a restricted patch core

The fields of `PatchCore.restrict`, stated as equations for use in the assembly of curve patches.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

variable {g n : ℕ} (Pc : PatchCore g n) (V : Set Pc.B) (hV : IsOpen V) (hVc : Pc.centre ∈ V)
  (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V)

theorem PatchCore.restrict_toCurveFamilyData :
    (Pc.restrict V hV hVc hinv).toCurveFamilyData =
      restrictData Pc.toCurveFamilyData V hV := rfl

theorem PatchCore.restrict_G : (Pc.restrict V hV hVc hinv).G = Pc.G := rfl

/-- The restriction keeps the fibre over the centre. -/
theorem PatchCore.restrict_obj_centre :
    (Pc.restrict V hV hVc hinv).obj (Pc.restrict V hV hVc hinv).centre = Pc.obj Pc.centre := rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
