import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Passive
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MapProper

/-! Lift the normalization at a fixed value of the passive parameters. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

def oldBase (b : base F hg U) := left (baseChange hg r) U b
def oldTotal (x : total F hg U) := left (totalChange hg r) U x

def nu (b : base F hg U) (z : (F.geom.norm (oldBase F hg U b)).surface.carrier) :
    total F hg U :=
  join (totalChange hg r) U ((F.geom.norm (oldBase F hg U b)).ν z).val
    (right (baseChange hg r) U b)

theorem nu_hol (b : base F hg U) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+r)) ω (nu F hg U b) :=
  join_hol (totalChange hg r) U (F.holNorm _) contMDiff_const

theorem dnu (b : base F hg U) (z : (F.geom.norm (oldBase F hg U b)).surface.carrier)
    (v : ℂ) :
    (show TotalModel g (n+r) from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g (n+r)) (nu F hg U b) z v) =
      totalChange hg r (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n)
        (fun q => ((F.geom.norm (oldBase F hg U b)).ν q).val) z v,0) := by
  rw [derive (nu_hol F hg U b)]
  have h := F.holNorm (oldBase F hg U b)
  refine (djoin (totalChange hg r) U h
    (contMDiff_const (c := right (baseChange hg r) U b)) z v).trans ?_
  rw [mfderiv_const]
  exact congrArg (fun t : TotalModel g n => totalChange hg r (t,0)) (derive h z v).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
