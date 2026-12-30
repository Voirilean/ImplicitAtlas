import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ExtraChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tube
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowHol

/-! Blow up the old section at zero parameter on the product family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} {F : CurveFamilyData g n}
variable {a : F.B} {i : Fin n}
namespace Tube
variable (S : Tube F a i) (hg : stableRange g n)

abbrev Old := Move.T F hg S.V S.U
abbrev Base := Move.B F hg S.V S.U

def drop : S.Old hg → F.T := forget F hg S.V S.U
def basePt : S.Base hg → F.B := loc F hg S.V S.U
def value (b : S.Base hg) : ℂ := coord F hg S.V S.U b 0
def project := Pad.proj (res F S.V) hg S.U

theorem base_mem (b : S.Base hg) : S.basePt hg b ∈ S.V := loc_mem F hg S.V S.U b

theorem value_hol : ContMDiff 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,ℂ) ω (S.value hg) :=
  coord_hol F hg S.V S.U 0

theorem proj_hol :
    ContMDiff 𝓘(ℂ,TotalModel g (n+1)) 𝓘(ℂ,BaseModel g (n+1)) ω (S.project hg) :=
  Pad.proj_hol (res F S.V) hg S.U

theorem drop_hol : ContMDiff 𝓘(ℂ,TotalModel g (n+1)) 𝓘(ℂ,TotalModel g n) ω (S.drop hg) :=
  forget_hol F hg S.V S.U

def window : Window (S.Old hg) where
  D := S.drop hg ⁻¹' S.φ.source
  opened := S.φ.open_source.preimage (S.drop_hol hg).continuous
  z x := (S.φ (S.drop hg x)).2
  w := S.value hg ∘ S.project hg
  hz := (S.φ.continuousOn.comp (S.drop_hol hg).continuous.continuousOn (fun _ h => h)).snd
  hw := ((S.value_hol hg).comp (S.proj_hol hg)).continuous.continuousOn
  c := S.c ∘ S.drop hg
  hc := S.cont.comp (S.drop_hol hg).continuous
  outside x h := ((S.drop_hol hg) x).continuousAt.tendsto.eventually (S.outside _ h)
  inside x h hz := by
    have e := (S.center.2 _ h).mp hz
    have hc : ∀ᶠ y in 𝓝 (S.drop hg x), S.c y = 1 := by
      rw [e]
      exact S.section_one _ (S.base_mem hg (S.project hg x))
    exact ((S.drop_hol hg) x).continuousAt.tendsto.eventually hc

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
