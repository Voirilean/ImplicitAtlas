import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Vertical
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PassiveNodes

/-! Normalization of a product family with arbitrary disjoint analytic sections. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable {m : ℕ}
  (σ : Fin m → base F hg U → total F hg U)
  (hσ : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (σ i))
  (hs : ∀ i b, proj F hg U (σ i b) = b)
  (hd : ∀ b, Function.Injective (fun i => σ i b))

def family : AN.NodalCurveFamily (base F hg U) (total F hg U) m where
  proj := proj F hg U
  mark := σ
  mark_section := hs
  distinct := hd
  proj_continuous := (proj_hol F hg U).continuous
  mark_continuous i := (hσ i).continuous

def liftFibre (b : base F hg U) :
    ↥(F.F.fibre (oldBase F hg U b)) ≃ₜ ↥((family F hg U σ hσ hs hd).fibre b) :=
  fibreHomeo (totalChange hg r) U (baseChange hg r) F.F.proj b

def fnorm (b : base F hg U) :
    AN.FibreNormalization (family F hg U σ hσ hs hd)
      𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r)) b where
  surface := (F.geom.norm (oldBase F hg U b)).surface
  ν := liftFibre F hg U σ hσ hs hd b ∘ (F.geom.norm (oldBase F hg U b)).ν
  continuous := (liftFibre F hg U σ hσ hs hd b).continuous.comp (F.geom.norm _).continuous
  onto := (liftFibre F hg U σ hσ hs hd b).surjective.comp (F.geom.norm _).onto
  unique_lift z w h h' := (F.geom.norm _).unique_lift z w ((regular F hg U _).mp h)
    ((liftFibre F hg U σ hσ hs hd b).injective h')
  two_lifts := by
    intro p hp
    obtain ⟨x,rfl⟩ := (liftFibre F hg U σ hσ hs hd b).surjective p
    obtain ⟨z,w,hw,h⟩ := (F.geom.norm _).two_lifts x (fun h' => hp ((regular F hg U _).mpr h'))
    exact ⟨z,w,hw,fun q => (liftFibre F hg U σ hσ hs hd b).injective.eq_iff.trans (h q)⟩
  smooth := contMDiff_real (nu_hol F hg U b)
  vertical z v := vertical_nu F hg U b z v
  immersion z := immersion_nu F hg U b z
  spans z h v hv := spans_nu F hg U b z h v hv

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
