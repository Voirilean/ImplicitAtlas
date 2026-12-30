import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowManifold

/-! Reorder the coordinates of the exceptional chart and translate passive parameters. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def rotate (b : E) : Plane E ≃ₜ (ℂ × ℂ × E) where
  toFun x := (x.2.1,x.2.2,x.1 - b)
  invFun y := (y.2.2 + b,y.1,y.2.1)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
  continuous_toFun := continuous_snd.fst.prod_mk
    (continuous_snd.snd.prod_mk (continuous_fst.sub continuous_const))
  continuous_invFun := (continuous_snd.snd.add continuous_const).prod_mk
    (continuous_fst.prod_mk continuous_snd.fst)

def origin (b : E) : (ℂ × E) ≃ₜ (ℂ × E) where
  toFun x := (x.1,x.2 - b)
  invFun y := (y.1,y.2 + b)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prod_mk (continuous_snd.sub continuous_const)
  continuous_invFun := continuous_fst.prod_mk (continuous_snd.add continuous_const)

theorem rotate_hol (b : E) : ContDiff ℂ ω (rotate b) :=
  contDiff_snd.fst.prod (contDiff_snd.snd.prod (contDiff_fst.sub contDiff_const))

theorem rotate_inv (b : E) : ContDiff ℂ ω (rotate b).symm :=
  (contDiff_snd.snd.add contDiff_const).prod (contDiff_fst.prod contDiff_snd.fst)

theorem origin_hol (b : E) : ContDiff ℂ ω (origin b) :=
  contDiff_fst.prod (contDiff_snd.sub contDiff_const)

theorem origin_inv (b : E) : ContDiff ℂ ω (origin b).symm :=
  contDiff_fst.prod (contDiff_snd.add contDiff_const)

variable {D X W : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace D X] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {a : PartialHomeomorph X E} {L : E ≃ₜ W}

theorem changed (ha : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ω a a.source) (hL : ContDiff ℂ ω L) :
    ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ (a.transHomeomorph L) (a.transHomeomorph L).source :=
  fun _ h => (contMDiffAt_real (hL.contMDiff.contMDiffAt.comp _
    (ha.contMDiffAt (a.open_source.mem_nhds h)))).contMDiffWithinAt

theorem changed_inv (ha : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,D) ω a.symm a.target)
    (hL : ContDiff ℂ ω L.symm) :
    ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ (a.transHomeomorph L).symm (a.transHomeomorph L).target :=
  fun _ h => (contMDiffAt_real ((ha.contMDiffAt (a.open_target.mem_nhds h)).comp _
    hL.contMDiff.contMDiffAt)).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
