import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.Setup.Basic

/-! Simultaneous smoothing is a submersion at every KS-injective centre.
This uses the buffered linear Cousin theorem with zero overlap data and
arbitrary prescribed smoothings. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem onto (hg : stableRange g n) (hks : KSInjective F b) : Function.Surjective D.dτ := by
  intro s
  have huniq : ∀ x : BufferedCousin.Sol D, D.Adm x → D.Hom x → D.ZeroSol x := fun x hx hh =>
    BufferedCousin.homogeneous_unique D hg hks x hx hh
  let z : BufferedCousin.Dat D := ⟨fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,s⟩
  have hz : D.DatOk z := by
    refine ⟨fun _ _ => differentiableOn_const _,?_,fun _ _ =>
      ⟨differentiableOn_const _,differentiableOn_const _⟩,?_,?_⟩ <;> intros <;> simp [z]
  obtain ⟨x,_,h⟩ := CousinLinear.NodalLinear.solve D huniq (BufferedCousin.decompose_buffered D hg) z hz
  exact ⟨x.v,funext h.2.2.2⟩

def centred (v : BaseModel g n) : Fin D.δ → ℂ :=
  fun j => D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + v))

theorem centred_zero : centred D 0 = 0 := by
  ext j
  simp only [centred,add_zero,chart_symm_s0,D.hτb,Pi.zero_apply]

theorem hol : ContDiffAt ℂ ω (centred D) 0 := by
  rw [contDiffAt_pi]
  exact fun j => (analyticAt_τ_component D j).contDiffAt

theorem submersion (hg : stableRange g n) (hks : KSInjective F b) :
    Function.Surjective (fderiv ℂ (centred D) 0) := by
  intro s
  obtain ⟨v,hv⟩ := onto D hg hks s
  refine ⟨v,funext fun j => ?_⟩
  have h := (hol D).differentiableAt le_top
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j).hasFDerivAt.comp
    (0 : BaseModel g n) h.hasFDerivAt
  have hg' : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b :=
    ((D.hτ j).contMDiffAt (D.hVn.mem_nhds D.hbVn)).mdifferentiableAt le_top
  exact (congrArg (fun L : BaseModel g n →L[ℂ] ℂ => L v) hp.fderiv.symm).trans
    ((fderiv_centred D (D.τ j) hg' v).trans (congrFun hv j))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
