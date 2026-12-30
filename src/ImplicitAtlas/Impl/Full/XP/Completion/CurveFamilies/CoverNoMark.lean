import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTarget
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCfg

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

theorem identify_mark (j : Fin r) :
    i.lift ((C.Q b).f (show Fib C.S (C.t b) from C.q j)) = q j := by
  have he : (C.obj b).val.curve.ν ((C.Q b).f (show Fib C.S (C.t b) from C.q j)) =
      (C.obj b).val.mark j := Subtype.ext (C.ν_mark b j).2
  exact (i.hom_ν _).symm.trans ((congrArg i.hom he).trans (i.hom_mark j))

theorem neck_avoids (j : {e : Fin C.δ // C.σ b e ≠ 0})
    {z : ℂ} (hz : z ∈ ((C.Q b).h j).source) (l : Fin r) :
    (C.Q b).h j z ≠ (C.Q b).f (show Fib C.S (C.t b) from C.q l) := by
  intro h
  rw [(C.Q b).h_source] at hz
  obtain ⟨h1,h2⟩ := hz
  obtain ⟨_,hf⟩ := Nrm.flip_lt C.H j h1
  have hq := (C.ν_mark b l).1
  by_cases h3 : C.ρ / 2 < ‖z‖
  · rw [(C.Q b).h_true j z h3 h2] at h
    have he := (C.Q b).f.injOn ((C.Q b).outer_true C.H j h3 h2 true) hq h
    exact C.q_disc l (j.val,true) ⟨z,mem_closedBall_zero_iff.mpr h2.le,he⟩
  by_cases h4 : C.ρ / 2 < ‖C.σ b j.val / z‖
  · have hh := (C.Q b).h_false j _ h4 hf
    rw [div_div_cancel₀ j.property] at hh
    rw [hh] at h
    have he := (C.Q b).f.injOn ((C.Q b).outer_true C.H j h4 hf false) hq h
    exact C.q_disc l (j.val,false) ⟨_,mem_closedBall_zero_iff.mpr hf.le,he⟩
  exact (C.Q b).middle j z h1 (le_of_not_gt h3) (le_of_not_gt h4)
    (h.symm ▸ (C.Q b).f.map_source hq)

theorem neck_no_mark (j : {e : Fin C.δ // C.σ b e ≠ 0})
    {z : ℂ} (hz : z ∈ ((C.Q b).h j).source) :
    i.lift ((C.Q b).h j z) ∉ Set.range q := by
  rintro ⟨l,h⟩
  exact neck_avoids C b j hz l (i.lift.toEquiv.injective
    (h.symm.trans (identify_mark C b i l).symm))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
