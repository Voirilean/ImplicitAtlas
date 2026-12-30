import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverBandSide
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPaneHol
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeNeck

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
  (j : {e : Fin C.δ // C.σ b e ≠ 0})

include i in
theorem punctured (e : Fin C.δ) : C.σ b e ≠ 0 := by
  apply Bridge.nonzero C e b
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  intro y hy
  have h : i.hom y ∈ sphere.nodes := (i.mem_nodes_iff y).mpr hy
  rw [sphere_no_nodes] at h
  exact h

def edge (e : Fin C.δ) : {e : Fin C.δ // C.σ b e ≠ 0} := ⟨e,punctured C b i e⟩

theorem axis_outer (v : Bool) {z : ℂ} (ha : C.ρ/2 < ‖z‖) (hb : ‖z‖ < C.ρ) :
    axis C b i j v z = pane C b i (Sum.inr (Sum.inl (j.val,v))) z := by
  have he : (nodeChart C.S (C.br (j.val,v))).symm z = (window (C.br (j.val,v))).symm z := by
    rw [nodeChart_symm,window_inv]
  change i.lift ((C.Q b).h j (if v then z else C.σ b j.val / z)) =
    i.lift ((C.Q b).f (show Fib C.S (C.t b) from (window (C.br (j.val,v))).symm z))
  rw [← he]
  cases v
  · exact congrArg i.lift ((C.Q b).h_false j _ ha hb)
  exact congrArg i.lift ((C.Q b).h_true j _ ha hb)

theorem axis_boundary (v : Bool) {z : ℂ} (hz : ‖z‖ = C.ρ/2) :
    axis C b i j v z ∉ backdrop C b i '' screen C := by
  have hlo := band_lo C b j
  have hw : z ∈ band C b j := ⟨hlo.trans_eq hz.symm,by linarith [C.H.pos]⟩
  have hz' : ‖C.σ b j.val / z‖ ≤ C.ρ/2 := by
    rw [norm_div,hz,div_le_iff₀ (half_pos C.H.pos)]
    nlinarith [C.hσ b j.val]
  rintro ⟨x,hx,he⟩
  have hm : (C.Q b).h j (if v then z else C.σ b j.val / z) ∈ (C.Q b).f.target := by
    have h := (C.Q b).f.map_source (screen_sub C b hx)
    exact (i.lift.toEquiv.injective he) ▸ h
  cases v
  · have hs := band_recip C b j hw
    exact (C.Q b).middle j _ hs.1 hz' (by rw [div_div_cancel₀ j.property,hz]) hm
  exact (C.Q b).middle j z hw.1 hz.le hz' hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
