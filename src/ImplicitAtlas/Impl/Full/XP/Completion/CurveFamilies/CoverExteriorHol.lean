import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverOuterMap
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverActive
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverLocalAnalytic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)
variable {φ : Fin n → MarkIndex C D} {b : C.B} {t : Fin C.δ → Fin d → ℂ} {z : R.B}
  (h : fitted C R g β α φ) (ha : assigned C R β α b t z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {U : Set M} {a : Site C → Fin d → ℂ → M}
    {f : PartialHomeomorph M A.val.curve.N}
    {L : A.val.curve.N → M}
    (hf : cap_record C f g U a)
    (hl : EqOn L f.symm f.target)
    (hl' : ∀ k w, w ∈ (g k).source → L (g k w) = tip C D a k w)

include h ha hf hl in
theorem regular_exterior {x : A.val.curve.N} (hx : x ∈ f.target) :
    schlicht (fun y : Fib R.S (R.t z) => L y) x := by
  have hu : f.symm x ∈ U := by rw [← hf.1];exact f.map_target hx
  have he : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) x := by
    apply exit_unshifted C R g β α h ha
    intro i w hw hwx
    let k := schifferIndex C D i
    have hm : w ∈ cap (exponent C D k) (limitRadius C k.1) := by
      unfold k
      rw [shift_degree]
      change w ^ 1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
      rw [pow_one,mem_ball_zero_iff]
      linarith [C.H.pos]
    have hc := ((hf.2.2.2.2.1 _ hu k w hm).mp ((f.right_inv hx).trans hwx.symm)).1.2.1
    change C.ρ/2 < ‖w ^ exponent C D (schifferIndex C D i)‖ at hc
    rw [shift_degree,pow_one] at hc
    exact not_le_of_gt hc hw
  have hei : schlicht (fun y : Fib R.S (R.t z) => show A.val.curve.N from y) x :=
    ⟨he,univ,univ_mem,fun _ _ _ _ h => h⟩
  have hes : schlicht f.symm x := ⟨hf.2.2.1.contMDiffAt
    (f.open_target.mem_nhds hx),_,f.open_target.mem_nhds hx,f.symm.injOn⟩
  apply local_agree (local_compose hei hes)
  filter_upwards [f.open_target.mem_nhds hx] with y hy
  exact hl hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
