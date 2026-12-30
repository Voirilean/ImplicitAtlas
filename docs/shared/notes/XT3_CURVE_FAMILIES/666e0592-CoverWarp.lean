import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExit

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N T : Type} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N] [CompactSpace N]
    [IsManifold 𝓘(ℂ,ℂ) ω N] [TopologicalSpace T] [ChartedSpace ℂ T] [T2Space T] [CompactSpace T]
    [IsManifold 𝓘(ℂ,ℂ) ω T] {m n : ℕ} (S : Setup N n) (R : Setup T m)
    (t : S.B) (s : R.B)

omit [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N] in
theorem uc_target (i : Fin n) {z : ℂ} (hz : ‖z‖ < S.ρ) : z ∈ (S.uc i).target := by
  change z + -(-(chartAt ℂ (S.p i) (S.p i))) ∈ (chartAt ℂ (S.p i)).target
  rw [neg_neg]
  apply S.sub
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_right]
  exact hz.le

theorem warp_compatible (i : Fin n) (j : Fin m) (hρ : R.ρ = S.ρ)
    (he : s.val j = t.val i) {x : T} (hx : x ∈ R.D j) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib R s => show Fib S t from (S.uc i).symm (R.uc j y)) x := by
  have h : ∀ y ∈ R.D j,
      (S.psi t (.inr i)).symm (R.psi s (.inr j) y) = (S.uc i).symm (R.uc j y) ∧
      R.psi s (.inr j) y ∈ (S.psi t (.inr i)).target := by
    intro y hy
    have ht : ‖R.uc j y‖ < S.ρ := hρ ▸ hy.2
    have hw : R.psi s (.inr j) y = S.Psi (t.val i) (t.property i) (R.uc j y) := by
      change W R.a (s.val j) (R.uc j y) = W S.a (t.val i) (R.uc j y)
      rw [he,show R.a = S.a by unfold a;rw [hρ]]
    rw [hw]
    have hm : R.uc j y ∈ (S.Psi (t.val i) (t.property i)).source := ht
    have he' := (S.Psi (t.val i) (t.property i)).left_inv hm
    refine ⟨congrArg (S.uc i).symm he', (S.Psi (t.val i) (t.property i)).map_source hm,?_⟩
    change (S.Psi (t.val i) (t.property i)).symm (S.Psi (t.val i) (t.property i) (R.uc j y)) ∈ (S.uc i).target
    rw [he']
    exact uc_target S i ht
  have h1 := R.psi_contMDiffAt (𝕜 := ℂ) (n := ω) s (.inr j) hx
  have h2 := S.psi_symm_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inr i) (h x hx).2
  refine (h2.comp (show Fib R s from x) h1).congr_of_eventuallyEq ?_
  filter_upwards [(R.psi s (.inr j)).open_source.mem_nhds hx] with y hy
  exact (h y hy).1.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
