import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPaneHol

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [T2Space T] [CompactSpace T]
    [IsManifold 𝓘(ℂ,ℂ) ω T] {m : ℕ} (S : Setup T m) (t : S.B) {x : T}

/-- A zero Schiffer parameter leaves the identity analytic even at the chosen centre. -/
theorem exit_fibre (h : ∀ j, x ∈ S.K j → t.val j = 0) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y : Fib S t => show T from y) x := by
  by_cases ho : x ∈ S.O
  · have hx : x ∈ (S.psi t (.inl x)).source := ⟨mem_chart_source ℂ x,ho⟩
    have h1 := S.psi_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inl x) hx
    have h2 := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
    have h3 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
        (fun y : Fib S t => (chartAt ℂ x).symm (S.psi t (.inl x) y)) x :=
      h2.comp (show Fib S t from x) h1
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(S.psi t (.inl x)).open_source.mem_nhds hx] with y hy
    exact ((S.psi t (.inl x)).left_inv hy).symm
  obtain ⟨j,hj⟩ := S.mem_K_of_not_mem_O ho
  have hx : x ∈ (S.psi t (.inr j)).source := S.K_sub_D j hj
  have h1 := S.psi_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inr j) hx
  have he : ∀ z, (S.psi t (.inr j)).symm z = (S.uc j).symm z := by
    intro z
    change (S.uc j).symm (z + t.val j * kap S.a z) = _
    rw [h j hj,zero_mul,add_zero]
  have hx' : S.psi t (.inr j) x ∈ (S.uc j).target := by
    have hv := ((S.psi t (.inr j)).map_source hx).2
    change S.psi t (.inr j) x + t.val j * kap S.a (S.psi t (.inr j) x) ∈
      (S.uc j).target at hv
    rwa [h j hj,zero_mul,add_zero] at hv
  have h2 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (S.uc j).symm (S.psi t (.inr j) x) :=
    window_hol (S.p j) hx'
  refine (h2.comp (show Fib S t from x) h1).congr_of_eventuallyEq ?_
  filter_upwards [(S.psi t (.inr j)).open_source.mem_nhds hx] with y hy
  exact ((S.psi t (.inr j)).left_inv hy).symm.trans (he _)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
