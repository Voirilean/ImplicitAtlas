import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverBuffered
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPull
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverNoMark

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


theorem enter_fibre {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [CompactSpace N] [T2Space N] [IsManifold 𝓘(ℂ,ℂ) ω N] {m : ℕ} (S : Setup N m)
    (t : S.B) {x : N} (ho : x ∈ S.O) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y : N => show Fib S t from y) x := by
  have hs : x ∈ (S.psi t (.inl x)).source := ⟨mem_chart_source ℂ x,ho⟩
  have h₁ := S.psi_symm_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inl x)
    ((S.psi t (.inl x)).map_source hs)
  have h₂ : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (chartAt ℂ x) x := (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  have hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      ((fun w => show Fib S t from (S.psi t (.inl x)).symm w) ∘ chartAt ℂ x) x :=
    h₁.comp x h₂
  apply hh.congr_of_eventuallyEq
  filter_upwards [(S.psi t (.inl x)).open_source.mem_nhds hs] with y hy
  exact ((S.psi t (.inl x)).left_inv hy).symm

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

def centres := spots C.S.p C.br C.q

def screen := openRegion (centres C) C.ρ

def backdrop (x : Γ.val.curve.N) := i.lift ((C.Q b).f (show Fib C.S (C.t b) from x))

def bodyZone : Set Γ.val.curve.N := (C.Q b).f.source

theorem half_window (k : Fin C.δ × Bool) :
    half C.S C.br C.ρ k = closedWindow (C.br k) (C.ρ/2) := by
  unfold half closedWindow
  congr 1

theorem screen_outer (he : C.S.ρ = C.ρ) : screen C ⊆ C.S.O := by
  intro x hx ho
  obtain ⟨l,hl⟩ := mem_iUnion.mp ho
  apply hx
  apply mem_iUnion.mpr
  refine ⟨Sum.inl l,?_⟩
  change x ∈ closedWindow (C.S.p l) (C.ρ/2)
  rw [closedWindow,window_translate,← he]
  exact hl

theorem screen_sub : screen C ⊆ bodyZone C b := by
  intro x hx
  unfold bodyZone
  rw [(C.Q b).f_source]
  intro hh
  obtain ⟨k,hk⟩ := mem_iUnion.mp hh
  rw [half_window] at hk
  exact hx (mem_iUnion.mpr ⟨Sum.inr (Sum.inl (k.1.val,k.2)),hk⟩)

theorem backdrop_inj : InjOn (backdrop C b i) (bodyZone C b) :=
  fun _ hx _ hy h => (C.Q b).f.injOn hx hy (i.lift.toEquiv.injective h)

theorem backdrop_cont : ContinuousOn (backdrop C b i) (bodyZone C b) :=
  i.lift.continuous.comp_continuousOn (C.Q b).f.continuousOn

theorem backdrop_hol {x : Γ.val.curve.N} (hx : x ∈ bodyZone C b) (ho : x ∈ C.S.O) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (backdrop C b i) x := by
  have hh := (C.Q b).f_hol.contMDiffAt ((C.Q b).f.open_source.mem_nhds hx)
  exact (i.lift.contMDiff _).comp x (hh.comp x (enter_fibre C.S (C.t b) ho))

theorem backdrop_open (hb : buffered (centres C) C.ρ) :
    IsOpen (backdrop C b i '' screen C) := by
  have ho : IsOpen (screen C) := outside_open hb (by linarith [C.H.pos])
  have he : backdrop C b i '' screen C =
      i.lift '' ((C.Q b).f '' (show Set (Fib C.S (C.t b)) from screen C)) :=
    by rw [image_image];rfl
  rw [he]
  exact i.lift.toHomeomorph.isOpenMap _
    ((C.Q b).f.isOpen_image_of_subset_source ho (screen_sub C b))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
