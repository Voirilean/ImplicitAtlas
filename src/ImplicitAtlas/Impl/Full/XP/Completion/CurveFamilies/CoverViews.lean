import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverAxisBoundary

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

def limitRadius : Site C → ℝ
  | .inl _ => 2*C.ρ
  | .inr (.inl _) => C.ρ
  | .inr (.inr _) => 2*C.ρ

def view : Site C → ℂ → RiemannSphere
  | .inl l => pane C b i (.inl l)
  | .inr (.inl (e,v)) => axis C b i (edge C b i e) v
  | .inr (.inr l) => pane C b i (.inr (.inr l))

theorem radius_bounds (l : Site C) : C.ρ ≤ limitRadius C l ∧ limitRadius C l ≤ 2*C.ρ := by
  rcases l with l|⟨e,v⟩|l <;> simp only [limitRadius] <;> constructor <;> linarith [C.H.pos]

theorem view_match (l : Site C) (z : ℂ) (ha : C.ρ/2 < ‖z‖) (hb : ‖z‖ < limitRadius C l) :
    view C b i l z = backdrop C b i ((window (centres C l)).symm z) := by
  rcases l with l|⟨e,v⟩|l
  · rfl
  · exact axis_outer C b i (edge C b i e) v ha hb
  rfl

theorem view_boundary (hb : buffered (centres C) C.ρ) (l : Site C) (z : ℂ)
    (hz : ‖z‖ = C.ρ/2) : view C b i l z ∉ backdrop C b i '' screen C := by
  rcases l with l|⟨e,v⟩|l
  · exact pane_boundary C b i hb (l := .inl l) (by simp) hz
  · exact axis_boundary C b i (edge C b i e) v hz
  exact pane_boundary C b i hb (l := .inr (.inr l)) (by simp) hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
