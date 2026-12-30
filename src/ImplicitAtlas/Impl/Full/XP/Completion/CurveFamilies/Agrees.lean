import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticSums
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.GermTest

/-! Joint analytic functions agreeing with specified truncations along each source line. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

open Principal
variable {V E G : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {z : ℂ} {x : E} {y : G}
    {f : ℂ × V → E} {u : V → ℕ → ℂ × ℂ → E}

def agrees (f : ℂ × V → E) (u : V → ℕ → ℂ × ℂ → E) (z : ℂ) (x : E) :=
  AnalyticAt ℂ f (z,0) ∧ f (z,0) = x ∧
    ∀ v ∈ closedBall (0 : V) 1, ∀ m, jet m (fun t : ℂ => f (z,t • v)) (fun t => u v m (z,t)) x

theorem agrees.pair (h : agrees f u z x) {g : ℂ × V → G} {w : V → ℕ → ℂ × ℂ → G}
    (h' : agrees g w z y) :
    agrees (fun p => (f p,g p)) (fun v m p => (u v m p,w v m p)) z (x,y) :=
  ⟨h.1.prod h'.1,Prod.ext h.2.1 h'.2.1,fun v hv m => (h.2.2 v hv m).pair (h'.2.2 v hv m)⟩

theorem agrees.comp [CompleteSpace G] (h : agrees f u z x) {g : E → G}
    (hg : AnalyticAt ℂ g x) : agrees (g ∘ f) (fun v m => g ∘ u v m) z (g x) :=
  ⟨(show AnalyticAt ℂ g (f (z,0)) by rwa [h.2.1]).comp h.1,congrArg g h.2.1,
    fun v hv m => (h.2.2 v hv m).comp hg⟩

theorem agrees.constant (x : E) :
    agrees (fun _ : ℂ × V => x) (fun _ _ _ => x) z x :=
  ⟨analyticAt_const,rfl,fun _ _ m => jet.refl m analyticAt_const⟩

theorem agrees.coord : agrees (fun p : ℂ × V => p.1) (fun _ _ p => p.1) z z :=
  ⟨analyticAt_fst,rfl,fun _ _ m => jet.refl m analyticAt_const⟩

theorem agrees.input (r : ℝ) :
    agrees (fun p : ℂ × V => (r : ℂ)^2 • p.2) (fun v _ p => line r v p.2) z 0 := by
  refine ⟨analyticAt_const.smul analyticAt_snd,smul_zero _,fun v _ m => ?_⟩
  simpa only [smul_smul,line,mul_zero,zero_smul] using jet.refl m (line_an r v 0)

theorem agrees.field [FiniteDimensional ℂ V] {f : ℂ × V → ℂ} {u : V → ℕ → ℂ × ℂ → ℂ}
    {w : ℂ} {a : V → ℕ → ℂ → ℂ} {r : ℝ} (h : agrees f u z w) (ha : regularSum r a)
    (hw : w ∈ ball (0 : ℂ) r) :
    agrees (fun p => sumField a (f p,p.2)) (fun v m p => poly m (fun k => a v k (f (p.1,p.2 • v))) p.2)
      z 0 := by
  have he : f (z,0) ∈ ball (0 : ℂ) r := h.2.1.symm ▸ hw
  obtain ⟨hb,h0⟩ := ha.sum he
  refine ⟨hb.comp (f := fun p => (f p,p.2)) (h.1.prod analyticAt_snd),h0,?_⟩
  intro v hv m
  exact ha.agree hv m (h.2.2 v hv m).1 (by simpa only [zero_smul] using he)

theorem agrees.eq_on {f g : ℂ × V → ℂ} {u w : V → ℕ → ℂ × ℂ → ℂ}
    {S : Set ℂ} (ho : IsOpen S) (hz : z ∈ S)
    (h : ∀ z ∈ S, ∃ x y, agrees f u z x ∧ agrees g w z y)
    (he : ∀ z ∈ S, ∀ v ∈ closedBall (0 : V) 1, ∀ m,
      flat (m+1) (fun t => u v m (z,t) - w v m (z,t))) :
    ∀ᶠ p in 𝓝 (z,(0 : V)), f p = g p := by
  obtain ⟨_,_,h₁,h₂⟩ := h z hz
  refine (radial_test (h₁.1.sub h₂.1) ?_).mono (fun _ h => sub_eq_zero.mp h)
  filter_upwards [ho.mem_nhds hz] with y hy
  intro v hv
  obtain ⟨_,_,h₁,h₂⟩ := h y hy
  have h₀ := fun m => (h₁.2.2 v hv m).sub (h₂.2.2 v hv m)
  exact vanish (h₀ 0).1 (fun m => (h₀ m).flat_left (he y hy v hv m))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
