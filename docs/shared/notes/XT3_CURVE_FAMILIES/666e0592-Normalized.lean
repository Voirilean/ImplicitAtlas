import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointAxis
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointSmoothing

/-! The coupled nonlinear equations in the original base coordinate, with no residual change of scale. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : BaseModel g n → ℕ → Sol D} {C : ℝ} (r : ℝ)

def analyticSolution (a : BaseModel g n → BaseModel g n)
    (U : Fin D.m → ℂ × BaseModel g n → ℂ) (A B : Fin D.δ → ℂ × BaseModel g n → ℂ) :=
  (AnalyticAt ℂ a 0 ∧ a 0 = 0) ∧
  (∀ i, ∀ z ∈ ball (0 : ℂ) D.r, AnalyticAt ℂ (U i) (z,0) ∧ U i (z,0) = z) ∧
  (∀ j, ∀ z ∈ ball (0 : ℂ) D.δr, AnalyticAt ℂ (A j) (z,0) ∧ A j (z,0) = 0) ∧
  (∀ j, ∀ z ∈ ball (0 : ℂ) D.δr, AnalyticAt ℂ (B j) (z,0) ∧ B j (z,0) = 0) ∧
  (∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → ∀ v, U i (0,v) = 0) ∧
  (∀ j, ∀ᶠ v in 𝓝 (0 : BaseModel g n),
    Smoothing.centred D (a v) j = σ j v * multiplier (A j) (B j) v) ∧
  (∀ i j, ∀ z ∈ D.Ov i j, ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
    target D (D.φ j) i (U i p,a p.2) = U j (φ j (P i p),p.2)) ∧
  (∀ i j, ∀ z ∈ D.Ax i j, ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
    target D (D.X j) i (U i p,a p.2) = action (A j) (B j) (X j (P i p)) (Y j (P i p)) p.2) ∧
  (∀ i j, ∀ z ∈ D.Ay i j, ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
    target D (D.Y j) i (U i p,a p.2) = action (B j) (A j) (Y j (P i p)) (X j (P i p)) p.2)

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

def unscale (r : ℝ) (v : V) := ((r : ℂ)^2)⁻¹ • v
def restore (r : ℝ) (p : ℂ × V) := (p.1,unscale r p.2)

theorem unscale_zero : unscale r (0 : V) = 0 := smul_zero _
theorem restore_zero (z : ℂ) : restore r (z,(0 : V)) = (z,0) := Prod.ext rfl (unscale_zero _)

theorem unscale_an : AnalyticAt ℂ (unscale r) (0 : V) :=
  analyticAt_const.smul analyticAt_id
theorem restore_an (z : ℂ) : AnalyticAt ℂ (restore r) (z,(0 : V)) :=
  analyticAt_fst.prod (analyticAt_const.smul analyticAt_snd)

theorem unscale_id (hr : 0 < r) (v : V) : (r : ℂ)^2 • unscale r v = v :=
  smul_inv_smul₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) v

theorem unscale_preserve {a : V → E} {x : E} (ha : AnalyticAt ℂ a 0 ∧ a 0 = x) :
    AnalyticAt ℂ (a ∘ unscale r) 0 ∧ (a ∘ unscale r) 0 = x :=
  ⟨(show AnalyticAt ℂ a (unscale r 0) by rw [unscale_zero];exact ha.1).comp (unscale_an r),
    by rw [Function.comp_apply,unscale_zero,ha.2]⟩

theorem restore_preserve {a : ℂ × V → E} {x : E} {z : ℂ}
    (ha : AnalyticAt ℂ a (z,0) ∧ a (z,0) = x) :
    AnalyticAt ℂ (a ∘ restore r) (z,0) ∧ (a ∘ restore r) (z,0) = x :=
  ⟨(show AnalyticAt ℂ a (restore r (z,0)) by rw [restore_zero];exact ha.1).comp (restore_an r z),
    by rw [Function.comp_apply,restore_zero,ha.2]⟩

theorem restore_tendsto (z : ℂ) :
    Tendsto (restore r) (𝓝 (z,(0 : V))) (𝓝 (z,0)) := by
  simpa only [restore_zero] using (restore_an (V := V) r z).continuousAt.tendsto

theorem pull_restore (hr : 0 < r) (f : ℂ × V → ℂ) (p : ℂ × V) :
    pull r f (restore r p) = f p := by
  simp only [pull,restore,unscale_id r hr,Prod.mk.eta]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
