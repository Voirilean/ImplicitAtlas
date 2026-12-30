import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstTarget
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LocalCoefficient
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Obstruction

/-! The leading residual of a family of corrected coordinate maps,
in a smooth chart or either coordinate of a plumbing chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Transport Principal
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n
local notation "R" => ℂ × ℂ → ℂ
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (a : ℂ → BaseModel g n) (U : Fin D.m → ℂ × ℂ → ℂ)

def target (T : F.T → ℂ) (i : Fin D.m) (p : ℂ × E) := T (D.Ψ i (p.1,D.s0 + p.2))
def core (T : F.T → ℂ) (i : Fin D.m) (z : ℂ) := T (D.ψ i z b)

theorem centre (T : F.T → ℂ) (i : Fin D.m) (z : ℂ) :
    target D T i (z,0) = core D T i z := by
  unfold target core
  rw [add_zero,D.Ψ_s0]

def smoothRead (j : Fin D.m) (p : S) (t : ℂ) := U j (φ j p,t)

def residual (T : F.T → ℂ) (V : S → ℂ → ℂ) (i : Fin D.m) (p : ℂ × ℂ) :=
  target D T i (U i p,a p.2) - V (P i p) p.2

def term (d : ℕ) (T : F.T → ℂ) (V : S → ℂ → ℂ) (i : Fin D.m) :=
  negative d (residual D P a U T V i) (core D T i)

def good (d : ℕ) (r : R) (z : ℂ) :=
  AnalyticAt ℂ r (z,0) ∧ flat d (fun t => r (z,t))

theorem compatibility {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j)
    (T : F.T → ℂ) (V : S → ℂ → ℂ)
    (hP : ∀ᶠ t in 𝓝 (0 : ℂ), P j (φ j (P i (z,t)),t) = P i (z,t))
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0)
    (hU : AnalyticAt ℂ (U i) (z,0)) (hU0 : U i (z,0) = z) :
    ∀ᶠ t in 𝓝 (0 : ℂ), residual D P a U T V i (z,t) =
      target D T j (U j (φ j (P i (z,t)),t) +
        residual D P a U (D.φ j) (smoothRead D φ U j) i (z,t), a t) -
      target D T j (U j (φ j (P i (z,t)),t), a t) +
      residual D P a U T V j (φ j (P i (z,t)),t) := by
  have hu : AnalyticAt ℂ (fun t => U i (z,t)) 0 := hU.comp (analyticAt_const.prod analyticAt_id)
  have ht : Tendsto (fun t => (U i (z,t),D.s0 + a t)) (𝓝 0) (𝓝 (z,D.s0)) := by
    have hc0 : ContinuousAt (fun _ : ℂ => D.s0) 0 := continuousAt_const
    have hc : ContinuousAt (fun t => (U i (z,t),D.s0 + a t)) 0 :=
      hu.continuousAt.prod (hc0.add ha.continuousAt)
    simpa only [ContinuousAt,hU0,ha0,add_zero] using hc
  filter_upwards [hP,ht.eventually (D.Ψ_overlap hz)] with t hpt hψ
  change T (D.Ψ i (U i (z,t),D.s0 + a t)) - V (P i (z,t)) t = _
  let v := U j (φ j (P i (z,t)),t)
  have he : v + residual D P a U (D.φ j) (smoothRead D φ U j) i (z,t) =
      D.Φ i j (U i (z,t),D.s0 + a t) := by
    change v + (D.Φ i j (U i (z,t),D.s0 + a t) - v) = _
    ring
  rw [he]
  have h : residual D P a U T V j (φ j (P i (z,t)),t) =
      target D T j (v,a t) - V (P i (z,t)) t := by
    unfold residual
    rw [hpt]
  rw [h]
  change _ = _ - target D T j (v,a t) + _
  rw [sub_add_sub_cancel]
  exact congrArg (fun p => T p - V (P i (z,t)) t) hψ

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
