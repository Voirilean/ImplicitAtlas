import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RadialMap
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Joint

/-! Given homogeneous coefficients below the current order, the
truncated corrections and all overlap errors come from actual
analytic functions on the full parameter space. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W)
    {x : BaseModel g n → ℕ → Sol D} {m : ℕ} (r : ℝ)

def prior (m : ℕ) (x : BaseModel g n → ℕ → Sol D) :=
  ∀ k < m, homogeneousSolution D (k+1) (fun v => x v k)

theorem prior.base (h : prior D m x) :
    radial (fun v => Majorant.base D (x v) m) 0 := by
  let u := fun v k => (x v k).v
  obtain ⟨ha,h0,he⟩ := total_spec (u := u) (fun k hk => (h k hk).1)
  exact ⟨total m u,ha,h0,fun v => Eventually.of_forall fun t => (he v t).symm⟩

theorem prior.disc (h : prior D m x) (i : Fin D.m)
    {u : BaseModel g n → ℂ → ℂ} {z : ℂ} (hu : radial u z)
    (hz : z ∈ ball (0 : ℂ) D.r) :
    radial (fun v t => Majorant.disc D (x v) m i (u v t,t)) z :=
  radial.disc (a := fun v k => (x v k).w i) (m := m)
    (fun k hk => (h k hk).2.1 i) hu hz

theorem prior.target (h : prior D m x) (T : F.T → ℂ) (i : Fin D.m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) (ht : AnalyticAt ℂ (target D T i) (z,0)) :
    radial (fun v t => target D T i (Majorant.disc D (x v) m i (z,t),Majorant.base D (x v) m t))
      (target D T i (z,0)) :=
  ((prior.disc D h i (radial.const z) hz).pair (prior.base D h)).comp ht

theorem read_coord {z : ℂ} {f : ℂ × BaseModel g n → ℂ} (hf : AnalyticAt ℂ f (z,0)) :
    radial (fun v t => f (z,line r v t)) (f (z,0)) :=
  ((radial.const z).pair (radial.input (BaseModel g n) r)).comp hf

theorem read_smooth (φ : Fin D.m → W → ℂ) (h : prior D m x)
    (i j : Fin D.m) {z : ℂ} (hz : z ∈ D.Ov i j)
    (hf : AnalyticAt ℂ (φ j ∘ P i) (z,0)) (he : φ j (P i (z,0)) = D.G i j z) :
    homogeneous (m+1) (fun v => term D (along D P r v) (base D (x v) m) (disc D (x v) m)
      (m+1) (D.φ j) (smoothRead D φ (disc D (x v) m) j) i z) := by
  have ht := prior.target D h (D.φ j) i hz.1 (analyticAt_shift (D.Φ_analytic hz))
  have hu := prior.disc D h j (read_coord r hf) (by
    rw [Function.comp_apply,he]
    exact (D.Ov_spec hz).2.1)
  exact (ht.sub hu).negative (m+1) (deriv (D.G i j) z)

theorem read_branch {T : F.T → ℂ} {i : Fin D.m} {z : ℂ}
    (h : prior D m x) (hz : z ∈ ball (0 : ℂ) D.r)
    (ht : AnalyticAt ℂ (target D T i) (z,0))
    {X Y : W → ℂ}
    (hX : AnalyticAt ℂ (X ∘ P i) (z,0)) (hY : AnalyticAt ℂ (Y ∘ P i) (z,0))
    (hx : X (P i (z,0)) ∈ ball (0 : ℂ) D.δr) (hy : Y (P i (z,0)) ∈ ball (0 : ℂ) D.δr)
    (a b : Sol D → ℂ → ℂ)
    (ha : ∀ k < m, regularField (k+1) D.δr (fun v => dslope (a (x v k)) 0))
    (hb : ∀ k < m, regularField (k+1) D.δr (fun v => dslope (b (x v k)) 0)) :
    homogeneous (m+1) (fun v => term D (along D P r v) (base D (x v) m) (disc D (x v) m)
      (m+1) T (fun s t => BranchUnit.X (fun w => slopeSum m (fun k => a (x v k)) w t)
        (fun w => slopeSum m (fun k => b (x v k)) w t) (X s) (Y s)) i z) := by
  have hu := radial.axis (a := fun v k => a (x v k)) (b := fun v k => b (x v k)) ha hb
    (read_coord r hX) (read_coord r hY) D.hδr hx hy
  exact ((prior.target D h T i hz ht).sub hu).negative (m+1) (deriv (core D T i) z)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
