import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AxisAgreement

/-! The actual smoothing parameters agree after multiplying by both branch units. -/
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

def scaled (r : ℝ) (v : BaseModel g n) := (r : ℂ)^2 • v

def multiplier (A B : ℂ × BaseModel g n → ℂ) (v : BaseModel g n) :=
  (1 - A (0,v)) * (1 - B (0,v))

set_option maxHeartbeats 1000000 in
theorem smoothing_germ (h : controlled D x C)
    (hf : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v))
    (j : Fin D.δ) (hσ : AnalyticAt ℂ (σ j) 0) (h0 : σ j 0 = 0) :
    ∀ᶠ v in 𝓝 (0 : BaseModel g n),
      Smoothing.centred D (origin D x v) j =
        σ j (scaled r v) * multiplier (first D x j) (second D x j) v := by
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j
  have ha : AnalyticAt ℂ (fun a => Smoothing.centred D a j) 0 :=
    (L.analyticAt _).comp (f := Smoothing.centred D) (Smoothing.hol D).analyticAt
  have h₁ := (agrees.base D h (z := 0)).comp ha
  have hσ' := (agrees.input (z := 0) (V := BaseModel g n) r).comp hσ
  rw [h0] at hσ'
  have h₂ := (agrees.constant (V := BaseModel g n) (z := 0) 0).field
    (controlled.l D h j) (mem_ball_self D.hδr)
  have h₃ := (agrees.constant (V := BaseModel g n) (z := 0) 0).field
    (controlled.rightAxis D h j) (mem_ball_self D.hδr)
  have hh := (hσ'.pair (h₂.pair h₃)).comp (g := cross)
    (show AnalyticAt ℂ cross (0,0,0) from cross_an)
  let f := fun v => Smoothing.centred D (origin D x v) j -
    σ j (scaled r v) * multiplier (first D x j) (second D x j) v
  have han : AnalyticAt ℂ f 0 := (h₁.1.sub hh.1).comp
    (f := fun v : BaseModel g n => ((0 : ℂ),v)) (analyticAt_const.prod analyticAt_id)
  refine (test han ?_).mono (fun _ hw => sub_eq_zero.mp hw)
  intro v hv
  have hj := fun m => (h₁.2.2 v hv m).sub (hh.2.2 v hv m)
  exact vanish (hj 0).1 (fun m => (hj m).flat_left ((hf v m).1.2.2 j))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
