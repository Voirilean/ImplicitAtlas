import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Agrees

/-! Agreement of both branch maps and of the smooth and base maps with all their line truncations. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {z : ℂ} {X Y : ℂ × V → ℂ} {a b' : V → ℕ → ℂ → ℂ} {R : ℝ}

def pull (r : ℝ) (X : ℂ × V → ℂ) (p : ℂ × V) := X (p.1,(r : ℂ)^2 • p.2)
def alongLine (r : ℝ) (X : ℂ × V → ℂ) (v : V) (_ : ℕ) (p : ℂ × ℂ) := X (p.1,line r v p.2)

omit [FiniteDimensional ℂ V] in
theorem agrees.pullback (r : ℝ) (h : AnalyticAt ℂ X (z,0)) :
    agrees (pull r X) (alongLine r X) z (X (z,0)) :=
  (agrees.coord.pair (agrees.input (V := V) r)).comp h

theorem agrees.pulledField (r : ℝ) (h : AnalyticAt ℂ X (z,0)) (ha : regularSum R a)
    (hz : X (z,0) ∈ ball (0 : ℂ) R) :
    agrees (fun p => sumField a (pull r X p,p.2))
      (fun v m p => poly m (fun k => a v k (alongLine r X v m p)) p.2) z 0 := by
  simpa only [alongLine,pull,line,smul_smul] using (agrees.pullback r h).field ha hz

def action (A B : ℂ × V → ℂ) (x y : ℂ) (v : V) :=
  BranchUnit.X (fun z => A (z,v)) (fun z => B (z,v)) x y

theorem agrees.axis (r : ℝ)
    (ha : regularSum R (fun v k => dslope (a v k) 0))
    (hb : regularSum R (fun v k => dslope (b' v k) 0))
    (hX : AnalyticAt ℂ X (z,0)) (hY : AnalyticAt ℂ Y (z,0))
    (hR : 0 < R) (hx : X (z,0) ∈ ball (0 : ℂ) R) (hy : Y (z,0) ∈ ball (0 : ℂ) R) :
    agrees (fun p => action (slope a) (slope b') (pull r X p) (pull r Y p) p.2)
      (fun v m p => BranchUnit.X (fun w => slopeSum m (a v) w p.2)
        (fun w => slopeSum m (b' v) w p.2) (alongLine r X v m p) (alongLine r Y v m p))
        z (X (z,0)) := by
  have h₁ := agrees.pulledField r hX ha hx
  have h₂ := (agrees.constant (V := V) (z := z) 0).field hb (mem_ball_self hR)
  have h₃ := agrees.pulledField r hY hb hy
  have hh := ((agrees.pullback r hX).pair (h₁.pair (h₂.pair h₃))).comp (unitMap_an (X (z,0)))
  rw [show unitMap (X (z,0),0,0,0) = X (z,0) by simp [unitMap]] at hh
  exact hh

variable {x : BaseModel g n → ℕ → Sol D} {C : ℝ}

theorem agrees.base (h : controlled D x C) :
    agrees (fun p => origin D x p.2) (fun v m p => Majorant.base D (x v) m p.2) z 0 :=
  ⟨(controlled.base D h).1.comp (f := Prod.snd) analyticAt_snd,(controlled.base D h).2,
    fun _ hv m => jet_sum (u := fun v k => (x v k).v) (fun k => (h.2.2 k).1)
      (fun k v hv => (h.1 v hv k).1) hv m⟩

theorem agrees.disc (h : controlled D x C) (i : Fin D.m)
    (hz : z ∈ ball (0 : ℂ) D.r) :
    agrees (chart D x i) (fun v m => disc D (x v) m i) z z := by
  have hu := (agrees.coord (z := z)).field (controlled.w D h i) hz
  have hh := (agrees.coord.pair hu).comp (g := fun p => p.1 - p.2)
    (analyticAt_fst.sub analyticAt_snd)
  simp only [sub_zero] at hh
  exact hh

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
