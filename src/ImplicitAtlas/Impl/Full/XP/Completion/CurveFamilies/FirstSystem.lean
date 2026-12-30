import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Compensate
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstMatch
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstTarget

/-! Solve the overlap system through degree one while solving the
smoothing equations exactly, including both branch units. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
open Smoothing BranchUnit
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n
local notation "R" => ℂ × E → ℂ

def firstMatch (G : Fin D.m → Fin D.m → R) (P Q : Fin D.m → Fin D.δ → R)
    (σ : Fin D.δ → E → ℂ) (v : E) (x : Sol D) (a : ℂ → E) : Prop :=
  D.Adm x ∧ a 0 = 0 ∧ ContDiffAt ℂ ω a 0 ∧ HasDerivAt a x.v 0 ∧
  (∀ᶠ t in 𝓝 0, ∀ j, centred D (a t) j = σ j (t • v) * scale (x.u j) (x.uy j) t) ∧
  (∀ i j, ∀ z ∈ D.Ov i j,
    sameJet (fun t => shift D (D.Φ i j) (z - t * x.w i z,a t))
      (fun t => G i j (z,t • v) - t * x.w j (G i j (z,t • v)))) ∧
  (∀ i j, ∀ z ∈ D.Ax i j,
    sameJet (fun t => shift D (Ξx D i j) (z - t * x.w i z,a t))
      (fun t => X (fun p => field (x.u j) (p,t)) (fun p => field (x.uy j) (p,t))
        (P i j (z,t • v)) (Q i j (z,t • v)))) ∧
  (∀ i j, ∀ z ∈ D.Ay i j,
    sameJet (fun t => shift D (Ξy D i j) (z - t * x.w i z,a t))
      (fun t => X (fun p => field (x.uy j) (p,t)) (fun p => field (x.u j) (p,t))
        (Q i j (z,t • v)) (P i j (z,t • v))))

theorem first_order (hg : stableRange g n) (hks : KSInjective F b)
    (G : Fin D.m → Fin D.m → R) (P Q : Fin D.m → Fin D.δ → R)
    (σ : Fin D.δ → E → ℂ) (v : E)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0)
    (hG : ∀ i j, ∀ z ∈ D.Ov i j, AnalyticAt ℂ (G i j) (z,0) ∧ G i j (z,0) = D.G i j z)
    (hP : ∀ i j, ∀ z ∈ D.Dom i j, AnalyticAt ℂ (P i j) (z,0) ∧ P i j (z,0) = D.Xb i j z)
    (hQ : ∀ i j, ∀ z ∈ D.Dom i j, AnalyticAt ℂ (Q i j) (z,0) ∧ Q i j (z,0) = D.Yb i j z)
    (h : D.DatOk (datum D G P Q (fun j => fderiv ℂ (σ j) 0 v) v)) :
    ∃ x a, firstMatch D G P Q σ v x a := by
  have huniq : ∀ x : Sol D, D.Adm x → D.Hom x → D.ZeroSol x := fun x hx hh =>
    BufferedCousin.homogeneous_unique D hg hks x hx hh
  obtain ⟨x,hx,hg',hp,hq,hs⟩ :=
    CousinLinear.NodalLinear.solve D huniq (BufferedCousin.decompose_buffered D hg) _ h
  obtain ⟨a,ha,ha',hv,he⟩ := compensate D hg hks σ hσ h0 v x hs
  refine ⟨x,a,hx,ha,ha',hv,he,?_,?_,?_⟩
  · intro i j z hz
    refine on_disc (f := shift D (D.Φ i j)) (g := D.G i j)
      (analyticAt_shift (D.Φ_analytic hz)) (Eventually.of_forall (centre_G D i j))
      (D.G_deriv_ne hz) (hG i j z hz).1 (hG i j z hz).2 ha hv v _ _
      ((hx.1.1 j).differentiableAt (isOpen_ball.mem_nhds (D.Ov_spec hz).2.1)) ?_
    rw [coeff_G D hz]
    exact hg' i j z hz
  · intro i j z hz
    have hd := D.Ax_sub i j hz
    have hz0 : Q i j (z,0) = 0 :=
      (hQ i j z hd).2.trans ((mul_eq_zero.mp (D.Xb_mul_Yb hd)).resolve_left hz.2.2)
    refine on_branch (f := shift D (Ξx D i j)) (g := D.Xb i j)
      (analyticAt_shift (Ξx_analytic D hd)) (Eventually.of_forall (centre_Xb D i j))
      (D.deriv_Xb_ne hz) (hP i j z hd).1 (hP i j z hd).2 (hQ i j z hd).1 hz0 ha hv v _
      D.hδr (hx.2.1 j).2 (hx.2.1 j).1 (hx.2.2 j).1
      (mem_ball_zero_iff.mpr (D.work_bound hd.2).1) ?_
    rw [coeff_Xb D hd]
    exact hp i j z hz
  intro i j z hz
  have hd := D.Ay_sub i j hz
  have hz0 : P i j (z,0) = 0 :=
    (hP i j z hd).2.trans ((mul_eq_zero.mp (D.Xb_mul_Yb hd)).resolve_right hz.2.2)
  refine on_branch (f := shift D (Ξy D i j)) (g := D.Yb i j)
    (analyticAt_shift (Ξy_analytic D hd)) (Eventually.of_forall (centre_Yb D i j))
    (D.deriv_Yb_ne hz) (hQ i j z hd).1 (hQ i j z hd).2 (hP i j z hd).1 hz0 ha hv v _
    D.hδr (hx.2.2 j).2 (hx.2.2 j).1 (hx.2.1 j).1
    (mem_ball_zero_iff.mpr (D.work_bound hd.2).2) ?_
  rw [coeff_Yb D hd]
  exact hq i j z hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
