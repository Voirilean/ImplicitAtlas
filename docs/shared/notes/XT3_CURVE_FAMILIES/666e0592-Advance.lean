import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.StepDefs

/-! One homogeneous step of the nodal Cousin iteration,
with the smoothing coordinates and the same variable base. -/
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
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (a : ℂ → BaseModel g n) (U : Fin D.m → ℂ × ℂ → ℂ)

variable (X Y : Fin D.δ → S → ℂ) (A B : Fin D.δ → ℂ × ℂ → ℂ)

open Smoothing
variable (σ : Fin D.δ → ℂ → ℂ)

set_option maxHeartbeats 1600000 in
theorem advance {x : Sol D} {d : ℕ} (hd : 0 < d)
    (hp : source D P φ X Y) (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (hσ0 : ∀ j, σ j 0 = 0)
    (h : stage D P φ a U X Y A B σ d) (hx : D.Adm x)
    (he : D.Solves x (data D P φ a U X Y A B σ d)) :
    stage D P φ (baseStep D a d x) (discStep D U d x) X Y
      (axisStep D A d x.u) (axisStep D B d x.uy) σ (d+1) := by
  obtain ⟨hf,ho,h0⟩ := h
  have hf' := fields_step D a U A B hd hx hf
  have hh := holomorphic D P φ _ _ X Y _ _ hp hf'
  refine ⟨hf',⟨?_,?_,?_⟩,smooth_step D a U A B σ (x := x) hd hσ hσ0 hf h0 he.2.2.2⟩
  obtain ⟨ha,ha0,hu,hA,hB⟩ := hf
  · intro i j z hz
    obtain ⟨hU,hU0⟩ := hu i z hz.1
    have hU' : AnalyticAt ℂ (fun t => U i (z,t)) 0 := hU.comp (analyticAt_const.prod analyticAt_id)
    have hmem := (D.Ov_spec hz).2.1
    have hφ := (hp.1 i j z hz).2
    refine ⟨(hh.1 i j z hz).1,?_⟩
    refine cancel_disc (f := shift D (D.Φ i j)) (g := D.G i j)
      (w := x.w i z) (v := x.v) (p := x.w j) hd (analyticAt_shift (D.Φ_analytic hz))
      (Eventually.of_forall (centre_G D i j)) (D.G_deriv_ne hz) ha ha0 hU' hU0 hφ.1 hφ.2
      (hu j _ hmem).1 ((hx.1.1 j).analyticAt (isOpen_ball.mem_nhds hmem)) (ho.1 i j z hz).2 ?_
    rw [coeff_G D hz]
    exact he.1 i j z hz
  · intro i j z hz
    obtain ⟨hU,hU0⟩ := hf.2.2.1 i z hz.1
    have hU' : AnalyticAt ℂ (fun t => U i (z,t)) 0 := hU.comp (analyticAt_const.prod analyticAt_id)
    have hdom := D.Ax_sub i j hz
    obtain ⟨hX,hX0,hY,hY0⟩ := hp.2.2 i j z hdom
    have hY0' := hY0.trans ((mul_eq_zero.mp (D.Xb_mul_Yb hdom)).resolve_left hz.2.2)
    refine ⟨(hh.2.1 i j z hz).1,?_⟩
    refine cancel_axis (f := shift D (Ξx D i j)) (g := D.Xb i j)
      (w := x.w i z) (v := x.v) (p := x.u j) (q := x.uy j)
      (x := fun t => X j (P i (z,t))) (y := fun t => Y j (P i (z,t))) hd
      (analyticAt_shift (Ξx_analytic D hdom)) (Eventually.of_forall (centre_Xb D i j))
      (D.deriv_Xb_ne hz) hf.1 hf.2.1 hU' hU0 (hX.comp (analyticAt_const.prod analyticAt_id))
      (hY.comp (analyticAt_const.prod analyticAt_id)) hX0 hY0' D.hδr
      (mem_ball_zero_iff.mpr (D.work_bound hdom.2).1) (hf.2.2.2.1 j) (hf.2.2.2.2 j)
      (hx.2.1 j).1 (hx.2.2 j).1 (hx.2.1 j).2 (ho.2.1 i j z hz).2 ?_
    rw [coeff_Xb D hdom]
    exact he.2.1 i j z hz
  intro i j z hz
  obtain ⟨hU,hU0⟩ := hf.2.2.1 i z hz.1
  have hU' : AnalyticAt ℂ (fun t => U i (z,t)) 0 := hU.comp (analyticAt_const.prod analyticAt_id)
  have hdom := D.Ay_sub i j hz
  obtain ⟨hX,hX0,hY,hY0⟩ := hp.2.2 i j z hdom
  have hX0' := hX0.trans ((mul_eq_zero.mp (D.Xb_mul_Yb hdom)).resolve_right hz.2.2)
  refine ⟨(hh.2.2 i j z hz).1,?_⟩
  refine cancel_axis (f := shift D (Ξy D i j)) (g := D.Yb i j)
    (w := x.w i z) (v := x.v) (p := x.uy j) (q := x.u j)
    (x := fun t => Y j (P i (z,t))) (y := fun t => X j (P i (z,t))) hd
    (analyticAt_shift (Ξy_analytic D hdom)) (Eventually.of_forall (centre_Yb D i j))
    (D.deriv_Yb_ne hz) hf.1 hf.2.1 hU' hU0 (hY.comp (analyticAt_const.prod analyticAt_id))
    (hX.comp (analyticAt_const.prod analyticAt_id)) hY0 hX0' D.hδr
    (mem_ball_zero_iff.mpr (D.work_bound hdom.2).2) (hf.2.2.2.2 j) (hf.2.2.2.1 j)
    (hx.2.2 j).1 (hx.2.1 j).1 (hx.2.2 j).2 (ho.2.2 i j z hz).2 ?_
  rw [coeff_Yb D hdom]
  exact he.2.2.1 i j z hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
