import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LineRestrictions

/-! Homogeneous dependence of every coefficient on the direction
of the source line, proved by induction on the order. -/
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
    {x : BaseModel g n → ℕ → Sol D} {m : ℕ} (r : ℝ)

theorem read_parameter (h : prior D m x) (j : Fin D.δ)
    (hσ : AnalyticAt ℂ (σ j) 0) (h0 : σ j 0 = 0) :
    homogeneous (m+1) (fun v =>
      (datum D (along D P r v) φ X Y (parameter D σ r v) (x v) m).s j) := by
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j
  have ha : AnalyticAt ℂ (fun a => Smoothing.centred D a j) 0 :=
    (L.analyticAt _).comp (f := Smoothing.centred D) (Smoothing.hol D).analyticAt
  have hs := (radial.input (BaseModel g n) r).comp hσ
  rw [h0] at hs
  have h₁ := (prior.base D h).comp ha
  have h₂ := radial.smoothing (a := fun v k => (x v k).u j) (b := fun v k => (x v k).uy j)
    (m := m) (fun k hk => (h k hk).2.2.1 j) (fun k hk => (h k hk).2.2.2 j) hs D.hδr
  have hu := (h₁.sub h₂).negative (m+1) 1
  simp only [div_one] at hu
  exact hu

set_option maxHeartbeats 900000 in
theorem next_data (h : prior D m x) (hj : joint D P φ X Y)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0) :
    homogeneousData D (m+1) (fun v => datum D (along D P r v) φ X Y (parameter D σ r v)
      (x v) m) := by
  refine ⟨fun i j z hz => read_smooth D P r φ h i j hz (hj.1 i j z hz).1 (hj.1 i j z hz).2,
    ?_,?_,fun j => read_parameter D P φ X Y σ r h j (hσ j) (h0 j)⟩
  · intro i j z hz
    have hd := D.Ax_sub _ _ hz
    obtain ⟨hX,hx,hY,hy⟩ := hj.2 i j z hd
    exact read_branch D P r (T := D.X j) (i := i) h hz.1 (analyticAt_shift (Ξx_analytic D hd))
      (X := X j) (Y := Y j) hX hY
      (by rw [hx];exact mem_ball_zero_iff.mpr (D.work_bound hd.2).1)
      (by rw [hy];exact mem_ball_zero_iff.mpr (D.work_bound hd.2).2)
      (fun w => w.u j) (fun w => w.uy j) (fun k hk => (h k hk).2.2.1 j) (fun k hk => (h k hk).2.2.2 j)
  intro i j z hz
  have hd := D.Ay_sub _ _ hz
  obtain ⟨hX,hx,hY,hy⟩ := hj.2 i j z hd
  exact read_branch D P r (T := D.Y j) (i := i) h hz.1 (analyticAt_shift (Ξy_analytic D hd))
    (X := Y j) (Y := X j) hY hX
    (by rw [hy];exact mem_ball_zero_iff.mpr (D.work_bound hd.2).2)
    (by rw [hx];exact mem_ball_zero_iff.mpr (D.work_bound hd.2).1)
    (fun w => w.uy j) (fun w => w.u j) (fun k hk => (h k hk).2.2.2 j) (fun k hk => (h k hk).2.2.1 j)

theorem solution (hg : stableRange g n) (hks : KSInjective F b)
    (hj : joint D P φ X Y) (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0)
    (hx : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v)) (k : ℕ) :
    homogeneousSolution D (k+1) (fun v => x v k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    exact preserve D hg hks (fun v => (hx v k).2.1) (fun v => (hx v k).2.2)
      (next_data D P φ X Y σ r (m := k) (x := x) ih hj hσ h0)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
