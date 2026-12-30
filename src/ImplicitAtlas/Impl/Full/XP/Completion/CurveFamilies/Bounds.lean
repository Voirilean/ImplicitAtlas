import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Control

/-! Derivative estimates on entire buffered overlaps, including the
outer collars. The constants are independent of the Cousin datum. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem smooth_bounds (i j : Fin D.m) :
    ∃ A, ∀ p ∈ D.Ov i j, control (D.G i j) (D.KS i j) p A := by
  let T := (fun z => D.ψ j z b) '' closedBall (0 : ℂ) D.r
  let S := closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' T
  have hc : IsCompact S := compact_pre D i ((isCompact_closedBall _ _).image_of_continuousOn
    ((D.psi_cont j).mono (closedBall_subset_ball D.r_hi)))
  have he : S ⊆ (outer D).Ov i j := by
    rintro p ⟨hp,z,hz,eq⟩
    exact ⟨closedBall_subset_ball (r_lt D) hp,z,closedBall_subset_ball (r_lt D) hz,eq⟩
  have hi : D.Ov i j ⊆ S := by
    rintro p ⟨hp,z,hz,eq⟩
    exact ⟨ball_subset_closedBall hp,z,ball_subset_closedBall hz,eq⟩
  obtain ⟨A,hA⟩ := compact_control (D.Φ i j) D.s0 (D.G i j) (D.KS i j) hc
    (fun _ hp => ⟨(outer D).Φ_analytic (he hp),((outer D).G_differentiableOn i j).analyticAt
      (((outer D).isOpen_Ov i j).mem_nhds (he hp)),(outer D).G_deriv_ne (he hp),
      (outer D).KS_eq (he hp)⟩)
  exact ⟨A,fun _ hp => hA _ (hi hp)⟩

theorem branch_x_bounds (i : Fin D.m) (j : Fin D.δ) :
    ∃ A, ∀ p ∈ D.Ax i j, control (D.Xb i j) (D.KSx i j) p A := by
  let T := (fun z => D.Z j b z 0) '' closedBall (0 : ℂ) D.δr
  let S := closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' T
  have hc : IsCompact S := compact_pre D i ((isCompact_closedBall _ _).image_of_continuousOn
    ((D.branch_smooth_x j).continuousOn.mono (closedBall_subset_ball D.hδr_lt)))
  have he : S ⊆ (outer D).Ax i j := by
    rintro p ⟨hp,z,hz,eq⟩
    exact (mem_branch_x D hp (mem_closedBall_zero_iff.mp hz) eq).1
  have hi : D.Ax i j ⊆ S := by
    intro p hp
    exact ⟨ball_subset_closedBall hp.1,D.Xb i j p,
      mem_closedBall_zero_iff.mpr (D.work_bound hp.2.1).1.le,(D.left_inverse_x hp).2⟩
  have hd := fun {p : ℂ} (hp : p ∈ S) => (outer D).Ax_sub i j (he hp)
  obtain ⟨A,hA⟩ := compact_control (Ξx D i j) D.s0 (D.Xb i j) (D.KSx i j) hc
    (fun _ hp => ⟨Ξx_analytic (outer D) (hd hp),((outer D).Xb_differentiableOn i j).analyticAt
      (((outer D).isOpen_Dom i j).mem_nhds (hd hp)),(outer D).deriv_Xb_ne (he hp),
      KSx_eq (outer D) (hd hp)⟩)
  exact ⟨A,fun _ hp => hA _ (hi hp)⟩

theorem branch_y_bounds (i : Fin D.m) (j : Fin D.δ) :
    ∃ A, ∀ p ∈ D.Ay i j, control (D.Yb i j) (D.KSy i j) p A := by
  let T := (fun z => D.Z j b 0 z) '' closedBall (0 : ℂ) D.δr
  let S := closedBall (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' T
  have hc : IsCompact S := compact_pre D i ((isCompact_closedBall _ _).image_of_continuousOn
    ((D.branch_smooth_y j).continuousOn.mono (closedBall_subset_ball D.hδr_lt)))
  have he : S ⊆ (outer D).Ay i j := by
    rintro p ⟨hp,z,hz,eq⟩
    exact (mem_branch_y D hp (mem_closedBall_zero_iff.mp hz) eq).1
  have hi : D.Ay i j ⊆ S := by
    intro p hp
    exact ⟨ball_subset_closedBall hp.1,D.Yb i j p,
      mem_closedBall_zero_iff.mpr (D.work_bound hp.2.1).2.le,(D.left_inverse_y hp).2⟩
  have hd := fun {p : ℂ} (hp : p ∈ S) => (outer D).Ay_sub i j (he hp)
  obtain ⟨A,hA⟩ := compact_control (Ξy D i j) D.s0 (D.Yb i j) (D.KSy i j) hc
    (fun _ hp => ⟨Ξy_analytic (outer D) (hd hp),((outer D).Yb_differentiableOn i j).analyticAt
      (((outer D).isOpen_Dom i j).mem_nhds (hd hp)),(outer D).deriv_Yb_ne (he hp),
      KSy_eq (outer D) (hd hp)⟩)
  exact ⟨A,fun _ hp => hA _ (hi hp)⟩

def controlled (A : ℝ) : Prop :=
  (∀ i j, ∀ p ∈ D.Ov i j, control (D.G i j) (D.KS i j) p A) ∧
  (∀ i j, ∀ p ∈ D.Ax i j, control (D.Xb i j) (D.KSx i j) p A) ∧
  (∀ i j, ∀ p ∈ D.Ay i j, control (D.Yb i j) (D.KSy i j) p A)

theorem bounds : ∃ A, 0 < A ∧ controlled D A := by
  obtain ⟨A,ha,ha'⟩ := uniform
    (fun ij : Fin D.m × Fin D.m => fun A => ∀ p ∈ D.Ov ij.1 ij.2,
      control (D.G ij.1 ij.2) (D.KS ij.1 ij.2) p A)
    (fun _ _ _ h h' _ hp => (h' _ hp).mono h) (fun ij => smooth_bounds D ij.1 ij.2)
  obtain ⟨B,hb,hb'⟩ := uniform
    (fun ij : Fin D.m × Fin D.δ => fun A => ∀ p ∈ D.Ax ij.1 ij.2,
      control (D.Xb ij.1 ij.2) (D.KSx ij.1 ij.2) p A)
    (fun _ _ _ h h' _ hp => (h' _ hp).mono h) (fun ij => branch_x_bounds D ij.1 ij.2)
  obtain ⟨C,hc,hc'⟩ := uniform
    (fun ij : Fin D.m × Fin D.δ => fun A => ∀ p ∈ D.Ay ij.1 ij.2,
      control (D.Yb ij.1 ij.2) (D.KSy ij.1 ij.2) p A)
    (fun _ _ _ h h' _ hp => (h' _ hp).mono h) (fun ij => branch_y_bounds D ij.1 ij.2)
  exact ⟨A+B+C,by positivity,fun i j p hp => (ha' (i,j) p hp).mono (by linarith),
    fun i j p hp => (hb' (i,j) p hp).mono (by linarith),
    fun i j p hp => (hc' (i,j) p hp).mono (by linarith)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
