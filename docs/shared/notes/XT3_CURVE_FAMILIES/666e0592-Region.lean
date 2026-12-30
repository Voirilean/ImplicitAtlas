import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bounds

/-! Compact neighbourhoods for the three kinds of overlaps,
inside the corresponding open overlaps of the next cover. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem smooth_compact (i j : Fin D.m) :
    ∃ K, IsCompact K ∧ D.Ov i j ⊆ K ∧ K ⊆ (outer D).Ov i j := by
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
  exact ⟨S,hc,hi,he⟩

theorem branch_x_compact (i : Fin D.m) (j : Fin D.δ) :
    ∃ K, IsCompact K ∧ D.Ax i j ⊆ K ∧ K ⊆ (outer D).Ax i j := by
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
  exact ⟨S,hc,hi,he⟩

theorem branch_y_compact (i : Fin D.m) (j : Fin D.δ) :
    ∃ K, IsCompact K ∧ D.Ay i j ⊆ K ∧ K ⊆ (outer D).Ay i j := by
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
  exact ⟨S,hc,hi,he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
