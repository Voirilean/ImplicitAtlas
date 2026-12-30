import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Expand

/-! Every exterior point admits an inward transition. In particular the
outer part of either branch maps to the inner part of a smooth chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)


theorem exterior (j : Fin D.δ) (y : F.T) (hy : F.F.proj y = b)
    (ho : y ∈ (outer D).O j) (he : y ∉ D.O j) :
    ∃ i, ∃ z ∈ ball (0 : ℂ) D.r, D.ψ i z b = y := by
  apply D.exists_exterior_disc y hy
  rintro k ⟨hk,-⟩
  by_cases h : j = k
  · exact he (h.symm ▸ hk)
  exact disjoint_left.mp (D.hdisj j k h) ((outer D).O_subset j ho) (D.O_subset k hk)

theorem exterior_x (j : Fin D.δ) {p : ℂ} (hp : ‖p‖ < (outer D).δr) (he : D.δr ≤ ‖p‖) :
    ∃ i, ∃ z ∈ ball (0 : ℂ) D.r, z ∈ (outer D).Ax i j ∧ D.Xb i j z = p := by
  have h0 : ‖(0 : ℂ)‖ < (outer D).δr := by rw [norm_zero]; exact (outer D).hδr
  obtain ⟨ho,hb,hx,hy⟩ := (outer D).work_inverse j b D.hbVn p 0 hp h0
    (by rw [mul_zero,(outer D).hτb])
  have h : D.Z j b p 0 ∉ D.O j := by
    intro hz
    apply (not_lt.mpr he)
    have hn : ‖(outer D).X j ((outer D).Z j b p 0)‖ < D.δr := (D.work_bound hz).1
    rwa [hx] at hn
  obtain ⟨i,z,hz,eq⟩ := exterior D j _ hb ho h
  have h' : D.Xb i j z = p := by
    unfold WorkingCover.Xb
    rw [eq]
    exact hx
  refine ⟨i,z,hz,⟨ball_subset_ball (r_lt D).le hz,?_,?_⟩,h'⟩
  · exact eq.symm ▸ ho
  · change D.Xb i j z ≠ 0
    rw [h']
    exact norm_pos_iff.mp (D.hδr.trans_le he)

theorem exterior_y (j : Fin D.δ) {p : ℂ} (hp : ‖p‖ < (outer D).δr) (he : D.δr ≤ ‖p‖) :
    ∃ i, ∃ z ∈ ball (0 : ℂ) D.r, z ∈ (outer D).Ay i j ∧ D.Yb i j z = p := by
  have h0 : ‖(0 : ℂ)‖ < (outer D).δr := by rw [norm_zero]; exact (outer D).hδr
  obtain ⟨ho,hb,hx,hy⟩ := (outer D).work_inverse j b D.hbVn 0 p h0 hp
    (by rw [zero_mul,(outer D).hτb])
  have h : D.Z j b 0 p ∉ D.O j := by
    intro hz
    apply (not_lt.mpr he)
    have hn : ‖(outer D).Y j ((outer D).Z j b 0 p)‖ < D.δr := (D.work_bound hz).2
    rwa [hy] at hn
  obtain ⟨i,z,hz,eq⟩ := exterior D j _ hb ho h
  have h' : D.Yb i j z = p := by
    unfold WorkingCover.Yb
    rw [eq]
    exact hy
  refine ⟨i,z,hz,⟨ball_subset_ball (r_lt D).le hz,?_,?_⟩,h'⟩
  · exact eq.symm ▸ ho
  · change D.Yb i j z ≠ 0
    rw [h']
    exact norm_pos_iff.mp (D.hδr.trans_le he)

theorem inward (i : Fin D.m) {p : ℂ} (hp : p ∈ ball (0 : ℂ) (outer D).r) :
    (∃ j, p ∈ (outer D).Ov i j ∧ D.G i j p ∈ ball (0 : ℂ) D.r) ∨
    (∃ j, p ∈ (outer D).Ax i j ∧ D.Xb i j p ∈ ball (0 : ℂ) D.δr) ∨
    (∃ j, p ∈ (outer D).Ay i j ∧ D.Yb i j p ∈ ball (0 : ℂ) D.δr) := by
  have hp' : p ∈ ball (0 : ℂ) 1 := (outer D).ball_sub hp
  rcases D.hcov _ (D.psi_mem i hp').2.1 with ⟨j,q,hq,eq⟩|⟨j,ho,hx,hy⟩
  · have hq' : q ∈ ball (0 : ℂ) D.r := ball_subset_ball (by linarith [D.r_lo]) hq
    refine Or.inl ⟨j,⟨hp,q,ball_subset_ball (r_lt D).le hq',eq⟩,?_⟩
    unfold WorkingCover.G
    rw [← eq,(D.psi_mem j (D.ball_sub hq')).2.2]
    exact hq'
  have ho' := sub_region D j ho
  by_cases he : D.X j (D.ψ i p b) = 0
  · have hn := not_node D hp' (D.O_subset j ho)
    exact Or.inr (Or.inr ⟨j,⟨hp,ho',fun h => hn ⟨he,h⟩⟩,
      mem_ball_zero_iff.mpr (hy.trans (by linarith [D.hδr]))⟩)
  exact Or.inr (Or.inl ⟨j,⟨hp,ho',he⟩,mem_ball_zero_iff.mpr (hx.trans (by linarith [D.hδr]))⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
