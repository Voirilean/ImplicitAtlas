import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchBound

/-! Applying the two choices of moving coordinate to the two
branches on each overlap. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : I → BaseModel g n → ℕ → Sol D}

set_option maxHeartbeats 1200000 in
theorem x_bound (a : Fin D.m) (j : Fin D.δ) (U : Set ℂ) (hU : U ⊆ D.Ax a j)
    (hh : (∃ r, r < D.r ∧ ∀ z ∈ U, ‖z‖ ≤ r) ∨
      (∃ r, r < D.δr ∧ ∀ z ∈ U, ‖D.Xb a j z‖ ≤ r))
    (hj : joint (outer D) P φ X Y)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family D P φ X Y σ δ x) (hb : budget l δ N β) (h : restricted D l N β x) :
    cost l δ N (fun i k B => ∀ p ∈ area (BaseModel g n) U, ‖(rhs D P φ X Y σ δ x i k p.2).θx a j p.1‖ ≤ B) := by
  obtain ⟨K,hK,hi,ho⟩ := branch_x_compact D a j
  have hm : K ⊆ (outer D).Dom a j := fun _ hz => (outer D).Ax_sub _ _ (ho hz)
  have hk : axis_region D P a (D.X j) (X j) (Y j) (D.Ax a j) K := by
    refine ⟨⟨D.isOpen_Ax a j,hK,hi,fun z hz =>
      ⟨analyticAt_shift (Ξx_analytic (outer D) (hm hz)),(outer D).deriv_Xb_ne (ho hz)⟩⟩,?_,?_⟩
    · intro z hz
      obtain ⟨h1,_,h2,_⟩ := hj.2 a j z (hm hz)
      refine ⟨h1,h2,?_⟩
      filter_upwards [((outer D).isOpen_Dom a j).mem_nhds (hm hz)] with w hw
      exact (hj.2 a j w hw).2.1
    intro z hz
    have he := (hj.2 a j z (hm (hi hz))).2.2.2
    exact ⟨hz.1,mem_ball_zero_iff.mpr (D.work_bound hz.2.1).1,
      he.trans ((mul_eq_zero.mp (D.Xb_mul_Yb (D.Ax_sub _ _ hz))).resolve_left hz.2.2)⟩
  obtain ⟨hu,hv⟩ := on_axes D h (area_norm (BaseModel g n) U) j
  refine branch_bound D P (c := fun i k v => (rhs D P φ X Y σ δ x i k v).θx a j)
     (u := fun z => z.u j) (v := fun z => z.uy j) hk hU hh hδ hn hb h ?_ hu hv
  intro i k p z hz
  refine ⟨(hx i p k).1.2.1.2.1 a j z hz,rfl,?_⟩
  have he := (hx i p k).2.2.2.1 a j z hz
  rw [← coeff_Xb D (D.Ax_sub _ _ hz)] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem y_bound (a : Fin D.m) (j : Fin D.δ) (U : Set ℂ) (hU : U ⊆ D.Ay a j)
    (hh : (∃ r, r < D.r ∧ ∀ z ∈ U, ‖z‖ ≤ r) ∨
      (∃ r, r < D.δr ∧ ∀ z ∈ U, ‖D.Yb a j z‖ ≤ r))
    (hj : joint (outer D) P φ X Y)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family D P φ X Y σ δ x) (hb : budget l δ N β) (h : restricted D l N β x) :
    cost l δ N (fun i k B => ∀ p ∈ area (BaseModel g n) U, ‖(rhs D P φ X Y σ δ x i k p.2).θy a j p.1‖ ≤ B) := by
  obtain ⟨K,hK,hi,ho⟩ := branch_y_compact D a j
  have hm : K ⊆ (outer D).Dom a j := fun _ hz => (outer D).Ay_sub _ _ (ho hz)
  have hk : axis_region D P a (D.Y j) (Y j) (X j) (D.Ay a j) K := by
    refine ⟨⟨D.isOpen_Ay a j,hK,hi,fun z hz =>
      ⟨analyticAt_shift (Ξy_analytic (outer D) (hm hz)),(outer D).deriv_Yb_ne (ho hz)⟩⟩,?_,?_⟩
    · intro z hz
      obtain ⟨h2,_,h1,_⟩ := hj.2 a j z (hm hz)
      refine ⟨h1,h2,?_⟩
      filter_upwards [((outer D).isOpen_Dom a j).mem_nhds (hm hz)] with w hw
      exact (hj.2 a j w hw).2.2.2
    intro z hz
    have he := (hj.2 a j z (hm (hi hz))).2.1
    exact ⟨hz.1,mem_ball_zero_iff.mpr (D.work_bound hz.2.1).2,
      he.trans ((mul_eq_zero.mp (D.Xb_mul_Yb (D.Ay_sub _ _ hz))).resolve_right hz.2.2)⟩
  obtain ⟨hu,hv⟩ := on_axes D h (area_norm (BaseModel g n) U) j
  refine branch_bound D P (c := fun i k v => (rhs D P φ X Y σ δ x i k v).θy a j)
     (u := fun z => z.uy j) (v := fun z => z.u j) hk hU hh hδ hn hb h ?_ hv hu
  intro i k p z hz
  refine ⟨(hx i p k).1.2.1.2.2 a j z hz,rfl,?_⟩
  have he := (hx i p k).2.2.2.2.1 a j z hz
  rw [← coeff_Yb D (D.Ay_sub _ _ hz)] at he
  exact he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
