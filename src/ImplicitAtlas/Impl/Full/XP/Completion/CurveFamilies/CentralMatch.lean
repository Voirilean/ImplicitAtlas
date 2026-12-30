import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeAgreement

/-! Fixed central coordinates in the new node charts and coverage of both central fibres. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)
    {a : BaseModel g n → BaseModel g n}
    {U : Fin D.m → ℂ × BaseModel g n → ℂ} {A B : Fin D.δ → ℂ × BaseModel g n → ℂ}
    {X Y : Fin D.δ → Q.T → ℂ} {τ : Fin D.δ → Q.B → ℂ}
    {φ : Fin D.m → Q.T → ℂ} {ψ : Fin D.m → ℂ → Q.B → Q.T}
    {V : Set Q.B} {W : Fin D.m → Set Q.T}
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)

    {O : Fin D.δ → Set Q.T} {N : Set Q.B} {s : ℝ}

variable {R : ℝ}

theorem central_match (hl : linked D Q c e O X Y) (hc : c ∈ N)
    (hd : D.δr < s) (hs : s < R) (j : Fin D.δ)
    (ha : regular R (A j)) (hb : regular R (B j)) (x : (F.obj b).val.curve.C) :
    let y := (F.realise b x).val
    let z := (Q.realise c (e.hom x)).val
    let P := patch Q c (O j) N s D.δr (X j) (Y j) (A j) (B j)
    (y ∈ D.O j ↔ z ∈ P) ∧
    (y ∈ D.O j → D.X j y = change Q c (X j) (Y j) (A j) (B j) z ∧
      D.Y j y = change Q c (Y j) (X j) (B j) (A j) z) := by
  intro y z P
  have hpr : Q.F.proj z = c := (Q.realise c _).property
  have hr := D.hδr.trans (hd.trans hs)
  have hh : z ∈ O j → ‖X j z‖ < s → ‖Y j z‖ < s →
      D.X j y = change Q c (X j) (Y j) (A j) (B j) z ∧
      D.Y j y = change Q c (Y j) (X j) (B j) (A j) z := by
    intro ho hx hy
    rw [change,change,hpr,param_zero,action_fixed ha hb hr (hx.trans hs) (hy.trans hs),
      action_fixed hb ha hr (hy.trans hs) (hx.trans hs)]
    exact hl.2 j x ((hl.1 j x).mpr ho)
  have forward : y ∈ D.O j → z ∈ P := by
    intro h
    have hm := D.O_subset j h
    have ho : z ∈ O j := (hl.1 j x).mp hm
    obtain ⟨hx,hy⟩ := D.work_bound h
    have h₀ : D.X j y = X j z ∧ D.Y j y = Y j z := hl.2 j x hm
    have hx' : ‖X j z‖ < s := by rw [← h₀.1]; exact hx.trans hd
    have hy' : ‖Y j z‖ < s := by rw [← h₀.2]; exact hy.trans hd
    obtain ⟨he,hf⟩ := hh ho hx' hy'
    exact ⟨⟨ho,by rwa [hpr],hx',hy'⟩,by rwa [← he],by rwa [← hf]⟩
  refine ⟨⟨forward,?_⟩,fun h => hh (forward h).1.1 (forward h).1.2.2.1 (forward h).1.2.2.2⟩
  rintro ⟨⟨ho,_,hx,hy⟩,ha,hb⟩
  obtain ⟨he,hf⟩ := hh ho hx hy
  rw [D.hO_eq]
  exact ⟨(hl.1 j x).mpr ho,by rwa [he],by rwa [hf]⟩

theorem cover_target (x : (F.obj b).val.curve.C) :
    (∃ j, (F.realise b x).val ∈ D.O j) ∨
    ∃ i, ∃ z ∈ ball (0 : ℂ) (1/2), D.ψ i z b = (F.realise b x).val := by
  rcases D.hcov _ (F.realise b x).property with h|⟨j,h,_⟩
  · exact Or.inr h
  exact Or.inl ⟨j,h⟩

theorem cover_source (he : matched D Q c e ψ)
    (hl : ∀ j, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val ∈ D.O j ↔ (Q.realise c (e.hom x)).val ∈ O j)
    (x : (Q.obj c).val.curve.C) :
    (∃ j, (Q.realise c x).val ∈ O j) ∨
    ∃ i, ∃ z ∈ ball (0 : ℂ) (1/2), ψ i z c = (Q.realise c x).val := by
  obtain ⟨y,rfl⟩ := e.hom.surjective x
  rcases cover_target D y with ⟨j,hj⟩|⟨i,z,hz,h⟩
  · exact Or.inl ⟨j,(hl j y).mp hj⟩
  exact Or.inr ⟨i,z,hz,(he i z (ball_subset_ball (by norm_num) hz) y h.symm).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
