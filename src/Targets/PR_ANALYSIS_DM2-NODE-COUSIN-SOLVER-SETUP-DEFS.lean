import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.SetupDefs

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.NodalDatum
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
open Set Filter Metric

theorem verify_pr_analysis_dm2_node_cousin_solver_setup_defs :
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i j : Fin m),
    D.overlap r i j = {z | z ∈ ball (0 : ℂ) r ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ ball (0 : ℂ) r}) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i : Fin m) (j : Fin δ),
    D.Ax r i j = {z | z ∈ ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.x i j z 0 ≠ 0 ∧
      ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr}) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i : Fin m) (j : Fin δ),
    D.Ay r i j = {z | z ∈ ball (0 : ℂ) r ∧ z ∈ D.Nm i j ∧ D.y i j z 0 ≠ 0 ∧
      ‖D.x i j z 0‖ < D.δr ∧ ‖D.y i j z 0‖ < D.δr}) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i j : Fin m), D.overlap r i j ⊆ ball (0 : ℂ) r) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i : Fin m) (j : Fin δ), D.Ax r i j ⊆ D.Nm i j) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i : Fin m) (j : Fin δ), D.Ay r i j ⊆ D.Nm i j) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i : Fin m) (j : Fin δ) (z : ℂ), D.xb i j z = D.x i j z 0) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (i j : Fin m) (z : ℂ), D.Gc i j z = D.g i j z 0) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (x : Sol D), D.Adm r x ↔ D.VF r x.w ∧ D.VFB x.u ∧ D.VFB x.uy) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m δ : ℕ} (D : NodalDatum E m δ)
      (r : ℝ) (i j : Fin m), D.KΩ r i j =
    {z | z ∈ closedBall (0 : ℂ) r ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ closedBall (0 : ℂ) r}) ∧
  (∀ (g n : ℕ) (Q : CurveFamilyData g n) (c : Q.B), coord Q c 0 = c) ∧
  (∀ (g n : ℕ) (Q : CurveFamilyData g n) (c : Q.B) {m : ℕ}
      (ψ' : Fin m → ℂ → Q.B → Q.T) (i : Fin m) (z : ℂ) (s : BaseModel g n),
    Ψ' Q c ψ' i (z, s) = ψ' i z (coord Q c s))

:= by
  refine ⟨fun D r i j => rfl, fun D r i j => rfl, fun D r i j => rfl,
    fun D r i j z hz => hz.1, fun D r i j z hz => hz.2.1, fun D r i j z hz => hz.2.1,
    fun D r i j z => rfl, fun D i j z => rfl, fun D r x => Iff.rfl,
    fun D r i j => rfl, fun g n Q c => coord_zero Q c, ?_⟩
  intro g n Q c m ψ' i z s
  rfl
