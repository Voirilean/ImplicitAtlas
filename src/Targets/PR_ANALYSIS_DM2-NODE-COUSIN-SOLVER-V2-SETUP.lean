import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.Setup.Basic
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.NodalDatum
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.SolveAux
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin (cf Maj)
open Set Filter Metric

theorem verify_pr_analysis_dm2_node_cousin_solver_v2_setup :   ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ (D : WorkingCover F b),
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (Vn' : Set Q.B) (Oplus' O' : Fin D.δ → Set Q.T) (X' Y' : Fin D.δ → Q.T → ℂ)
      (τ' : Fin D.δ → Q.B → ℂ),
      (hVn' : IsOpen Vn') →
      (hcVn' : c ∈ Vn') →
      (hOplus' : ∀ j, IsOpen (Oplus' j)) →
      (hO' : ∀ j, IsOpen (O' j)) →
      (hO_eq' : ∀ j, O' j = {z | z ∈ Oplus' j ∧ ‖X' j z‖ < D.δr ∧ ‖Y' j z‖ < D.δr}) →
      (hpO' : ∀ j, (Q.realise c (e.hom (D.q j))).val ∈ O' j) →
      (hX' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (Oplus' j)) →
      (hY' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (Oplus' j)) →
      (hτ' : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') →
      (hX0' : ∀ j, X' j (Q.realise c (e.hom (D.q j))).val = 0) →
      (hY0' : ∀ j, Y' j (Q.realise c (e.hom (D.q j))).val = 0) →
      (hτc : ∀ j, τ' j c = 0) →
      (hproj' : ∀ j, ∀ z ∈ Oplus' j, Q.F.proj z ∈ Vn') →
      (hbound' : ∀ j, ∀ z ∈ Oplus' j, ‖X' j z‖ < D.δrPlus ∧ ‖Y' j z‖ < D.δrPlus) →
      (hprod' : ∀ j, ∀ z ∈ Oplus' j, X' j z * Y' j z = τ' j (Q.F.proj z)) →
      (hinj' : ∀ j, ∀ z ∈ Oplus' j, ∀ z' ∈ Oplus' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') →
      (hns' : ∀ j, ∀ z ∈ Oplus' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) →
      (hsurj' : ∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < D.δrPlus → ‖y‖ < D.δrPlus → x * y = τ' j a →
        ∃ z ∈ Oplus' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) →
      (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ Oplus' j)) →
      (hmatchX : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
        D.X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        D.Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) →
      (hdisj' : ∀ j j', j ≠ j' → Disjoint (Oplus' j) (Oplus' j')) →
      (hmark_node' : ∀ j k, Q.F.mark k c ∉ Oplus' j) →
      
    ∀ (V' : Set Q.B) (W' : Fin D.m → Set Q.T) (φ' : Fin D.m → Q.T → ℂ)
      (ψ' : Fin D.m → ℂ → Q.B → Q.T),
      (hV' : IsOpen V') →
      (hcV' : c ∈ V') →
      (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
          ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
        (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
      (hcover' : ∀ y : Q.T, Q.F.proj y = c →
        (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ' i z c = y) ∨
          ∃ j, y ∈ O' j ∧ ‖X' j y‖ < D.δr / 2 ∧ ‖Y' j y‖ < D.δr / 2) →
      (hmatchψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
      (hmarks : ∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
        ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
      (hlin : ∀ r : ℝ, 3/4 ≤ r → r < 1 →
        let Ov : Fin D.m → Fin D.m → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, D.ψ j z' b = D.ψ i z b}
        let G : Fin D.m → Fin D.m → ℂ → ℂ := fun i j z => D.φ j (D.ψ i z b)
        let KS : Fin D.m → Fin D.m → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v) /
            deriv (G i j) z
        let δw : (Fin D.m → ℂ → ℂ) → Fin D.m → Fin D.m → ℂ → ℂ := fun w i j z =>
          w j (G i j z) / deriv (G i j) z - w i z
        let VF : (Fin D.m → ℂ → ℂ) → Prop := fun w =>
          (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
          (∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → w i 0 = 0)
        let dτ : BaseModel g n → Fin D.δ → ℂ := fun v j =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b v)
        let Xb : Fin D.m → Fin D.δ → ℂ → ℂ := fun i j z => D.X j (D.ψ i z b)
        let Yb : Fin D.m → Fin D.δ → ℂ → ℂ := fun i j z => D.Y j (D.ψ i z b)
        let Ax : Fin D.m → Fin D.δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.X j (D.ψ i z b) ≠ 0}
        let Ay : Fin D.m → Fin D.δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.Y j (D.ψ i z b) ≠ 0}
        let KSx : Fin D.m → Fin D.δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ i z s)) b v) /
            deriv (Xb i j) z
        let KSy : Fin D.m → Fin D.δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ i z s)) b v) /
            deriv (Yb i j) z
        let δx : (Fin D.m → ℂ → ℂ) → (Fin D.δ → ℂ → ℂ) → Fin D.m → Fin D.δ → ℂ → ℂ := fun w u i j z =>
          u j (Xb i j z) / deriv (Xb i j) z - w i z
        let δy : (Fin D.m → ℂ → ℂ) → (Fin D.δ → ℂ → ℂ) → Fin D.m → Fin D.δ → ℂ → ℂ := fun w u i j z =>
          u j (Yb i j z) / deriv (Yb i j) z - w i z
        let VFB : (Fin D.δ → ℂ → ℂ) → Prop := fun u =>
          ∀ j, DifferentiableOn ℂ (u j) (Metric.ball (0 : ℂ) D.δr) ∧ u j 0 = 0
        ∃ C : ℝ, 0 < C ∧
          (∀ (M : ℝ) (θ : Fin D.m → Fin D.m → ℂ → ℂ) (θx θy : Fin D.m → Fin D.δ → ℂ → ℂ)
              (s : Fin D.δ → ℂ),
            (∀ i j, DifferentiableOn ℂ (θ i j) (Ov i j)) →
            (∀ i j, ∀ z ∈ Ov i j, ‖θ i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ov i k →
              θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
            (∀ i j, DifferentiableOn ℂ (θx i j) (Ax i j) ∧ DifferentiableOn ℂ (θy i j) (Ay i j)) →
            (∀ i j, ∀ z ∈ Ax i j, ‖θx i j z‖ ≤ M) →
            (∀ i j, ∀ z ∈ Ay i j, ‖θy i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ax i k →
              θ i j z = θx i k z - θx j k (G i j z) / deriv (G i j) z) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ay i k →
              θ i j z = θy i k z - θy j k (G i j z) / deriv (G i j) z) →
            (∀ j, ‖s j‖ ≤ M) →
            ∃ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ) (u uy : Fin D.δ → ℂ → ℂ),
              VF w ∧ VFB u ∧ VFB uy ∧ ‖v‖ ≤ C * M ∧
              (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖u j ζ‖ ≤ C * M ∧ ‖uy j ζ‖ ≤ C * M) ∧
              (∀ i j, ∀ z ∈ Ov i j, θ i j z = KS i j v z + δw w i j z) ∧
              (∀ i j, ∀ z ∈ Ax i j, θx i j z = KSx i j v z + δx w u i j z) ∧
              (∀ i j, ∀ z ∈ Ay i j, θy i j z = KSy i j v z + δy w uy i j z) ∧
              (∀ j, dτ v j = s j)) ∧
          (∀ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ) (u uy : Fin D.δ → ℂ → ℂ),
            VF w → VFB u → VFB uy →
            (∀ i j, ∀ z ∈ Ov i j, KS i j v z + δw w i j z = 0) →
            (∀ i j, ∀ z ∈ Ax i j, KSx i j v z + δx w u i j z = 0) →
            (∀ i j, ∀ z ∈ Ay i j, KSy i j v z + δy w uy i j z = 0) →
            (∀ j, dτ v j = 0) →
            v = 0 ∧ (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, u j ζ = 0 ∧ uy j ζ = 0))) →
    ∃ ND : NodalDatum (BaseModel g n) D.m D.δ,
      ND.LinearSolvable ∧
      (∀ i j, ND.Ω i j = ball 0 1 ∩ (fun z => D.ψ i z b) ⁻¹' D.W j) ∧
      (∀ i, ND.marked i ↔ ∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
      ND.δr = D.δr ∧
      (∀ i j, ND.Nm i j = {z | z ∈ ball 0 1 ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 ∧ ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2}) ∧
      (∀ i j, ND.Nc i j = {z | z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ) ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2 ∧ ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2}) ∧
      (∀ i j z s, ND.g i j z s = D.Φ i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.g' i j z s = φ' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ i j z s, ND.x i j z s = Ξx D i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.y i j z s = Ξy D i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.x' i j z s = X' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ i j z s, ND.y' i j z s = Y' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ j s, ND.τ j s = D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))) ∧
      (∀ j s, ND.τ' j s = τ' j (coord Q c s)) := nodal_datum
