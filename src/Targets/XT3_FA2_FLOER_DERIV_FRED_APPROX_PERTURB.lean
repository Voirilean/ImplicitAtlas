import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_APPROX_PERTURB :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∃ (O : Set (x.raw.target.M × x.raw.target.M)),
        IsOpen O ∧ (∀ m : x.raw.target.M, (m, m) ∈ O) ∧
        ∀ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
          (hU : U.weighted x.raw.k x.raw.δ),
          ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
          (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
            U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
              else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
          (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ O) →
          ∀ (W Y : Type)
            [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
            [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
            (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
            RealizesFloerDerivativeOn ms mt A →
          ∀ (W₀ Y₀ : Type)
            [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
            [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
            (ms₀ : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W₀)
            (mt₀ : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y₀)
            (A₀ : W₀ →L[ℝ] Y₀),
            RealizesFloerDerivativeOn ms₀ mt₀ A₀ →
          ∃ (e : W ≃L[ℝ] W₀) (f : Y ≃L[ℝ] Y₀),
            ∀ ε : ℝ, 0 < ε →
              ∃ (K E : W₀ →L[ℝ] Y₀),
                IsCompactOperator (fun w : W₀ => K w) ∧
                ‖E‖ < ε ∧
                (f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W)) = A₀ + E + K :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.proved
