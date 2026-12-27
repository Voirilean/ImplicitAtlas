import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_APPROX_PERTURB_COMPACT :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∀ (τ : FloerPullbackTransport x.raw)
        (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
        (hU : U.weighted x.raw.k x.raw.δ),
        ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
        (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
          U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
            else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
        (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom) →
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
        ∀ (e : W ≃L[ℝ] W₀) (f : Y ≃L[ℝ] Y₀),
          (∀ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ → ms₀.rel (e w) (τ.along U ξ)) →
          (∀ (w : Y) (η : FloerForms x.raw), mt.rel w η → mt₀.rel (f w) (τ.forms U η)) →
          IsCompactOperator (fun w : W₀ =>
            ((f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W)) - A₀) w) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.proved
