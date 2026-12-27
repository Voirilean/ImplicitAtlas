import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic

open scoped NNReal ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Gromov 紧性：非恒定全纯分支的能量能隙（McDuff–Salamon Prop. 4.1.4）。 -/
theorem verify_XT3_GROMOV_WITTEN_COMPACT_ENERGY_GAP :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
      ∃ δ : ℝ, 0 < δ ∧ ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
        IsHolomorphicOnNormalization J S (id : S.carrier → S.carrier) f →
        ∀ A : Set S.carrier, IsClopen A → IsConnected A →
          (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) →
          ENNReal.ofReal δ ≤ surfaceEnergy J S f A :=
  @ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.proved
