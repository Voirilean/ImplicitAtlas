import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra

/-- Pardon B.1 (B.1.6), B.4: the algebraic facts (linearity, triangle inequality, homogeneity). -/
theorem verify_PRA01_SB_ALG_restrict {ι : Type*} [Fintype ι] (U V : Set PlaneCoord) (hV : IsOpen V)
    (hVU : V ⊆ U) (k : ℕ) (p : ℝ≥0∞) {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k p f) :
    IsChartSobolevVec V k p f :=
  isChartSobolevVec_restrict U V hV hVU k p hf

theorem verify_PRA01_SB_ALG_normRestrict {ι : Type*} [Fintype ι] (U V : Set PlaneCoord) (hV : IsOpen V)
    (hVU : V ⊆ U) (k : ℕ) (p : ℝ≥0∞) {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k p f) :
    chartSobolevNormVec V k p f ≤ chartSobolevNormVec U k p f :=
  chartSobolevNormVec_restrict U V hV hVU k p hf

theorem verify_PRA01_SB_ALG_zero (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) : chartSobolevNorm U k p (fun _ => 0) = 0 :=
  chartNorm_zero U hU k p hp

theorem verify_PRA01_SB_ALG_add (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) :
    chartSobolevNorm U k p (fun x => f x + g x) ≤ chartSobolevNorm U k p f + chartSobolevNorm U k p g :=
  chartNorm_add_le U hU k p hp f g hf hg

theorem verify_PRA01_SB_ALG_smul (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (c : ℝ) (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    chartSobolevNorm U k p (fun x => c * f x) = |c| * chartSobolevNorm U k p f :=
  chartNorm_smul U hU k p hp c f hf

theorem verify_PRA01_SB_ALG_zeroIff (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    chartSobolevNorm U k p f = 0 ↔ f =ᵐ[volume.restrict U] 0 :=
  chartNorm_eq_zero_iff U hU k p hp f hf

theorem verify_PRA01_SB_ALG {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) :
    SobolevSectionsLinear S T k p ∧ SectionNormTriangle S T k p ∧ SectionNormHomogeneous S T k p :=
  sectionAlgebraFacts S T k p hp
