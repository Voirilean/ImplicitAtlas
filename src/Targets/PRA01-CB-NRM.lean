import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CB_NRM_jetNormBounds (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U)) : 
    (∀ ab ∈ chartMultiIndices k, (eLpNorm (F ab) p (volume.restrict U)).toReal ≤
      (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal) ∧
    (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal ≤
      ∑ ab ∈ chartMultiIndices k, (eLpNorm (F ab) p (volume.restrict U)).toReal :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.jetNormBounds U hU k p hp F hF

theorem verify_PRA01_CB_NRM_jetNormAdd (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (F G : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U))
    (hG : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) p (volume.restrict U)) : 
    (chartJetNormPow U k p (fun ab x => F ab x + G ab x) ^ (1 / p.toReal)).toReal ≤
    (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal +
    (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.jetNormAdd U hU k p hp F G hF hG

theorem verify_PRA01_CB_NRM_jetNormSmul (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (c : ℝ) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U)) : 
    (chartJetNormPow U k p (fun ab x => c * F ab x) ^ (1 / p.toReal)).toReal =
    |c| * (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.jetNormSmul U hU k p hp c F hF

end
