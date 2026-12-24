import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CB_ALG_zeroJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) : HasChartWeakJet U k p (fun _ => 0) (fun _ _ => 0) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.zeroJet U k p

theorem verify_PRA01_CB_ALG_addJet (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ)
    (F G : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : HasChartWeakJet U k p f F) (hG : HasChartWeakJet U k p g G) : HasChartWeakJet U k p (fun x => f x + g x) (fun ab x => F ab x + G ab x) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.addJet U hU k p hp f g F G hF hG

theorem verify_PRA01_CB_ALG_smulJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (c : ℝ)
    (f : PlaneCoord → ℝ) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : HasChartWeakJet U k p f F) : HasChartWeakJet U k p (fun x => c * f x) (fun ab x => c * F ab x) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet U k p c f F hF

theorem verify_PRA01_CB_ALG_congrJet (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f g : PlaneCoord → ℝ)
    (F : ℕ × ℕ → PlaneCoord → ℝ) (hfg : f =ᵐ[volume.restrict U] g)
    (hF : HasChartWeakJet U k p f F) : HasChartWeakJet U k p g F :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.congrJet U k p f g F hfg hF

end
