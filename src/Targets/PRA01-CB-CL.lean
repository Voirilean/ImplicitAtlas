import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.WeakClosedGraph

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CB_CL_weakDerivLimit (U : Set PlaneCoord) (hU : IsOpen U) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (v : PlaneCoord)
    (f g : ℕ → Lp ℝ p (volume.restrict U)) (F G : Lp ℝ p (volume.restrict U))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (eLpNorm (fun x => f n x - F x) p (volume.restrict U)).toReal < ε)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (eLpNorm (fun x => g n x - G x) p (volume.restrict U)).toReal < ε)
    (hd : ∀ n, chartWeakDeriv U v (f n) (g n)) : chartWeakDeriv U v F G :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.weakDerivLimit U hU p hp v f g F G hf hg hd

end
