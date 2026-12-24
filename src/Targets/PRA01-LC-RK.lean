import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel

open MeasureTheory
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

theorem verify_PRA01_LC_RK_word (w : List PlaneCoord) (f : PlaneCoord → ℝ)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (x : PlaneCoord) :
    chartWordDeriv w f x = iteratedFDeriv ℝ w.length f x (fun i => w.get i) :=
  chartWordDeriv_eq_iteratedFDeriv w f hf x

theorem verify_PRA01_LC_RK_expand (j : ℕ) (u : PlaneCoord → ℝ) (hu : ∀ m : ℕ, ContDiff ℝ m u)
    (x : PlaneCoord) :
    ‖iteratedFDeriv ℝ j u x‖ ≤
      (2 : ℝ) ^ j * ∑ v : Fin j → Fin 2, |chartWordDeriv (List.ofFn fun i => planeDir (v i)) u x| :=
  norm_iteratedFDeriv_le j u hu x

theorem verify_PRA01_LC_RK_kernel (z₀ : PlaneCoord) (r : ℝ) (hr : 0 < r) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (m : ℕ) (hmp : 2 < (m : ℝ≥0∞) * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, Memℒp g p (volume.restrict (Metric.ball z₀ r)) →
      ∀ x ∈ closure (Metric.ball z₀ r),
        rieszKernelIntegral z₀ r m g x ≤
          C * (eLpNorm g p (volume.restrict (Metric.ball z₀ r))).toReal :=
  rieszKernelIntegral_le z₀ r hr p hp m hmp
