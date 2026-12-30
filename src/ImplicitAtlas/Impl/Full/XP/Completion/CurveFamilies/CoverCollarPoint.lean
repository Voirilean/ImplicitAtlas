import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverClosed

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


theorem collar_connected {e : ℕ} (he : 0 < e) (a R : ℝ) :
    IsPreconnected (collar e a R) := by
  have hh : collar e a R = rootExp e '' (Complex.exp ⁻¹' ringDomain a R) := by
    ext w
    exact ⟨fun hw => ⟨_,rootLog_mem hw,rootExp_rootLog he hw.1⟩,by
      rintro ⟨z,hz,rfl⟩
      exact rootExp_mem he hz⟩
  rw [hh]
  exact (ring_log_convex a R).isPreconnected.image _ (rootExp_cont e).continuousOn

def sampleZ (r : ℝ) (e : ℕ) := rootExp e (Complex.log ((3*r/4 : ℝ) : ℂ))

theorem sample_pow {r : ℝ} {e : ℕ} (hr : 0 < r) (he : 0 < e) :
    sampleZ r e ^ e = ((3*r/4 : ℝ) : ℂ) := by
  rw [sampleZ,rootExp_pow he,Complex.exp_log]
  exact_mod_cast (show 3*r/4 ≠ 0 by linarith)

theorem sample_norm {r : ℝ} {e : ℕ} (hr : 0 < r) (he : 0 < e) :
    ‖sampleZ r e ^ e‖ = 3*r/4 := by
  rw [sample_pow hr he,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem sample_inside {r R : ℝ} {e : ℕ} (hr : 0 < r) (he : 0 < e) (hR : r ≤ R) :
    sampleZ r e ∈ collar e (5*r/8) R := by
  rw [collar_mem he (by positivity),sample_norm hr he]
  constructor <;> linarith

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
