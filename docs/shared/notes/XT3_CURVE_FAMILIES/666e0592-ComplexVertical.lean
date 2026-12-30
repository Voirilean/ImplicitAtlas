import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxDeriv

/-! Complex structure on vertical spaces of a holomorphic projection. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {M N E D : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace D N]
  {m : ℕ} (P : AN.NodalCurveFamily N M m)
  (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω P.proj)

include h in
theorem stable_I (x : M) (u : E) (hu : (show TangentSpace 𝓘(ℝ,E) x from u) ∈ P.vertical 𝓘(ℝ,D) 𝓘(ℝ,E) x) :
    (show TangentSpace 𝓘(ℝ,E) x from Complex.I • u) ∈ P.vertical 𝓘(ℝ,D) 𝓘(ℝ,E) x := by
  have hv : (show D from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) P.proj x u) = 0 :=
    (derive h x u).symm.trans (LinearMap.mem_ker.mp hu)
  exact LinearMap.mem_ker.mpr ((derive h x (Complex.I • u)).trans
    (((mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) P.proj x).map_smul Complex.I u).trans
      ((congrArg (fun v : D => Complex.I • v) hv).trans (smul_zero _))))

def complexStructure (x : M) :
    P.vertical 𝓘(ℝ,D) 𝓘(ℝ,E) x →ₗ[ℝ] P.vertical 𝓘(ℝ,D) 𝓘(ℝ,E) x where
  toFun u := ⟨show E from Complex.I • (show E from u.1),stable_I P h x u.1 u.2⟩
  map_add' u w := Subtype.ext (smul_add Complex.I (show E from u.1) w.1)
  map_smul' r u := Subtype.ext (smul_comm Complex.I r (show E from u.1))

include h in
theorem section_regular (s : N → M) (hs : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ω s)
    (he : ∀ x, P.proj (s x) = x) (x : N) : s x ∈ P.smoothLocus 𝓘(ℝ,D) 𝓘(ℝ,E) := by
  have h₁ := (contMDiff_real hs x).mdifferentiableAt (by simp)
  have h₂ := (contMDiff_real h (s x)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp x h₂ h₁
  rw [show P.proj ∘ s = id from funext he,mfderiv_id] at hc
  intro v
  exact ⟨mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) s x v,(DFunLike.congr_fun hc v).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
