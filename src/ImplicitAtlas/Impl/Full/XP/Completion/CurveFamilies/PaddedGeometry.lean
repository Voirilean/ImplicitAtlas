import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PaddedFamily
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ComplexVertical

/-! The real nodal geometry of a product family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable {m : ℕ}
  (σ : Fin m → base F hg U → total F hg U)
  (hσ : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (σ i))
  (hs : ∀ i b, proj F hg U (σ i b) = b)
  (hd : ∀ b, Function.Injective (fun i => σ i b))

theorem regular_open :
    IsOpen ((family F hg U σ hσ hs hd).smoothLocus
      𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r))) := by
  have he : (family F hg U σ hσ hs hd).smoothLocus
      𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r)) =
      oldTotal F hg U ⁻¹' F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) :=
    Set.ext (regular F hg U)
  rw [he]
  exact F.geom.open_smooth.preimage (left_hol (totalChange hg r) U).continuous

def geom : AN.NodalGeometry (family F hg U σ hσ hs hd)
    𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r)) where
  base := inferInstanceAs (IsManifold 𝓘(ℝ,BaseModel g (n+r)) ∞ (base F hg U))
  total := inferInstanceAs (IsManifold 𝓘(ℝ,TotalModel g (n+r)) ∞ (total F hg U))
  base_finite := inferInstance
  total_finite := inferInstance
  base_hausdorff := by
    haveI := F.geom.base_hausdorff
    exact inferInstanceAs (T2Space (base F hg U))
  total_hausdorff := by
    haveI := F.geom.total_hausdorff
    exact inferInstanceAs (T2Space (total F hg U))
  projection := contMDiff_real (proj_hol F hg U)
  sections i := contMDiff_real (hσ i)
  marked_smooth i := section_regular _ (proj_hol F hg U) (σ i) (hσ i) (hs i)
  open_smooth := regular_open F hg U σ hσ hs hd
  nodes := nodes F hg U _ rfl
  norm := fnorm F hg U σ hσ hs hd
  j x _ := complexStructure _ (proj_hol F hg U) x
  sq x _ v := Subtype.ext (by
    show Complex.I • (Complex.I • (show TotalModel g (n+r) from v.1)) = -(show TotalModel g (n+r) from v.1)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul])
  smooth_j := ⟨jbundle (E := TotalModel g (n+r)) (M := total F hg U),contMDiff_jbundle.contMDiffOn,
    fun _ _ _ => rfl⟩
  compatible b z _ v := Subtype.ext (by
    have hh := nu_hol F hg U b
    show Complex.I • (show TotalModel g (n+r) from mfderiv 𝓘(ℝ,ℂ)
      𝓘(ℝ,TotalModel g (n+r)) (nu F hg U b) z v) =
      (show TotalModel g (n+r) from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g (n+r))
        (nu F hg U b) z (Complex.I * (show ℂ from v)))
    rw [derive hh,derive hh]
    exact ((mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+r)) (nu F hg U b) z).map_smul
      Complex.I (show ℂ from v)).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
