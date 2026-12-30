import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Retain
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ReadParameter

/-! Kodaira--Spencer injectivity after adjoining freely moving marks. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable
  (σ : Fin (n+r) → base F hg U → total F hg U)
  (hσ : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (σ i))
  (hs : ∀ i b, proj F hg U (σ i b) = b)
  (hd : ∀ b, Function.Injective (fun i => σ i b))

variable (ι : Fin n ↪ Fin (n+r))
  (hι : ∀ i, σ (ι i) = oldMark F hg U i)

def larger := data F hg U σ hσ hs hd (keep_stable F hg U σ hσ hs hd ι hι)

set_option maxHeartbeats 1200000 in
theorem independent (b : base F hg U) (hks : KSInjective F (oldBase F hg U b))
    (j : Fin r → Fin (n+r)) (κ : Fin r → F.T → ℂ)
    (hκ : ∀ i, ContMDiffAt 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,ℂ) ω (κ i)
      (oldTotal F hg U (σ (j i) b)))
    (he : ∀ i t, κ i (oldTotal F hg U (σ (j i) t)) = (right (baseChange hg r) U t).val i) :
    KSInjective (larger F hg U σ hσ hs hd ι hι) b := by
  intro v ξ hξ hnode hproj hmark
  have hm : ∀ i z, nu F hg U b z = oldMark F hg U i b →
      ξ z = (show TotalModel g (n+r) from mfderiv 𝓘(ℂ,BaseModel g (n+r))
        𝓘(ℂ,TotalModel g (n+r)) (oldMark F hg U i) b v) := by
    intro i z h
    rw [← hι i] at h ⊢
    exact hmark (ι i) z h
  obtain ⟨hv,hz⟩ := projected F hg U b hks v ξ hξ
    (fun z w h => hnode z w (Subtype.ext h)) hproj hm
  have h₂ : ((baseChange hg r).symm v).2 = 0 := by
    funext i
    obtain ⟨z,hh⟩ := (fnorm F hg U σ hσ hs hd b).onto ⟨σ (j i) b,hs (j i) b⟩
    apply read_parameter F hg U (σ (j i)) (hσ (j i)) b v _ i (κ i) (hκ i) (he i)
    exact (congrArg (fun w => ((totalChange hg r).symm w).1)
      (hmark (j i) z (congrArg Subtype.val hh))).symm.trans (hz z)
  exact (baseChange hg r).symm.injective
    ((show (baseChange hg r).symm v = 0 from Prod.ext hv h₂).trans
      (map_zero (baseChange hg r).symm).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
