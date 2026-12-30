import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ProjectLift
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic

/-! Retaining all old labels suffices for stability of the extended family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

open ImplicitAtlas.Impl.Full.GW.GromovSeparated
variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable
  (σ : Fin (n+r) → base F hg U → total F hg U)
  (hσ : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (σ i))
  (hs : ∀ i b, proj F hg U (σ i b) = b)
  (hd : ∀ b, Function.Injective (fun i => σ i b))

theorem keep_stable (ι : Fin n ↪ Fin (n+r))
    (hι : ∀ i, σ (ι i) = oldMark F hg U i)
    (b : base F hg U) : IsStable (markedRelation g (n+r)) (obj F hg U σ hσ hs hd b) := by
  apply isStable_of_restrict _ ι
  have he : restrictMarks (obj F hg U σ hσ hs hd b) ι = (F.obj (oldBase F hg U b)).val := by
    unfold restrictMarks obj
    congr 1
    funext i
    apply (realise F hg U σ hσ hs hd b).injective
    apply Subtype.ext
    exact (mark F hg U σ hσ hs hd b (ι i)).trans ((congrFun (hι i) b).trans
      (congrArg (fun x => join (totalChange hg r) U x (right (baseChange hg r) U b))
        (F.mark (oldBase F hg U b) i).symm))
  rw [he]
  exact (F.obj _).property

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
