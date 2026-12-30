import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stability

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
variable {g n : ℕ}

theorem stable_smooth (h : stableRange g n) (A : MarkedCurve g n) (hn : A.curve.nodes = ∅) :
    IsStable (markedRelation g n) A := by
  refine stableCriterion A h ?_
  intro K hk
  obtain ⟨x,y,hx,hy,he⟩ := exists_exit A K h hk
  have hm : A.curve.ν x ∈ A.curve.nodes := ⟨x,y,fun e => hy (e ▸ hx),rfl,he.symm⟩
  rw [hn] at hm
  exact hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
