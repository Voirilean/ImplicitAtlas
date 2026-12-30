import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailData
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ReadTail
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticBase

/-! Continuity of adding a point right through an old marking, allowing other nodes. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} {F : CurveFamilyData g n}
variable {a : F.B} {i : Fin n}
namespace Tube
variable (S : Tube F a i) (hg : stableRange g n)


theorem continuous_position :
    letI := WT.dmTopology g (n+1)
    Continuous ((forgetLast hg).symm ∘ S.point hg) := by
  letI := WT.dmTopology g (n+1)
  have h : stableRange g (n+1) := by unfold stableRange at hg ⊢;omega
  obtain ⟨Q,f,hf,he⟩ := S.analytic_model hg
  have he' : (forgetLast hg).symm ∘ S.point hg =
      (fun b => DMcoarsePoint (markedRelation g (n+1)) (Q.obj b)) ∘ f := by
    funext y
    exact ((forgetLast hg).symm_apply_eq).mpr (he y).symm
  rw [he']
  exact (analytic_base h Q).comp hf

end Tube

theorem through_mark (hg : stableRange g n) (P : CurvePatch g n)
    (hp : WT.HolomorphicPatch P) (b : P.B) (j : Fin n) :
    letI := WT.dmTopology g (n+1)
    ContinuousAt ((forgetLast hg).symm ∘ P.total) (P.realise b ((P.obj b).val.mark j)).val := by
  letI := WT.dmTopology g (n+1)
  rw [P.mark]
  obtain ⟨D⟩ := tube (P.toData hp) b j
  obtain ⟨f,hf,he⟩ := D.read_position hg
  apply ((D.continuous_position hg).continuousAt.comp hf).congr
  filter_upwards [he] with y hy
  have ht := total_realise P (D.basePt hg (f y)) (D.position hg (f y))
  have hr : (P.realise (D.basePt hg (f y)) (D.position hg (f y))).val = y := hy
  rw [hr] at ht
  exact congrArg (forgetLast hg).symm ht.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
