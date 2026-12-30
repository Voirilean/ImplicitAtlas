import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Passive

/-! The same node equation after adjoining passive parameters. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable {m : ℕ} (P : AN.NodalCurveFamily (base F hg U) (total F hg U) m)

theorem nodes (he : P.proj = proj F hg U) (x : total F hg U)
    (hx : x ∉ P.smoothLocus 𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r))) :
    P.HasNodeChart 𝓘(ℝ,BaseModel g (n+r)) 𝓘(ℝ,TotalModel g (n+r)) x := by
  unfold AN.NodalCurveFamily.smoothLocus at hx
  rw [he] at hx
  obtain ⟨k,a,b,hca,ha0,hm,ha,ha',hb,hb',heq⟩ :=
    F.geom.nodes _ (fun h => hx ((regular F hg U x).mpr h))
  let w := right (totalChange hg r) U x
  let L := keep (axes k r)
  let J := keep L
  let A := chart (totalChange hg r) U a w J
  let B := chart (baseChange hg r) U b w L
  unfold AN.NodalCurveFamily.HasNodeChart
  rw [he]
  refine ⟨k+r,A,B,⟨hca,mem_chart_source (Coord r) w⟩,?_,
    (fun _ hy => ⟨hm hy.1,hy.2⟩),
    chart_smooth _ _ _ _ _ ha,chart_inv _ _ _ _ _ ha',
    chart_smooth _ _ _ _ _ hb,chart_inv _ _ _ _ _ hb',?_⟩
  · change J (a (left (totalChange hg r) U x),offset U w w) = 0
    rw [ha0,offset_self]
    exact map_zero J
  intro y hy
  let c := left (totalChange hg r) U y
  let p := offset U w (right (totalChange hg r) U y)
  change L (b (F.F.proj c),p) =
    ((J (a c,p)).1 * (J (a c,p)).2.1,(J (a c,p)).2.2)
  rw [heq c hy.1]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
