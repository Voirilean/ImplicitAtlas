import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.NeckError
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Long
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Full.EL.FamilyDet
open scoped ENNReal ContDiff Manifold
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L}
    {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)}
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
variable {B : Band T} {R : FloerRealTransport T}
  {X : Track m₁} {Y : Track m₂} {Z : Track qf.F₀.d₁.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a t : unitInterval}

include hL_R in
theorem joined_core (J : Joined B R A₁ L X Y Z z a) (hR : S_q.g.transport = R) :
    Core S_q Z (neckDeformStage P L hL_nd 0) R := by
  refine ⟨J.common,hR,(G.hV_iso _ (hUq_def 0)).choose,rfl,?_,?_,?_,fun y hy => J.loop _ hy.le⟩
  · intro s hs
    have h₁ := (le_max_left _ _).trans hL_R
    have h₂ := (le_max_right _ _).trans hL_R
    have h₀ : 0 ≤ (m₁.R : ℝ) := by positivity
    rcases le_total 0 s with h | h
    · exact (J.hd.2.2.2.1 s h).1.trans
        (m₁.stage.left _ (by linarith [(abs_lt.mp hs).2])).1
    · exact (J.hd.2.2.2.2.1 s h).1.trans
        (m₂.stage.right _ (by linarith [(abs_lt.mp hs).1])).1
  · intro s hs
    change _ = m₁.stage.path.minus
    rcases le_total 0 s with h | h
    · rw [(J.hd.2.2.2.1 s h).2]
      exact (m₁.stage.left (s - L) (by linarith [(abs_lt.1 hs).2, le_max_left (m₁.R : ℝ) (m₂.R : ℝ)])).2
    · rw [(J.hd.2.2.2.2.1 s h).2, hm]
      exact (m₂.stage.right (s + L) (by linarith [(abs_lt.1 hs).1, le_max_right (m₁.R : ℝ) (m₂.R : ℝ)])).2
  · intro y hy
    change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
      (neckDeformStage P L hL_nd 0).map.u ((y 0 : FloerTime), y 1)
    rw [neckDeformStage_eq_deformMap_on_neck P L hL_nd 0 (y 0 : FloerTime) hy.le, qf.d₁_map]; rfl

def innerMap {hUq : ∀ τ, (neckDeformStage P L hL_nd τ).includeData ∈ S_q.Uq}
    (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd hUq)
    (Δ : S_q.g.W →L[ℝ] S_q.g.Y) (w : qf.F₀.d₁.glued.W) : qf.F₀.d₁.glued.Y :=
  qf.F₀.transport.exit.symm (qf.embedY (Δ (qf.restrictW (qf.F₀.transport.entry w))))

include hL_R in
theorem inner_rep (J : Joined B R A₁ L X Y Z z a) (hR : S_q.g.transport = R)
    (h : (Z.γ t).includeData ∈ Z.V)
    (hv : (z t).includeData ∈ S_q.Uq) (hv' : (z t).path = (constOrbitStage m₁ A₁).path)
    (hv₀ : (z a).includeData ∈ S_q.Uq) (hv₀' : (z a).path = (constOrbitStage m₁ A₁).path)
    {w : qf.F₀.d₁.glued.W} {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hη : qf.F₀.d₁.glued.tgt.rel ((Z.op ⟨_,h⟩ - qf.F₀.d₁.glued.op) w) η) :
    qf.F₀.d₁.glued.tgt.rel ((Z.op ⟨_,h⟩ - qf.F₀.d₁.glued.op) w -
      innerMap qf (shortOp S_q (z t) hv - shortOp S_q (z a) hv₀) w)
      (fun y => (1-neckCut17 (y 1)) • η y) := by
  obtain ⟨ξ,hξ⟩ := qf.F₀.d₁.glued.src.isRealization.exists_rep w
  have hf := qf.restrictW_rep (qf.F₀.transport.entry w) ξ (by
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact hξ)
  have Jc := joined_core (G := G) (hUq_def := hUq_def) (hL_R := hL_R) J hR
  obtain ⟨θ,hθ,he⟩ := Jc.error J.base h hv hv' hv₀ hv₀'
    (fun y hy => (J.collar _ _ hy.le).symm) (fun y hy => (J.collar _ _ hy.le).symm) hξ hη hf
  have hi : qf.F₀.d₁.glued.tgt.rel
      (innerMap qf (shortOp S_q (z t) hv - shortOp S_q (z a) hv₀) w)
      (fun y => neckCut17 (y 1) • η y) :=
    targetModel_rel_of_ae _ (qf.embedY_rep _ θ hθ) (he.mono fun _ hi => hi.symm)
  have hsub := rel_sub _ hη hi
  simpa only [sub_smul,one_smul] using hsub

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
