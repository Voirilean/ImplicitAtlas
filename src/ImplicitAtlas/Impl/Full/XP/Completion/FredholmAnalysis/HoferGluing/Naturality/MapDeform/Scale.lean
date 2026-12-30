import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Bound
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

theorem norm_from_parts {V : Type} [NormedAddCommGroup V] {x y : V} {a b : ℝ}
    (h : ‖x-y‖ ≤ a) (k : ‖y‖ ≤ b) : ‖x‖ ≤ a+b := by
  simpa only [sub_add_cancel] using (norm_add_le (x-y) y).trans (add_le_add h k)

theorem norm_conjugated_sub {W W' Y Y' : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (f : W ≃L[ℝ] W') (g : Y ≃L[ℝ] Y') (A A' : W →L[ℝ] Y) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w, ‖g ((A - A') w)‖ ≤ b * ‖f w‖) :
    ‖conjugated A f g - conjugated A' f g‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb ?_
  intro w
  have hh := h (f.symm w)
  rw [f.apply_symm_apply, ContinuousLinearMap.sub_apply, map_sub] at hh
  exact hh

/-- Smallness in the actual fixed Banach coordinates used for the glued family. -/
def Scaled {m : FloerModelledDatum T p r k δ} (Z : Track m)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : m.W ≃L[ℝ] W) (g : m.Y ≃L[ℝ] Y) (ε : ℝ) (t : unitInterval) : Prop :=
  ∀ h : (Z.γ t).includeData ∈ Z.V,
    ‖conjugated (Z.op ⟨_,h⟩) f g - conjugated m.op f g‖ ≤ ε

include D in
theorem scale_error (J : Joined B R A₁ L X Y Z z a) (hR : S_q.g.transport = R)
    (hx : X.g.transport = R) (hy : Y.g.transport = R)
    (ha : (X.γ a).map = m₁.stage.map) (ha' : (Y.γ a).map = m₂.stage.map)
    {M₁ M₂ M ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hp : MultBound m₁ outerP M₁) (hn : MultBound m₂ outerN M₂)
    (hb : ∀ y, ‖D.splitY (qf.F₀.transport.exit.symm (qf.embedY y))‖ ≤ M * Real.exp (δ * L) * ‖y‖)
    (h₁ : X.Close ε t) (h₂ : Y.Close ε t)
    (hv : (z t).includeData ∈ S_q.Uq) (hv' : (z t).path = (constOrbitStage m₁ A₁).path)
    (hv₀ : (z a).includeData ∈ S_q.Uq) (hv₀' : (z a).path = (constOrbitStage m₁ A₁).path)
    (hΔ : ‖shortOp S_q (z t) hv - shortOp S_q (z a) hv₀‖ ≤ ε) :
    Scaled Z (qf.F₀.transport.entry.trans D.eW) (qf.F₀.transport.exit.trans D.eY)
      ((max M₁ M₂ + M * D.C_res) * ε) t := by
  intro h
  have hres := D.hC_res_nn
  refine norm_conjugated_sub _ _ _ _ (by positivity) ?_
  intro w
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,D.norm_eW,D.norm_eY]
  obtain ⟨m,hx'⟩ := h₁
  obtain ⟨n,hy'⟩ := h₂
  obtain ⟨η,hη⟩ := qf.F₀.d₁.glued.tgt.isRealization.exists_rep ((Z.op ⟨_,h⟩ - qf.F₀.d₁.glued.op) w)
  have hvv := inner_rep (G := G) (hUq_def := hUq_def) (hL_R := hL_R) J hR h hv hv' hv₀ hv₀' hη
  have hext := exterior_bound D J hx hy ha ha' hM₁ hM₂ he hp hn m n h hx' hy' hη hvv
  have hint := inner_bound D hM he hb _ hΔ w
  rw [map_sub] at hext
  rw [add_mul,add_mul]
  exact norm_from_parts hext hint

theorem short_ball (S : ConstOrbitSetup m₁ A₁) {ε : ℝ} (he : 0 < ε) :
    ∃ V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁),
      ∀ v ∈ V, ∀ w ∈ V, ∃ (hv : v.includeData ∈ S.Uq) (hw : w.includeData ∈ S.Uq),
      ‖shortOp S v hv - shortOp S w hw‖ ≤ ε := by
  obtain ⟨V,hV,h⟩ := S.op_diff_small (half_pos he)
  rw [S.sq_eq] at hV
  refine ⟨V,hV,?_⟩
  intro v hv w hw
  obtain ⟨hv',h₁⟩ := h v hv
  obtain ⟨hw',h₂⟩ := h w hw
  refine ⟨hv',hw',?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (shortOp S S.sq S.hsq_Uq)]
  exact (norm_sub_le _ _).trans ((add_le_add h₁.le h₂.le).trans (by linarith))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
