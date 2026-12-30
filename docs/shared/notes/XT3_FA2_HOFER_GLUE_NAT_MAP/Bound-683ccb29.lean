import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Pieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Sides
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Plug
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

private theorem cancel_weights {M d K x ε : ℝ} (hM : 0 ≤ M) (he : 0 ≤ ε)
    {a b : ℝ} (ha : a ≤ ε * b) (hb : b ≤ K * Real.exp (-d) * x) :
    M * Real.exp d * a ≤ M * K * ε * x := by
  calc
    _ ≤ M * Real.exp d * (ε * (K * Real.exp (-d) * x)) :=
      mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb he)) (by positivity)
    _ = M * K * ε * x * (Real.exp d * Real.exp (-d)) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel,Real.exp_zero,mul_one]

include D in
theorem inner_bound {M ε : ℝ} (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hb : ∀ y, ‖D.splitY (qf.F₀.transport.exit.symm (qf.embedY y))‖ ≤ M * Real.exp (δ * L) * ‖y‖)
    (Δ : S_q.g.W →L[ℝ] S_q.g.Y) (hΔ : ‖Δ‖ ≤ ε)
    (w : qf.F₀.d₁.glued.W) :
    ‖D.splitY (innerMap qf Δ w)‖ ≤ M * D.C_res * ε * ‖D.splitW w‖ := by
  have hh := D.restrictW_le (D.eW (qf.F₀.transport.entry w))
  rw [ContinuousLinearEquiv.symm_apply_apply,D.norm_eW,neg_mul] at hh
  exact (hb _).trans (cancel_weights hM he (Δ.le_of_opNorm_le hΔ _) hh)

private theorem le_product {x y b z M K ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hx : x ≤ M * (b * y)) (hy : 0 ≤ y) (hb : b ≤ ε) (hz : y ≤ z) (hK : M ≤ K) :
    x ≤ K * ε * z := by
  rw [mul_assoc]
  exact hx.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hb hz hy hε) hM).trans
    (mul_le_mul_of_nonneg_right hK (mul_nonneg hε (hy.trans hz))))

include D in
theorem exterior_bound (J : Joined B R A₁ L X Y Z z a)
    (hx : X.g.transport = R) (hy : Y.g.transport = R)
    (ha : (X.γ a).map = m₁.stage.map) (ha' : (Y.γ a).map = m₂.stage.map)
    {M₁ M₂ ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ ε)
    (hp : MultBound m₁ outerP M₁) (hn : MultBound m₂ outerN M₂)
    (h₁ : (X.γ t).includeData ∈ X.V) (h₂ : (Y.γ t).includeData ∈ Y.V)
    (h : (Z.γ t).includeData ∈ Z.V)
    (hε₁ : ‖X.op ⟨_,h₁⟩ - m₁.op‖ ≤ ε) (hε₂ : ‖Y.op ⟨_,h₂⟩ - m₂.op‖ ≤ ε)
    {w : qf.F₀.d₁.glued.W} {v : qf.F₀.d₁.glued.Y} {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hη : qf.F₀.d₁.glued.tgt.rel ((Z.op ⟨_,h⟩ - qf.F₀.d₁.glued.op) w) η)
    (hv : qf.F₀.d₁.glued.tgt.rel v (fun y => (1-neckCut17 (y 1)) • η y)) :
    ‖D.splitY v‖ ≤ max M₁ M₂ * ε * ‖D.splitW w‖ := by
  obtain ⟨hw₁,hw₂,hv₁,hv₂⟩ := split_exteriors D
  obtain ⟨sp,sp'⟩ := J.pos_side hx ha h₁ h
  obtain ⟨sn,sn'⟩ := J.neg_side hy ha' h₂ h
  have ep := sp.estimate sp' hp hM₁ (fun _ hs => outerP_zero (le_of_not_gt hs)) (hw₁ w) (hv₁ v) hη hv
  have en := sn.estimate sn' hn hM₂ (fun _ hs => outerN_zero (le_of_not_gt hs)) (hw₂ w) (hv₂ v) hη hv
  exact max_le (le_product hM₁ he ep (norm_nonneg _) hε₁ (le_max_left _ _) (le_max_left _ _))
    (le_product hM₂ he en (norm_nonneg _) hε₂ (le_max_right _ _) (le_max_right _ _))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
