import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Fibers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {X : Track m₁} {Y : Track m₂} {Z : Track d.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {e : FloerGluingDiagram n₁ n₂} {t : unitInterval}

/-- Translation identities used on the supports of the two cutoffs. -/
structure Aligned (h₁ : X.Point t n₁) (h₂ : Y.Point t n₂) (h₃ : Z.Point t e.glued) : Prop where
  shift : e.shift = d.shift
  pos : ∀ y : PlaneCoord, 1 ≤ y 1 →
    Z.src e.glued.stage h₃.mem y = X.src n₁.stage h₁.mem (y + d.shift) ∧
    Z.tgt e.glued.stage h₃.mem y = X.tgt n₁.stage h₁.mem (y + d.shift)
  neg : ∀ y : PlaneCoord, y 1 ≤ -1 →
    Z.src e.glued.stage h₃.mem y = Y.src n₂.stage h₂.mem (y - d.shift) ∧
    Z.tgt e.glued.stage h₃.mem y = Y.tgt n₂.stage h₂.mem (y - d.shift)

theorem Joined.aligned (J : Joined B P A L X Y Z z a)
    (hx : X.g.transport = P) (hy : Y.g.transport = P)
    (ha : (X.γ a).map = m₁.stage.map) (hb : (Y.γ a).map = m₂.stage.map)
    (h₁ : X.Point t n₁) (h₂ : Y.Point t n₂) (h₃ : Z.Point t e.glued)
    (he : e.IsPregluing A L) : Aligned h₁ h₂ h₃ :=
  ⟨he.1.trans J.hd.1.symm, J.pos_fibers hx ha h₁ h₃, J.neg_fibers hy hb h₂ h₃⟩

namespace Aligned

variable {h₁ : X.Point t n₁} {h₂ : Y.Point t n₂} {h₃ : Z.Point t e.glued}

private theorem cut_zero {s : ℝ} (hs : s ≤ 1) : floerCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem preglue (J : Aligned h₁ h₂ h₃) (w₁ : m₁.W) (w₂ : m₂.W) :
    Z.enter h₃.mem (e.preglue ((X.enter h₁.mem).symm w₁,(Y.enter h₂.mem).symm w₂)) =
      d.preglue (w₁,w₂) := by
  obtain ⟨ξ,hξ⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨η,hη⟩ := m₂.src.isRealization.exists_rep w₂
  obtain ⟨ζ,hζ,ha⟩ := d.preglue_rep w₁ w₂ ξ η hξ hη
  obtain ⟨ζ',hζ',hb⟩ := e.preglue_rep _ _ _ _
    (X.enter_rep h₁.mem w₁ ξ hξ) (Y.enter_rep h₂.mem w₂ η hη)
  apply (Z.enter h₃.mem).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine src_eq_of_ae' e.glued.src hζ' (Z.enter_rep h₃.mem _ _ hζ) ?_
  filter_upwards [ha,hb] with y hy hz
  rw [hz,hy,J.shift,map_add,_root_.map_smul,_root_.map_smul]
  congr 1
  · by_cases hp : 1 ≤ y 1
    · rw [(J.pos y hp).1]
    rw [cut_zero (not_le.mp hp).le,zero_smul,zero_smul]
  · by_cases hn : y 1 ≤ -1
    · rw [(J.neg y hn).1]
    rw [cut_zero (s := -(y 1)) (by linarith),zero_smul,zero_smul]

theorem forms (J : Aligned h₁ h₂ h₃)
    (η₁ η₂ η₃ θ₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E)
    (ha : AEEqOnPlane η₃ (fun y => floerCut (y 1) • η₁ (y + d.shift) +
      floerCut (-(y 1)) • η₂ (y - d.shift)))
    (hb : AEEqOnPlane θ₃ (fun y => floerCut (y 1) •
      ((X.tgt n₁.stage h₁.mem (y + e.shift)).toContinuousLinearMap.comp (η₁ (y + e.shift))) +
      floerCut (-(y 1)) •
      ((Y.tgt n₂.stage h₂.mem (y - e.shift)).toContinuousLinearMap.comp (η₂ (y - e.shift))))) :
    AEEqOnPlane θ₃ (fun y => (Z.tgt e.glued.stage h₃.mem y).toContinuousLinearMap.comp (η₃ y)) := by
  filter_upwards [ha,hb] with y hy hz
  rw [hz,hy,J.shift]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_add,_root_.map_smul]
  congr 1
  · by_cases hp : 1 ≤ y 1
    · rw [(J.pos y hp).2]
    rw [cut_zero (not_le.mp hp).le,zero_smul,zero_smul]
  · by_cases hn : y 1 ≤ -1
    · rw [(J.neg y hn).2]
    rw [cut_zero (s := -(y 1)) (by linarith),zero_smul,zero_smul]
end Aligned
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
