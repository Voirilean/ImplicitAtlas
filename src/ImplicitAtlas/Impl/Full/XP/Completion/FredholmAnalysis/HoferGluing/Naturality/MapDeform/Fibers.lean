import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Joined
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

section
variable {p' q' : FloerEnd T} {m : FloerModelledDatum T p q k δ}
  {m' : FloerModelledDatum T p' q' k δ} {X : Track m} {Y : Track m'}
  {s : FloerStage T p q k δ R₁} {t : FloerStage T p' q' k δ R₂}

/-- On identical pieces, the gauge changes based at the two reference maps agree. -/
theorem same_fibers (hx : X.g.transport = P) (hy : Y.g.transport = P)
    (hs : s.includeData ∈ X.V) (ht : t.includeData ∈ Y.V)
    (hp : s.path = m.stage.path) (hq : t.path = m'.stage.path)
    (y z : PlaneCoord) (hj : m.stage.path.J (y 1) = m'.stage.path.J (z 1))
    (ha : X.center.map.outward true y = Y.center.map.outward true z)
    (hb : m.stage.map.outward true y = m'.stage.map.outward true z)
    (hc : s.map.outward true y = t.map.outward true z) :
    X.src s hs y = Y.src t ht z ∧ X.tgt s hs y = Y.tgt t ht z := by
  have h₁ : X.g.toTrivialization.srcTransport ⟨m.stage.includeData,X.mem⟩ y =
      Y.g.toTrivialization.srcTransport ⟨m'.stage.includeData,Y.mem⟩ z := by
    apply DFunLike.ext; intro v
    refine (X.src_eq hx m.stage X.mem y v).trans (Eq.trans ?_ (Y.src_eq hy m'.stage Y.mem z v).symm)
    rw [ha,hb]
  have h₂ : X.g.toTrivialization.srcTransport ⟨s.includeData,hs⟩ y =
      Y.g.toTrivialization.srcTransport ⟨t.includeData,ht⟩ z := by
    apply DFunLike.ext; intro v
    refine (X.src_eq hx s hs y v).trans (Eq.trans ?_ (Y.src_eq hy t ht z v).symm)
    rw [ha,hc]
  have h₃ : X.g.toTrivialization.tgtTransport ⟨m.stage.includeData,X.mem⟩ y =
      Y.g.toTrivialization.tgtTransport ⟨m'.stage.includeData,Y.mem⟩ z := by
    apply DFunLike.ext; intro v
    refine (X.tgt_eq hx m.stage X.mem y v).trans (Eq.trans ?_ (Y.tgt_eq hy m'.stage Y.mem z v).symm)
    rw [X.center_path,Y.center_path,ha,hb,hj]
  have h₄ : X.g.toTrivialization.tgtTransport ⟨s.includeData,hs⟩ y =
      Y.g.toTrivialization.tgtTransport ⟨t.includeData,ht⟩ z := by
    apply DFunLike.ext; intro v
    refine (X.tgt_eq hx s hs y v).trans (Eq.trans ?_ (Y.tgt_eq hy t ht z v).symm)
    rw [X.center_path,Y.center_path,hp,hq,ha,hc,hj]
  unfold Window.src Window.tgt
  rw [h₁,h₂,h₃,h₄]
  exact ⟨rfl,rfl⟩

end
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {X : Track m₁} {Y : Track m₂} {Z : Track d.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {e : FloerGluingDiagram n₁ n₂} {t : unitInterval}

namespace Joined

theorem pos_fibers (J : Joined B P A L X Y Z z a) (hx : X.g.transport = P)
    (ha : (X.γ a).map = m₁.stage.map)
    (h : X.Point t n₁) (h' : Z.Point t e.glued) (y : PlaneCoord) (hy : 1 ≤ y 1) :
    Z.src e.glued.stage h'.mem y = X.src n₁.stage h.mem (y + d.shift) ∧
    Z.tgt e.glued.stage h'.mem y = X.tgt n₁.stage h.mem (y + d.shift) := by
  refine same_fibers J.common hx h'.mem h.mem (h'.path.trans (Z.path _)) (h.path.trans (X.path _))
    _ _ ?_ ?_ ?_ ?_
  · rw [(J.hd.2.2.2.1 (y 1) (by linarith)).2,J.hd.1,show y 1 - L = y 1 + -L from sub_eq_add_neg _ _]
    rfl
  · rw [J.hd.1,J.center.pos_out _ hy]
  · rw [← J.base,← ha,J.hd.1,(J.pre a).pos_out _ hy]
  · rw [h'.map,h.map,J.hd.1,(J.pre t).pos_out _ hy]

theorem neg_fibers (J : Joined B P A L X Y Z z a) (hx : Y.g.transport = P)
    (ha : (Y.γ a).map = m₂.stage.map)
    (h : Y.Point t n₂) (h' : Z.Point t e.glued) (y : PlaneCoord) (hy : y 1 ≤ -1) :
    Z.src e.glued.stage h'.mem y = Y.src n₂.stage h.mem (y - d.shift) ∧
    Z.tgt e.glued.stage h'.mem y = Y.tgt n₂.stage h.mem (y - d.shift) := by
  refine same_fibers J.common hx h'.mem h.mem (h'.path.trans (Z.path _)) (h.path.trans (Y.path _))
    _ _ ?_ ?_ ?_ ?_
  · rw [(J.hd.2.2.2.2.1 (y 1) (by linarith)).2,J.hd.1,show y 1 + L = y 1 - -L from (sub_neg_eq_add _ _).symm]
    rfl
  · rw [J.hd.1,J.center.neg_out _ hy]
  · rw [← J.base,← ha,J.hd.1,(J.pre a).neg_out _ hy]
  · rw [h'.map,h.map,J.hd.1,(J.pre t).neg_out _ hy]

end Joined
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
