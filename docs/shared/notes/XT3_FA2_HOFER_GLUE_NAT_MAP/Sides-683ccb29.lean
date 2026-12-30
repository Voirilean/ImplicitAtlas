import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Side
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform


open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {X : Track m₁} {Y : Track m₂} {Z : Track d.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a t : unitInterval}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}

namespace Joined

theorem pos_side (J : Joined B P A L X Y Z z a) (hx : X.g.transport = P)
    (ha : (X.γ a).map = m₁.stage.map)
    (h : (X.γ t).includeData ∈ X.V) (h' : (Z.γ t).includeData ∈ Z.V) :
    Side X Z t L {s | 1 < s+L} h h' ∧
      ∀ y : PlaneCoord, y 1 ∈ ({s : ℝ | 1 < s+L} : Set ℝ) → m₁.stage.map.outward true y =
        d.glued.stage.map.outward true (y+L • planeDir 1) := by
  let U := {s : ℝ | 1 < s+L}
  have hj : ∀ s ∈ U, m₁.stage.path.H s = d.glued.stage.path.H (s+L) ∧
      m₁.stage.path.J s = d.glued.stage.path.J (s+L) := by
    intro s hs
    change 1 < s+L at hs
    have h₀ := J.hd.2.2.2.1 (s+L) (by linarith)
    rw [show s+L-L = s by ring] at h₀
    exact ⟨h₀.1.symm,h₀.2.symm⟩
  have eq : ∀ (u : FloerCylinderMap T p q) (v : FloerCylinderMap T q r)
      (w : FloerCylinderMap T p r), PreMap A L u v w → ∀ y : PlaneCoord, y 1 ∈ U →
      u.outward true y = w.outward true (y+L • planeDir 1) := by
    intro u v w hw y hy
    have hc : 1 ≤ (y+L • planeDir 1) 1 := by
      simp [planeDir]
      exact (show 1 < y 1+L from hy).le
    have he : y+L • planeDir 1 + !₂[0,-L] = y := by ext i; fin_cases i <;> simp [planeDir]
    rw [hw.pos_out _ hc,he]
  have hb : ∀ y : PlaneCoord, y 1 ∈ U → m₁.stage.map.outward true y =
      d.glued.stage.map.outward true (y+L • planeDir 1) := by
    rw [← ha,← J.base]
    exact eq _ _ _ (J.pre a)
  have hc := eq _ _ _ (J.pre t)
  refine ⟨⟨isOpen_lt continuous_const (continuous_id.add continuous_const),fun x hx => (hj x hx).1, fun x hx => (hj x hx).2,
    hc,fun y hy => ?_⟩,hb⟩
  refine same_fibers hx J.common h h' (X.path _) (Z.path _) _ _ ?_
    (eq _ _ _ J.center y hy) (hb y hy) (hc y hy)
  have hy' : (y+L • planeDir 1) 1 = y 1+L := by simp [planeDir]
  rw [hy']
  exact (hj _ hy).2

theorem neg_side (J : Joined B P A L X Y Z z a) (hx : Y.g.transport = P)
    (ha : (Y.γ a).map = m₂.stage.map)
    (h : (Y.γ t).includeData ∈ Y.V) (h' : (Z.γ t).includeData ∈ Z.V) :
    Side Y Z t (-L) {s | s+(-L) < -1} h h' ∧
      ∀ y : PlaneCoord, y 1 ∈ ({s : ℝ | s+(-L) < -1} : Set ℝ) → m₂.stage.map.outward true y =
        d.glued.stage.map.outward true (y+(-L) • planeDir 1) := by
  let U := {s : ℝ | s+(-L) < -1}
  have hj : ∀ s ∈ U, m₂.stage.path.H s = d.glued.stage.path.H (s+(-L)) ∧
      m₂.stage.path.J s = d.glued.stage.path.J (s+(-L)) := by
    intro s hs
    change s+(-L) < -1 at hs
    have h₀ := J.hd.2.2.2.2.1 (s+(-L)) (by linarith)
    rw [show s+(-L)+L = s by ring] at h₀
    exact ⟨h₀.1.symm,h₀.2.symm⟩
  have eq : ∀ (u : FloerCylinderMap T p q) (v : FloerCylinderMap T q r)
      (w : FloerCylinderMap T p r), PreMap A L u v w → ∀ y : PlaneCoord, y 1 ∈ U →
      v.outward true y = w.outward true (y+(-L) • planeDir 1) := by
    intro u v w hw y hy
    have hc : (y+(-L) • planeDir 1) 1 ≤ -1 := by
      simp [planeDir]
      linarith [show y 1+(-L) < -1 from hy]
    have he : y+(-L) • planeDir 1 - !₂[0,-L] = y := by ext i; fin_cases i <;> simp [planeDir]
    rw [hw.neg_out _ hc,he]
  have hb : ∀ y : PlaneCoord, y 1 ∈ U → m₂.stage.map.outward true y =
      d.glued.stage.map.outward true (y+(-L) • planeDir 1) := by
    rw [← ha,← J.base]
    exact eq _ _ _ (J.pre a)
  have hc := eq _ _ _ (J.pre t)
  refine ⟨⟨isOpen_lt (continuous_id.add continuous_const) continuous_const,fun x hx => (hj x hx).1, fun x hx => (hj x hx).2,
    hc,fun y hy => ?_⟩,hb⟩
  refine same_fibers hx J.common h h' (Y.path _) (Z.path _) _ _ ?_
    (eq _ _ _ J.center y hy) (hb y hy) (hc y hy)
  have hy' : (y+(-L) • planeDir 1) 1 = y 1+(-L) := by simp [planeDir]
  rw [hy']
  exact (hj _ hy).2

end Joined
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
