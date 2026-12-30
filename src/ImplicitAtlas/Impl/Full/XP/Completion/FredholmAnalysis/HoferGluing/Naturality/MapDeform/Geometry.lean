import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Metric
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Window
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Zone
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
  {m m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {B C : Band T} {P : FloerRealTransport T}

def Good (B : Band T) (P : FloerRealTransport T) (a : FloerCylinderPath T p q) : Prop :=
  ∀ x y, (x,y) ∈ B.dom → (x,y) ∈ P.diagNbhd ∧ IsUnit (P.map x y) ∧
    ∀ s : ℝ, IsUnit (P.complexMap (a.J s) (a.J s) x y) ∧
      ∀ v : T.E, 1/2 * T.σ.omega x v ((a.J s).endo x v) ≤
        T.σ.omega y (P.map x y v) ((a.J s).endo y (P.map x y v)) ∧
        T.σ.omega y (P.map x y v) ((a.J s).endo y (P.map x y v)) ≤
          3/2 * T.σ.omega x v ((a.J s).endo x v)

theorem exists_good (P : FloerRealTransport T) (a : FloerStage T p q k δ R) :
    ∃ B : Band T, Good B P a.path := by
  obtain ⟨B,hB⟩ := exists_unit_band a P
  obtain ⟨C,hC⟩ := metric_band a P
  exact ⟨B.meet C, fun x y h => ⟨(hB x y h.1).1,(hB x y h.1).2.1,
    fun s => ⟨(hB x y h.1).2.2 s,hC x y h.2 s⟩⟩⟩

theorem Good.mono {a : FloerCylinderPath T p q} (h : Good B P a) (hs : C.dom ⊆ B.dom) :
    Good C P a := fun x y hy => h x y (hs hy)

theorem Good.unitPair {a : FloerCylinderPath T p q} (h : Good B P a)
    {u v : FloerCylinderMap T p q} (hn : Near B u v) : UnitPair P a u v := by
  intro y
  have hy := h _ _ (hn y)
  exact ⟨hy.1,hy.2.1,(hy.2.2 _).1⟩

theorem Good.glue (h₁ : Good B P m₁.stage.path) (h₂ : Good B P m₂.stage.path)
    {d : FloerGluingDiagram m₁ m₂} {A : FloerTube q} {L : ℝ} (hd : d.IsPregluing A L) :
    Good B P d.glued.stage.path := by
  intro x y h
  have hx := h₁ x y h
  refine ⟨hx.1,hx.2.1,fun s => ?_⟩
  rcases le_total 0 s with hs | hs
  · rw [(hd.2.2.2.1 s hs).2]
    exact hx.2.2 _
  · rw [(hd.2.2.2.2.1 s hs).2]
    exact (h₂ x y h).2.2 _

namespace Window

variable (X : Window m)

theorem src_eq (hP : X.g.transport = P)
    (s : FloerStage T p q k δ R) (h : s.includeData ∈ X.V) (y : PlaneCoord) (v : T.E) :
    X.g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y v =
      P.map (X.center.map.outward true y) (s.map.outward true y) v := by
  rw [← hP]
  exact X.g.srcTransport_eq ⟨s.includeData,h⟩ y v

theorem tgt_eq (hP : X.g.transport = P)
    (s : FloerStage T p q k δ R) (h : s.includeData ∈ X.V) (y : PlaneCoord) (v : T.E) :
    X.g.toTrivialization.tgtTransport ⟨s.includeData,h⟩ y v =
      P.complexMap (X.center.path.J (y 1)) (s.path.J (y 1))
        (X.center.map.outward true y) (s.map.outward true y) v := by
  rw [← hP]
  exact X.g.tgtTransport_eq ⟨s.includeData,h⟩ y v

theorem src_metric (hP : X.g.transport = P) (hg : Good B P m.stage.path)
    (hb : Near B X.center.map m.stage.map) (s : FloerStage T p q k δ R)
    (h : s.includeData ∈ X.V) (hs : Near B X.center.map s.map) (hp : s.path = m.stage.path)
    (y : PlaneCoord) (v : T.E) :
    let F := m.stage.includeData.1.raw
    let G := s.includeData.1.raw
    let f := F.floerMetric (y 1) (F.liftMap y) v v
    let g := G.floerMetric (y 1) (G.liftMap y) (X.src s h y v) (X.src s h y v)
    f ≤ 3 * g ∧ g ≤ 3 * f := by
  let σ := X.g.toTrivialization.srcTransport ⟨m.stage.includeData,X.mem⟩ y
  let u := σ.symm v
  have he : P.map (X.center.map.outward true y) (m.stage.map.outward true y) u = v := by
    rw [← X.src_eq hP m.stage X.mem]
    exact σ.apply_symm_apply v
  have h₁ := (hg _ _ (hb y)).2.2 (y 1) |>.2 u
  have h₂ := (hg _ _ (hs y)).2.2 (y 1) |>.2 u
  rw [he] at h₁
  let f := T.σ.omega (m.stage.map.outward true y) v
    ((m.stage.path.J (y 1)).endo (m.stage.map.outward true y) v)
  let g := fun w => T.σ.omega (s.map.outward true y) w
    ((s.path.J (y 1)).endo (s.map.outward true y) w)
  change f ≤ 3 * g (X.g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y u) ∧
    g (X.g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y u) ≤ 3 * f
  dsimp only [f,g]
  rw [hp,X.src_eq hP s h]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Window
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
