import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Collar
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

theorem track_with_center (m : FloerModelledDatum T p r k δ)
    (hP : CommonSmooth P) (hb : Charts B) (hg : Good B P m.stage.path)
    (u : FloerCylinderMap T p r) (hu : u.weighted k δ) (hn : Near B u m.stage.map)
    (w : unitInterval → FloerCylinderMap T p r) (hw : ∀ t, (w t).weighted k δ)
    (hc : @Continuous unitInterval _ inferInstance (FloerStage.standard T p r k δ m.R)
      (fun t => mapStage m.stage (w t) (hw t))) :
    ∃ X : Track m, X.g.transport = P ∧ X.center.map = u ∧
      (∀ t, (X.γ t).map = w t) ∧ ∀ t, Near B u (w t) → (X.γ t).includeData ∈ X.V := by
  let v := mapStage m.stage u hu
  let γ := fun t => mapStage m.stage (w t) (hw t)
  choose A N₀ hN₀ hA using v.weighted.2
  obtain ⟨N,hv,hm,h₁,hN⟩ := ((eventually_all.2 fun b =>
    eventually_inTube v.map b (A b)).and
    ((eventually_all.2 fun b => eventually_inTube m.stage.map b (A b)).and
    ((eventually_all.2 fun b => uniform_tails (γ := γ) hc b (A b) 1 zero_lt_one).and
      (eventually_ge_atTop (0 : ℝ))))).exists
  obtain ⟨c,hc'⟩ := normChoice_common P B hb v A N hN hv
  obtain ⟨ho,hi,g,hg',-,-⟩ := common_triv P hP v.includeData c
  have hmem := hc' m.stage rfl hn (hg.unitPair hn) hm
  refine ⟨⟨⟨_,v,_,ho,hi,hmem,g⟩,γ,hc,fun _ => rfl,rfl⟩,hg',rfl,fun _ => rfl,fun t ht => ?_⟩
  exact hc' (γ t) rfl ht (hg.unitPair ht) (fun b => (h₁ b t).1.1)

variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {X : Track m₁} {Y : Track m₂} {Z : Track d.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}

/-- Equalities of actual maps on the translated pieces and on the collar. -/
structure Joined (B : Band T) (P : FloerRealTransport T) (A : FloerTube q) (L : ℝ)
    (X : Track m₁) (Y : Track m₂) (Z : Track d.glued)
    (z : unitInterval → FloerStage T q q k δ 0) (a : unitInterval) : Prop where
  hd : d.IsPregluing A L
  common : Z.g.transport = P
  base : (Z.γ a).map = d.glued.stage.map
  center : PreMap A L X.center.map Y.center.map Z.center.map
  pre : ∀ t, PreMap A L (X.γ t).map (Y.γ t).map (Z.γ t).map
  loop : ∀ y : PlaneCoord, |y 1| ≤ 3/2 → Z.center.map.outward true y = q.loop (y 0 : FloerTime)
  collar : ∀ t, ∀ y : PlaneCoord, |y 1| ≤ 3/2 →
    (z t).map.outward true y = (Z.γ t).map.outward true y
  near : Near B Z.center.map d.glued.stage.map
  mem : ∀ t, Near B X.center.map (X.γ t).map → Near B Y.center.map (Y.γ t).map →
    Near B Z.center.map (Z.γ t).map ∧ (Z.γ t).includeData ∈ Z.V

theorem Joined.point (J : Joined B P A L X Y Z z a)
    {t : unitInterval} {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
    {e : FloerGluingDiagram n₁ n₂} (h₁ : X.Point t n₁) (h₂ : Y.Point t n₂)
    (he : e.IsPregluing A L) (hm : (Z.γ t).includeData ∈ Z.V) : Z.Point t e.glued := by
  have hp := (stage_path_eq_of_isPregluing (h₁.path.trans (X.path _))
    (h₂.path.trans (Y.path _)) he J.hd).trans (Z.path t).symm
  have hu := (J.pre t).eq_of_isPregluing h₁.map h₂.map he
  exact ⟨by rw [includeData_eq_of_path_map _ _ hp hu]; exact hm,hp,hu⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
