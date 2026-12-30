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
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {X : Track m₁} {Y : Track m₂} {a : unitInterval}

/-- The length threshold does not depend on the two moving endpoints.
The short track can be required to lie in any prescribed neighborhood. -/
theorem eventually_joined (hP : CommonSmooth P) (hb : Charts B)
    (hg₁ : Good B P m₁.stage.path) (hg₂ : Good B P m₂.stage.path)
    (hx : (X.γ a).map = m₁.stage.map) (hy : (Y.γ a).map = m₂.stage.map)
    (hnx : Near B X.center.map (X.γ a).map) (hny : Near B Y.center.map (Y.γ a).map)
    {D₁ D₂ : ℝ} (hu : AtEnds X.center.map D₁) (hv : AtEnds Y.center.map D₂)
    (A : FloerTube q) (V : Set (FloerStage T q q k δ 0))
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A)) :
    ∀ᶠ L : ℝ in atTop, ∀ d : FloerGluingDiagram m₁ m₂, d.IsPregluing A L →
      ∃ (Z : Track d.glued) (z : unitInterval → FloerStage T q q k δ 0),
        Joined B P A L X Y Z z a ∧ ∀ t, z t ∈ V ∧ (z t).path = (constOrbitStage m₁ A).path := by
  letI := FloerStage.standard T q q k δ 0
  letI := Open.tau T q q k δ
  let sq := constOrbitStage m₁ A
  let U := {s : FloerStage T q q k δ 0 | Near B sq.map s.map}
  have hU : U ∈ 𝓝 sq := by
    have hc : Continuous (fun s : FloerStage T q q k δ 0 => s.view) := continuous_induced_dom
    exact ((hc.tendsto sq).eventually (Open.unif sq B.dom B.isOpen B.diag)).mono fun _ h => h true
  have h₁ := join_maps X.cont Y.cont m₁ A (V ∩ U) (inter_mem hV hU)
  letI := FloerStage.standard T p q k δ X.radius
  letI := FloerStage.standard T q r k δ Y.radius
  have h₂ := join_maps (γ₁ := fun _ => X.center) (γ₂ := fun _ => Y.center)
    continuous_const continuous_const m₁ A univ univ_mem
  filter_upwards [h₁,h₂,eventually_ge_atTop (D₁+2),eventually_ge_atTop (D₂+2),
    eventually_ge_atTop 2] with L h₁ h₂ hL₁ hL₂ hL d hd
  obtain ⟨w,z,hz,h⟩ := h₁
  obtain ⟨u,_,_,h'⟩ := h₂
  have hpr := fun t => (h t).2.1
  have hcol := fun t => (h t).2.2.2.2
  have hpre := (h' a).2.1
  have hct := hpre.center hu hv hL₁ hL₂ hL
  have he : d.glued.stage.map = w a := (hpr a).eq_of_isPregluing hx.symm hy.symm hd
  have hn : ∀ t, Near B X.center.map (X.γ t).map → Near B Y.center.map (Y.γ t).map →
      Near B (u a) (w t) := by
    intro t h₃ h₄
    refine hpre.near (hpr t) h₃ h₄ ?_
    intro y hy
    rw [hct y hy,← hcol t y hy]
    exact (h t).2.2.1.2 y
  have ha := hn a hnx hny
  rw [← he] at ha
  have htr := translated_of_pre X.cont Y.cont hpr z hz hcol
  have hc := continuous_map_stage X.cont Y.cont hpr htr (fun t => (h t).1) d.glued.stage
  obtain ⟨Z,hg,hc',hw,hm⟩ := track_with_center d.glued hP hb (hg₁.glue hg₂ hd)
    (u a) (h' a).1 ha w (fun t => (h t).1) hc
  refine ⟨Z,z,⟨hd,hg,(hw a).trans he.symm,?_,?_,?_,?_,?_,?_⟩,
    fun t => ⟨(h t).2.2.1.1,(h t).2.2.2.1⟩⟩
  · rw [hc']; exact hpre
  · intro t; rw [hw]; exact hpr t
  · rw [hc']; exact hct
  · intro t; rw [hw]; exact hcol t
  · rw [hc']; exact ha
  · intro t ht₁ ht₂
    exact ⟨by rw [hc',hw]; exact hn t ht₁ ht₂,hm t (hn t ht₁ ht₂)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
