import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Scale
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

/-- Conditions on the two chosen windows, prior to selecting the neck length. -/
structure Pair (B : Band T) (R : FloerRealTransport T) (X : Track m₁)
    (Y : Track m₂) (a : unitInterval) : Prop where
  hR : CommonSmooth R
  hb : Charts B
  hg₁ : Good B R m₁.stage.path
  hg₂ : Good B R m₂.stage.path
  hx : X.g.transport = R
  hy : Y.g.transport = R
  ha : (X.γ a).map = m₁.stage.map
  ha' : (Y.γ a).map = m₂.stage.map
  nx : ∀ᶠ t in 𝓝 a, Near B X.center.map (X.γ t).map
  ny : ∀ᶠ t in 𝓝 a, Near B Y.center.map (Y.γ t).map
  ex : ∃ b, AtEnds X.center.map b
  ey : ∃ b, AtEnds Y.center.map b

def Admissible (B : Band T) (X : Track m₁) (Y : Track m₂) (ε : ℝ) (t : unitInterval) : Prop :=
  X.Close ε t ∧ Y.Close ε t ∧ Near B X.center.map (X.γ t).map ∧ Near B Y.center.map (Y.γ t).map

theorem Pair.eventually_admissible (H : Pair B R X Y a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 a, Admissible B X Y ε t :=
  (X.eventually_close H.ha hε).and ((Y.eventually_close H.ha' hε).and (H.nx.and H.ny))

def Follow (B : Band T) (R : FloerRealTransport T) (X : Track m₁) (Y : Track m₂)
    (a : unitInterval) (ε ρ : ℝ) (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L) : Prop :=
  ∃ (Z : Track F.d₁.glued) (z : unitInterval → FloerStage T q q k δ 0),
    Joined B R A₁ L X Y Z z a ∧
      ∀ t, Admissible B X Y ε t → Scaled Z F.transport.entry F.transport.exit ρ t

theorem Pair.short_stages (H : Pair B R X Y a) (S : ConstOrbitSetup m₁ A₁)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FloerGluingDiagram m₁ m₂, d.IsPregluing A₁ l →
    ∃ (Z : Track d.glued) (z : unitInterval → FloerStage T q q k δ 0),
      Joined B R A₁ l X Y Z z a ∧
      (∀ t, (z t).path = (constOrbitStage m₁ A₁).path) ∧
      ∀ t, ∃ (hv : (z t).includeData ∈ S.Uq) (hw : (z a).includeData ∈ S.Uq),
        ‖shortOp S (z t) hv - shortOp S (z a) hw‖ ≤ ε := by
  obtain ⟨V,hV,hb⟩ := short_ball S he
  obtain ⟨_,hu⟩ := H.ex
  obtain ⟨_,hv⟩ := H.ey
  filter_upwards [eventually_joined H.hR H.hb H.hg₁ H.hg₂ H.ha H.ha'
    H.nx.self_of_nhds H.ny.self_of_nhds hu hv A₁ V hV] with l hl
  intro d hd
  obtain ⟨Z,z,J,h⟩ := hl d hd
  exact ⟨Z,z,J,fun t => (h t).2,fun t => hb _ (h t).1 _ (h a).1⟩

include D in
theorem follow_of_split (H : Pair B R X Y a) (hR : S_q.g.transport = R)
    {M₁ M₂ M ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hp : MultBound m₁ outerP M₁) (hn : MultBound m₂ outerN M₂)
    (hb : ∀ y, ‖D.splitY (qf.F₀.transport.exit.symm (qf.embedY y))‖ ≤ M * Real.exp (δ * L) * ‖y‖)
    (hs : ∀ d : FloerGluingDiagram m₁ m₂, d.IsPregluing A₁ L →
      ∃ (Z : Track d.glued) (z : unitInterval → FloerStage T q q k δ 0),
        Joined B R A₁ L X Y Z z a ∧ (∀ t, (z t).path = (constOrbitStage m₁ A₁).path) ∧
        ∀ t, ∃ (hv : (z t).includeData ∈ S_q.Uq) (hw : (z a).includeData ∈ S_q.Uq),
          ‖shortOp S_q (z t) hv - shortOp S_q (z a) hw‖ ≤ ε) :
    Follow B R X Y a ε ((max M₁ M₂ + M * D.C_res) * ε) D.F := by
  rw [D.F_eq]
  obtain ⟨Z,z,J,hz,hd⟩ := hs qf.F₀.d₁ qf.F₀.preglue₁
  refine ⟨Z,z,J,?_⟩
  intro t ht
  obtain ⟨hv,hw,h⟩ := hd t
  exact scale_error D J hR H.hx H.hy H.ha H.ha' hM₁ hM₂ hM he hp hn hb
    ht.1 ht.2.1 hv (hz t) hw (hz a) h

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
