import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local.StabilizePad
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Connect
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Zero
/-! # Local gluing in fixed-path, fixed-weight families

The scale and all long-neck constants are chosen at the base parameter.
For each nearby pair of parameters the endpoint stabilizations are carried
through the same windows. The isomorphisms furnished by linear gluing are
the actual orthogonal projections, compared to a common family of frames.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open Filter Set Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
variable {T : FloerTarget} {p q r : FloerEnd T} {k R₁ R₂ : ℕ} {δ : ℝ}

theorem result_nontrivial (hT : Nontrivial T.E) (hpre : FloerGluingPreglue)
    (hlin : FloerGluingLinear)
    {γ₁ : unitInterval → FloerStage T p q k δ R₁}
    {γ₂ : unitInterval → FloerStage T q r k δ R₂}
    (hγ₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (hγ₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (hp₁ : ∀ t, (γ₁ t).path = (γ₁ 0).path) (hp₂ : ∀ t, (γ₂ t).path = (γ₂ 0).path)
    (hm : (γ₁ 0).path.matches (γ₂ 0).path) (t₀ : unitInterval) :
    Result γ₁ γ₂ t₀ := by
  obtain ⟨m₁,h₁,e₁⟩ := exists_modelledDatum (γ₁ t₀)
  obtain ⟨m₂,h₂,e₂⟩ := exists_modelledDatum (γ₂ t₀)
  have hmatch : m₁.stage.path.matches m₂.stage.path := by
    rw [h₁,h₂,hp₁ t₀,hp₂ t₀]
    exact hm
  have pp₁ : ∀ t, (γ₁ t).path = m₁.stage.path := fun t => by rw [h₁,hp₁ t,hp₁ t₀]
  have pp₂ : ∀ t, (γ₂ t).path = m₂.stage.path := fun t => by rw [h₂,hp₂ t,hp₂ t₀]
  obtain ⟨A,_,_,_⟩ := m₁.stage.weighted.2 false
  obtain ⟨P,hP⟩ := exists_common m₁.stage.includeData.1.raw
  obtain ⟨B₀,hb⟩ := exists_chart_band T
  obtain ⟨B₁,hg₁⟩ := exists_good P m₁.stage
  obtain ⟨B₂,hg₂⟩ := exists_good P m₂.stage
  let B := B₀.meet (B₁.meet B₂)
  have hb' : Charts B := by
    intro x
    obtain ⟨b,h⟩ := hb x
    refine ⟨b,?_⟩
    filter_upwards [h] with y hy
    exact fun z hz => hy z hz.1
  obtain ⟨U₁,D₁,hx,hu,hx',hnx⟩ := Track.exists_track hT hP B hγ₁ pp₁ e₁.symm
  obtain ⟨U₂,D₂,hy,hv,hy',hny⟩ := Track.exists_track hT hP B hγ₂ pp₂ e₂.symm
  obtain ⟨C₁⟩ := hpre.2 m₁
  obtain ⟨C₂⟩ := hpre.2 m₂
  obtain ⟨X,hX,_⟩ := Branch.exists_branch U₁ C₁
  obtain ⟨Y,hY,_⟩ := Branch.exists_branch U₂ C₂
  subst U₁
  subst U₂
  have H : Pair B P X.toTrack Y.toTrack t₀ :=
    ⟨hP,hb',hg₁.mono (fun _ h => h.2.1),hg₂.mono (fun _ h => h.2.2),hx,hy,
      (hx' t₀).trans e₁.symm,(hy' t₀).trans e₂.symm,hnx,hny,⟨D₁,hu⟩,⟨D₂,hv⟩⟩
  let I := Local.stdAuxInner (X.C.n+Y.C.n)
  obtain ⟨ε,he,hs₁,hs₂,hε⟩ := prepare hlin hmatch H A I
  obtain ⟨U,ho,ha,hs⟩ := segment_nhds (H.eventually_admissible he)
  refine ⟨U,ho,ha,?_⟩
  intro s hsu t htu
  have hst := hs s hsu t htu
  have cs := hst 0
  have ct := hst 1
  rw [segMap_zero] at cs
  rw [segMap_one] at ct
  obtain ⟨n₁,a₁⟩ := X.exists_at cs.1 hs₁
  obtain ⟨n₂,a₂⟩ := Y.exists_at cs.2.1 hs₂
  obtain ⟨n₁',a₁'⟩ := X.exists_at ct.1 hs₁
  obtain ⟨n₂',a₂'⟩ := Y.exists_at ct.2.1 hs₂
  exact ⟨n₁,n₁',n₂,n₂',a₁.path_base.trans (pp₁ s).symm,a₁.toPoint.map.trans (hx' s),
    a₁'.path_base.trans (pp₁ t).symm,a₁'.toPoint.map.trans (hx' t),
    a₂.path_base.trans (pp₂ s).symm,a₂.toPoint.map.trans (hy' s),
    a₂'.path_base.trans (pp₂ t).symm,a₂'.toPoint.map.trans (hy' t),
    connect hpre hlin hmatch H a₁ a₂ a₁' a₂' hst hε⟩

/-- Local map deformation at fixed paths and fixed Sobolev weight. -/
theorem proved : FloerGluingMapDeformLocal := by
  intro hpre hlin T p q r k δ R₁ R₂ γ₁ γ₂ hγ₁ hγ₂ hp₁ hp₂ hm t₀
  rcases subsingleton_or_nontrivial T.E with hT | hT
  · exact result_zero hT hpre hlin hγ₁ hγ₂ hp₁ hp₂ hm t₀
  · exact result_nontrivial hT hpre hlin hγ₁ hγ₂ hp₁ hp₂ hm t₀

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
