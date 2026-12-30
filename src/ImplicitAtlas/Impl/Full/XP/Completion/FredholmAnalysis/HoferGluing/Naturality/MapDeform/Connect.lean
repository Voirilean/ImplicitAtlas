import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Uniform
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Bridge
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {X : Branch m₁} {Y : Branch m₂}
  {I : AuxInnerProduct (X.C.n+Y.C.n)} {a t t' : unitInterval} {ε : ℝ}
  {n₁ n₁' : FloerModelledDatum T p q k δ} {n₂ n₂' : FloerModelledDatum T q r k δ}

private theorem eventual_end (hpre : FloerGluingPreglue) (hlin : FloerGluingLinear)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (h₁ : X.At ε t n₁) (h₂ : Y.At ε t n₂) (A : FloerTube q)
    (I : AuxInnerProduct (X.C.n+Y.C.n)) :
    ∀ᶠ L : ℝ in atTop, ∃ (d : FloerGluingDiagram n₁ n₂) (S : FloerStabilization d)
      (κ : Broken S ≃ₗ[ℝ] stabilizedKernel d.glued.op S.L₃),
      d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧ S.Matches h₁.stab h₂.stab I ∧ S.Glued κ := by
  have hm' : n₁.stage.path.matches n₂.stage.path := by rw [h₁.path_base,h₂.path_base]; exact hm
  obtain ⟨L₁,hL₁⟩ := hpre.1 n₁ n₂ hm' A
  obtain ⟨L₂,hL₂⟩ := hlin n₁ n₂ hm' A h₁.stab h₂.stab I
  filter_upwards [eventually_ge_atTop L₁,eventually_ge_atTop L₂] with L hp hl
  obtain ⟨d,hd,ht⟩ := hL₁ L hp
  obtain ⟨S,κ,hS,hκ⟩ := hL₂ L d hd ht hl
  exact ⟨d,S,κ,hd,ht,hS,hκ⟩

theorem connect (hpre : FloerGluingPreglue) (hlin : FloerGluingLinear)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (H : Pair B P X.toTrack Y.toTrack a)
    (h₁ : X.At ε t n₁) (h₂ : Y.At ε t n₂)
    (h₁' : X.At ε t' n₁') (h₂' : Y.At ε t' n₂')
    (hs : ∀ u, Admissible B X.toTrack Y.toTrack ε (segMap t t' u))
    (hp : ∀ᶠ L : ℝ in atTop, Prepared B P A a X Y I ε L) :
    FloerGluingPairConnected n₁ n₁' n₂ n₂' := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (hp.and
    ((eventual_end hpre hlin hm h₁ h₂ A I).and (eventual_end hpre hlin hm h₁' h₂' A I)))
  refine ⟨A,h₁.stab,h₂.stab,h₁'.stab,h₂'.stab,I,I,L₀,rfl,rfl,?_⟩
  intro L hL
  obtain ⟨⟨F,S,h,Q,c,C,U,V,ρ,ha,Hr,Z,z,J,hc⟩,⟨e,S₀,κ₀,he,hl,h₀,hk⟩,
    e',S₁,κ₁,he',hl',h₀',hk'⟩ := hL₀ L hL
  have ht := hs 0
  have ht' := hs 1
  rw [segMap_zero] at ht
  rw [segMap_one] at ht'
  obtain ⟨hn,hv⟩ := J.mem _ ht.2.2.1 ht.2.2.2
  obtain ⟨hn',hv'⟩ := J.mem _ ht'.2.2.1 ht'.2.2.2
  have h₃ := J.point h₁.toPoint h₂.toPoint he hv
  have h₃' := J.point h₁'.toPoint h₂'.toPoint he' hv'
  have j := J.aligned H.hx H.hy H.ha H.ha' h₁.toPoint h₂.toPoint h₃ he
  have j' := J.aligned H.hx H.hy H.ha H.ha' h₁'.toPoint h₂'.toPoint h₃' he'
  rw [← h₃.map] at hn
  rw [← h₃'.map] at hn'
  obtain ⟨T₁,T₂,T₃,hfam⟩ := Hr.bridge (h₁ := h₁) (h₂ := h₂) (h₁' := h₁') (h₂' := h₂')
    ha J (H.hg₁.glue H.hg₂ J.hd) hs (fun u => hc _ (hs u)) hn hn' j j' h₀ hl hk h₀' hl' hk'
  exact ⟨e,S₀,κ₀,e',S₁,κ₁,T₁,T₂,T₃,he,h₀,hk,he',h₀',hk',hfam⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
