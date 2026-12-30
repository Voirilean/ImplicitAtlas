import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Inner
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
variable {m : FloerModelledDatum T p q k δ} {n : FloerModelledDatum T p r k δ}
  {A : FloerTube q} {P : FloerRealTransport T}
  {S : ConstOrbitSetup m A} {X : Track n}
variable {u v : FloerStage T q q k δ 0} {t : unitInterval}
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Full.EL.FamilyDet

theorem Track.base_op {a : unitInterval} (ha : (X.γ a).map = n.stage.map) :
    ∃ h : (X.γ a).includeData ∈ X.V, X.op ⟨_,h⟩ = n.op := by
  have he := includeData_eq_of_path_map (X.γ a) n.stage (X.path a) ha
  have hm : (X.γ a).includeData ∈ X.V := he.symm ▸ X.mem
  refine ⟨hm,?_⟩
  rw [show (⟨_,hm⟩ : X.V) = ⟨_,X.mem⟩ from Subtype.ext he]
  exact X.op_base

theorem Core.error (J : Core S X u P)
    {a : unitInterval} (ha : (X.γ a).map = n.stage.map) {v₀ : FloerStage T q q k δ 0}
    (h : (X.γ t).includeData ∈ X.V)
    (hv : v.includeData ∈ S.Uq) (hv' : v.path = u.path)
    (hv₀ : v₀.includeData ∈ S.Uq) (hv₀' : v₀.path = u.path)
    (he : ∀ y : PlaneCoord, |y 1| < 3/2 → (X.γ t).map.outward true y = v.map.outward true y)
    (he₀ : ∀ y : PlaneCoord, |y 1| < 3/2 → (X.γ a).map.outward true y = v₀.map.outward true y)
    {w : n.W} {f : S.g.W} {ξ : PlaneCoord → T.E}
    {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hξ : n.src.rel w ξ) (hη : n.tgt.rel ((X.op ⟨_,h⟩ - n.op) w) η)
    (hf : S.g.toTrivialization.srcRef.rel f
      (fun y => (shortSrc S u J.hu y).symm (neckCut98 (y 1) • ξ y))) :
    ∃ θ : PlaneCoord → PlaneCoord →L[ℝ] T.E,
      S.g.toTrivialization.tgtRef.rel ((shortOp S v hv - shortOp S v₀ hv₀) f) θ ∧
      ∀ᵐ y : PlaneCoord, neckCut17 (y 1) • η y =
        neckCut17 (y 1) • (shortTgt S u J.hu y).toContinuousLinearMap.comp (θ y) := by
  obtain ⟨hb,hop⟩ := Track.base_op ha
  obtain ⟨(ψ : PlaneCoord → PlaneCoord →L[ℝ] T.E),hψ⟩ := n.tgt.isRealization.exists_rep (n.op w)
  obtain ⟨(θ : PlaneCoord → PlaneCoord →L[ℝ] T.E),hθ⟩ :=
    S.g.toTrivialization.tgtRef.isRealization.exists_rep (shortOp S v hv f)
  obtain ⟨(θ₀ : PlaneCoord → PlaneCoord →L[ℝ] T.E),hθ₀⟩ :=
    S.g.toTrivialization.tgtRef.isRealization.exists_rep (shortOp S v₀ hv₀ f)
  have hη' := n.tgt.isRealization.rel_add _ _ _ _ hη hψ
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at hη'
  have hp := J.local h hv hv' he hξ hη' hf hθ
  rw [← hop] at hψ
  have hq := J.local hb hv₀ hv₀' he₀ hξ hψ hf hθ₀
  refine ⟨_,rel_sub _ hθ hθ₀,?_⟩
  filter_upwards [hp,hq] with y hy hz
  rw [Pi.add_apply,smul_add,hz] at hy
  rw [ContinuousLinearMap.comp_sub,smul_sub]
  exact eq_sub_of_add_eq hy

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
