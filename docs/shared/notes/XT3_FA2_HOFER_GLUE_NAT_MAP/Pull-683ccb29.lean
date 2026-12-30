import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Weak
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
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
variable {a : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization a.includeData V)
    (D : ∀ x : V, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
       (g.toTrivialization.tgtModel x) (D x))

include hD in
theorem pull_physical (s : FloerStage T p q k δ R₁) (h : s.includeData ∈ V)
    (w : g.W) {ξ : PlaneCoord → T.E} {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hξ : g.toTrivialization.srcRef.rel w ξ)
    (hη : g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D ⟨s.includeData,h⟩ w) η) :
    Physical s (fun y => g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y (ξ y))
      (fun y => (g.toTrivialization.tgtTransport ⟨s.includeData,h⟩ y).toContinuousLinearMap.comp (η y)) := by
  let x : V := ⟨s.includeData,h⟩
  have h₁ := g.toTrivialization.tgt_rep x _ η hη
  have h₂ : g.toTrivialization.tgtIso x (g.toTrivialization.pull D x w) =
      D x (g.toTrivialization.srcIso x w) := by simp [FloerTrivialization.pull]
  rw [h₂] at h₁
  exact Physical.of_models (hD x) (g.toTrivialization.src_rep x w ξ hξ) h₁

variable {m : FloerModelledDatum T p q k δ} (X : Window m)

theorem Window.op_physical (s : FloerStage T p q k δ R₁) (h : s.includeData ∈ X.V)
    (w : m.W) {ξ : PlaneCoord → T.E} {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hξ : m.src.rel w ξ) (hη : m.tgt.rel (X.op ⟨s.includeData,h⟩ w) η) :
    Physical s (fun y => X.src s h y (ξ y)) (fun y => (X.tgt s h y).toContinuousLinearMap.comp (η y)) := by
  let b : X.V := ⟨m.stage.includeData,X.mem⟩
  let x : X.V := ⟨s.includeData,h⟩
  let σ := X.g.toTrivialization.srcTransport b
  let τ := X.g.toTrivialization.tgtTransport b
  have h₁ : X.g.toTrivialization.srcRef.rel (X.base.entry w)
      (fun y => (σ y).symm (ξ y)) := by
    obtain ⟨f,hf⟩ := X.g.toTrivialization.srcRef.isRealization.exists_rep (X.base.entry w)
    have he := sourceModel_rel_ae_eq _ (X.g.toTrivialization.src_rep b _ f hf) (X.base.entry_rep w ξ hξ)
    refine sourceModel_rel_of_ae _ hf ?_
    filter_upwards [he] with y hy
    change σ y (f y) = ξ y at hy
    rw [← hy,ContinuousLinearEquiv.symm_apply_apply]
  have h₂ : X.g.toTrivialization.tgtRef.rel (X.base.exit (X.op x w))
      (fun y => (τ y).symm.toContinuousLinearMap.comp (η y)) := by
    obtain ⟨f,hf⟩ := X.g.toTrivialization.tgtRef.isRealization.exists_rep (X.base.exit (X.op x w))
    have he := targetModel_rel_ae_eq _ (X.g.toTrivialization.tgt_rep b _ f hf) (X.base.exit_rep _ _ hη)
    refine targetModel_rel_of_ae _ hf ?_
    filter_upwards [he] with y hy
    apply ContinuousLinearMap.ext
    intro v
    have hy' : τ y (f y v) = η y v := congrArg (fun A : PlaneCoord →L[ℝ] T.E => A v) hy
    change f y v = (τ y).symm (η y v)
    rw [← hy',ContinuousLinearEquiv.symm_apply_apply]
  have he : X.base.exit (X.op x w) = X.g.toTrivialization.pull X.td.D x (X.base.entry w) :=
    X.base.exit.apply_symm_apply (X.g.toTrivialization.pull X.td.D x (X.base.entry w))
  rw [he] at h₂
  have hp := pull_physical (a := X.center) X.g X.td.D X.td.models s h (X.base.entry w) h₁ h₂
  exact hp

-- Construct the standard short-cylinder setup with the specified common transport.
theorem common_setup {P : FloerRealTransport T} (hP : CommonSmooth P) (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) :
    ∃ S : ConstOrbitSetup m₁ A₁, S.g.transport = P := by
  letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
  let sq := constOrbitStage m₁ A₁
  obtain ⟨c⟩ := Norm.floerNormChoice_nonempty sq.includeData.1.raw
  let Uq := floerTrivializationDomain sq.includeData P c
  obtain ⟨hUq,hsq_Uq,g,hg,-,-⟩ := common_triv P hP sq.includeData c
  have hnorms := Norms.proved T q q k δ sq.includeData Uq hUq hsq_Uq g
  have hD_ex : ∀ x : Uq, ∃ (D : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) D ∧ fredholmCondition D := fun x => by
    obtain ⟨_, _, D, hmod, hfred⟩ := FloerDerivative.onModels x.1.1
      (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨D, hmod, hfred⟩
  choose D hD hFred using hD_ex
  have hcont := Operator.proved T q q k δ sq.includeData Uq hUq hsq_Uq g D hD
  exact ⟨{
    sq := sq
    sq_eq := rfl
    Uq := Uq
    hUq := hUq
    hsq_Uq := hsq_Uq
    g := g
    D := D
    hD := hD
    hFred := hFred
    hnorms := hnorms
    hcont := hcont },hg⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
