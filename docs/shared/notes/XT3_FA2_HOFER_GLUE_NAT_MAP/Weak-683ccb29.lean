import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Geometry
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2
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

/-- Realization-free form of the local comparison, retaining the geometric weak equation. -/
def Physical (s : FloerStage T p q k δ R) (ξ : PlaneCoord → T.E)
    (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) : Prop :=
  ∃ C : FloerConnectionData s.includeData.1.raw, FloerWeakEquation C .trajectory ξ η

theorem Physical.of_models {s : FloerStage T p q k δ R}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel s.includeData.1 W} {mt : FloerTargetModel s.includeData.1 Y}
    {D : W →L[ℝ] Y} (hD : IsFloerLinearizationOn ms mt D)
    {w : W} {ξ : PlaneCoord → T.E} {η : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hξ : ms.rel w ξ) (hη : mt.rel (D w) η) : Physical s ξ η := by
  obtain ⟨C⟩ := hD.1
  exact ⟨C,hD.weak C hξ hη⟩

theorem Physical.compare {p' q' : FloerEnd T} {s : FloerStage T p q k δ R}
    {s' : FloerStage T p' q' k δ R₁} {ξ ξ' : PlaneCoord → T.E}
    {η η' : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (h : Physical s ξ η) (h' : Physical s' ξ' η')
    (U : Set ℝ) (ho : IsOpen U) (l : ℝ)
    (hH : ∀ x ∈ U, s'.path.H x = s.path.H (x+l))
    (hJ : ∀ x ∈ U, s'.path.J x = s.path.J (x+l))
    (hu : ∀ y : PlaneCoord, y 1 ∈ U → s'.map.outward true y = s.map.outward true (y + l • planeDir 1))
    (he : ∀ y : PlaneCoord, y 1 ∈ U → ξ' y = ξ (y + l • planeDir 1)) :
    ∀ᵐ y : PlaneCoord, y 1 ∈ U → η' y = η (y + l • planeDir 1) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨C',h'⟩ := h'
  have hm := (ho.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
  have hcmp := floerWeakEquation_shift_leibniz C C' U ho l hH hJ hu
    (a := fun _ => (1 : ℝ)) contDiff_const h h'
    (ae_restrict_of_forall_mem hm fun y hy => by rw [one_smul]; exact he y hy)
  filter_upwards [(ae_restrict_iff' hm).mp hcmp] with y hy hU
  simpa [deriv_const] using hy hU

theorem Physical.local_eq {p' q' : FloerEnd T} {s : FloerStage T p q k δ R}
    {s' : FloerStage T p' q' k δ R₁} {ξ ξ' : PlaneCoord → T.E}
    {η η' : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (h : Physical s ξ η) (h' : Physical s' ξ' η')
    (U : Set ℝ) (ho : IsOpen U)
    (hH : ∀ x ∈ U, s'.path.H x = s.path.H x) (hJ : ∀ x ∈ U, s'.path.J x = s.path.J x)
    (hu : ∀ y : PlaneCoord, y 1 ∈ U → s'.map.outward true y = s.map.outward true y)
    (he : ∀ y : PlaneCoord, y 1 ∈ U → ξ' y = ξ y) :
    ∀ᵐ y : PlaneCoord, y 1 ∈ U → η' y = η y := by
  simpa using h.compare h' U ho 0 (by simpa using hH) (by simpa using hJ)
    (by simpa using hu) (by simpa using he)

theorem rel_sub {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {v w : Y} {η θ : FloerForms x.raw}
    (hη : m.rel v η) (hθ : m.rel w θ) : m.rel (v-w) (fun y => η y - θ y) := by
  have h := m.isRealization.rel_add _ _ _ _ hη (m.isRealization.rel_smul (-1) _ _ hθ)
  rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg] at h
  exact h
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
