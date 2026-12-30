import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Pull
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Fibers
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
variable {p' q' : FloerEnd T} {m : FloerModelledDatum T p q k δ}
  {m' : FloerModelledDatum T p' q' k δ}
  {X : Track m} {Z : Track m'} {t : unitInterval} {l : ℝ} {U : Set ℝ}

/-- Description on a translated exterior, in the coordinates of the broken piece. -/
structure Side (X : Track m) (Z : Track m') (t : unitInterval) (l : ℝ) (U : Set ℝ)
    (h : (X.γ t).includeData ∈ X.V) (h' : (Z.γ t).includeData ∈ Z.V) : Prop where
  ho : IsOpen U
  hH : ∀ x ∈ U, m.stage.path.H x = m'.stage.path.H (x+l)
  hJ : ∀ x ∈ U, m.stage.path.J x = m'.stage.path.J (x+l)
  hu : ∀ y : PlaneCoord, y 1 ∈ U →
    (X.γ t).map.outward true y = (Z.γ t).map.outward true (y+l • planeDir 1)
  fibers : ∀ y : PlaneCoord, y 1 ∈ U →
    X.src (X.γ t) h y = Z.src (Z.γ t) h' (y+l • planeDir 1) ∧
    X.tgt (X.γ t) h y = Z.tgt (Z.γ t) h' (y+l • planeDir 1)

variable {h : (X.γ t).includeData ∈ X.V} {h' : (Z.γ t).includeData ∈ Z.V}
  {w : m.W} {w' : m'.W} {ξ ξ' : PlaneCoord → T.E}
  {η η' : PlaneCoord → PlaneCoord →L[ℝ] T.E}

theorem Side.curr (J : Side X Z t l U h h')
    (hw : m.src.rel w ξ) (hw' : m'.src.rel w' ξ')
    (he : ∀ y : PlaneCoord, y 1 ∈ U → ξ y = ξ' (y+l • planeDir 1))
    (hη : m.tgt.rel (X.op ⟨_,h⟩ w) η) (hη' : m'.tgt.rel (Z.op ⟨_,h'⟩ w') η') :
    ∀ᵐ y : PlaneCoord, y 1 ∈ U → η y = η' (y+l • planeDir 1) := by
  have hh := (Z.op_physical (Z.γ t) h' _ hw' hη').compare
    (X.op_physical (X.γ t) h _ hw hη) U J.ho l
    (by rw [X.path,Z.path]; exact J.hH) (by rw [X.path,Z.path]; exact J.hJ) J.hu
    (fun y hy => by rw [(J.fibers y hy).1, he y hy])
  filter_upwards [hh] with y hy hu
  have hly := hy hu
  rw [(J.fibers y hu).2] at hly
  apply ContinuousLinearMap.ext
  intro v
  exact (Z.tgt (Z.γ t) h' _).injective
    (congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hly)

theorem Side.diff (J : Side X Z t l U h h')
    (hb : ∀ y : PlaneCoord, y 1 ∈ U → m.stage.map.outward true y =
      m'.stage.map.outward true (y+l • planeDir 1))
    (hw : m.src.rel w ξ) (hw' : m'.src.rel w' ξ')
    (he : ∀ y : PlaneCoord, y 1 ∈ U → ξ y = ξ' (y+l • planeDir 1))
    (hη : m.tgt.rel ((X.op ⟨_,h⟩ - m.op) w) η)
    (hη' : m'.tgt.rel ((Z.op ⟨_,h'⟩ - m'.op) w') η') :
    ∀ᵐ y : PlaneCoord, y 1 ∈ U → η y = η' (y+l • planeDir 1) := by
  obtain ⟨(α : PlaneCoord → PlaneCoord →L[ℝ] T.E),hα⟩ := m.tgt.isRealization.exists_rep (m.op w)
  obtain ⟨(β : PlaneCoord → PlaneCoord →L[ℝ] T.E),hβ⟩ := m'.tgt.isRealization.exists_rep (m'.op w')
  have h₁ := m.tgt.isRealization.rel_add _ _ _ _ hη hα
  have h₂ := m'.tgt.isRealization.rel_add _ _ _ _ hη' hβ
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at h₁ h₂
  have h₃ := (Physical.of_models m'.models hw' hβ).compare
    (Physical.of_models m.models hw hα) U J.ho l J.hH J.hJ hb he
  filter_upwards [h₃,J.curr hw hw' he h₁ h₂] with y hy hz hu
  have hz' : η y + α y = η' (y+l • planeDir 1) + β (y+l • planeDir 1) := hz hu
  rw [hy hu] at hz'
  exact add_right_cancel hz'
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
