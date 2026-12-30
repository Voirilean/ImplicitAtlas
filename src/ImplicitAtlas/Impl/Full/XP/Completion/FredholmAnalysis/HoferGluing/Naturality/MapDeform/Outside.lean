import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Side
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Outer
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
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

def ExtendsW (m : FloerModelledDatum T p q k δ) (m' : FloerModelledDatum T p' q' k δ)
    (U : Set ℝ) (l : ℝ) (w : m.W) (w' : m'.W) : Prop :=
  ∀ ξ' : PlaneCoord → T.E, m'.src.rel w' ξ' → ∃ ξ : PlaneCoord → T.E, m.src.rel w ξ ∧
    ∀ y : PlaneCoord, y 1 ∈ U → ξ y = ξ' (y+l • planeDir 1)

def ExtendsY (m : FloerModelledDatum T p q k δ) (m' : FloerModelledDatum T p' q' k δ)
    (c : ℝ → ℝ) (l : ℝ) (v : m.Y) (v' : m'.Y) : Prop :=
  ∀ η : PlaneCoord → PlaneCoord →L[ℝ] T.E,
    m'.tgt.rel v' (fun y => (1-neckCut17 (y 1)) • η y) →
    m.tgt.rel v (fun y => c (y 1+l) • η (y+l • planeDir 1))

theorem Side.estimate {h : (X.γ t).includeData ∈ X.V} {h' : (Z.γ t).includeData ∈ Z.V}
    (J : Side X Z t l U h h')
    (hb : ∀ y : PlaneCoord, y 1 ∈ U → m.stage.map.outward true y =
      m'.stage.map.outward true (y+l • planeDir 1))
    {c : ℝ → ℝ} {M : ℝ} (hm : MultBound m c M) (hM : 0 ≤ M)
    (hz : ∀ s, s ∉ U → c (s+l) = 0)
    {w : m.W} {w' : m'.W} {v : m.Y} {v' : m'.Y}
    (hw : ExtendsW m m' U l w w') (hv : ExtendsY m m' c l v v')
    {η' : PlaneCoord → PlaneCoord →L[ℝ] T.E}
    (hη' : m'.tgt.rel ((Z.op ⟨_,h'⟩ - m'.op) w') η')
    (hd : m'.tgt.rel v' (fun y => (1-neckCut17 (y 1)) • η' y)) :
    ‖v‖ ≤ M * (‖X.op ⟨_,h⟩ - m.op‖ * ‖w‖) := by
  obtain ⟨ξ',hξ'⟩ := m'.src.isRealization.exists_rep w'
  obtain ⟨ξ,hξ,he⟩ := hw ξ' hξ'
  let D := X.op ⟨_,h⟩ - m.op
  obtain ⟨η,hη⟩ := m.tgt.isRealization.exists_rep (D w)
  obtain ⟨f,hf,hfr⟩ := hm l
  have eq : v = f (D w) := by
    refine tgt_eq_of_ae' m.tgt (hv _ hd) (hfr _ _ hη) ?_
    filter_upwards [J.diff hb hξ hξ' he hη hη'] with y hy
    by_cases hs : y 1 ∈ U
    · rw [hy hs]
    rw [hz _ hs,zero_smul,zero_smul]
  rw [eq]
  exact (f.le_opNorm _).trans (mul_le_mul hf (D.le_opNorm w) (norm_nonneg _) hM)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
