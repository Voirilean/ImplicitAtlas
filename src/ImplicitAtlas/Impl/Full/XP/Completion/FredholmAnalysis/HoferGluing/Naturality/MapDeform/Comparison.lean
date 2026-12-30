import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Geometry
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Endpoint
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
  {m m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {B C : Band T} {P : FloerRealTransport T}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {e : FloerGluingDiagram n₁ n₂}

/-- Comparison with the true, unweighted inner product of the endpoint. -/
theorem Window.compare_l2 (X : Window d.glued) (hP : X.g.transport = P)
    (hg : Good B P d.glued.stage.path)
    (hb : Near B X.center.map d.glued.stage.map) (h : e.glued.stage.includeData ∈ X.V)
    (hs : Near B X.center.map e.glued.stage.map) (hp : e.glued.stage.path = d.glued.stage.path)
    (hd : d.L2Sub = ⊤) (he : e.L2Sub = ⊤)
    {n : ℕ} (I : AuxInnerProduct n) (a : Aux n) (w : d.glued.W) :
    let f := gluedL2NormSq d hd I (a,w)
    let g := gluedL2NormSq e he I (a,(X.enter h).symm w)
    f ≤ 3 * g ∧ g ≤ 3 * f := by
  obtain ⟨ξ,hξ⟩ := d.glued.src.isRealization.exists_rep w
  have hη := X.enter_rep (n := e.glued) h w ξ hξ
  let z := (X.enter (n := e.glued) h).symm w
  let η := fun y => X.src e.glued.stage h y (ξ y)
  have hw : w ∈ d.L2Sub := hd.symm ▸ Submodule.mem_top
  have hz : z ∈ e.L2Sub := he.symm ▸ Submodule.mem_top
  have hf := d.inner_l2 w w ξ ξ hw hw hξ hξ
  have hg' := e.inner_l2 z z η η hz hz hη hη
  have cmp := fun y => X.src_metric hP hg hb e.glued.stage h hs hp y (ξ y)
  have h₁ : d.inner ⟨w,hw⟩ ⟨w,hw⟩ ≤ 3 * e.inner ⟨z,hz⟩ ⟨z,hz⟩ := by
    rw [hf.2,hg'.2,← integral_mul_left]
    exact integral_mono hf.1 (hg'.1.const_mul 3) (fun y => (cmp y).1)
  have h₂ : e.inner ⟨z,hz⟩ ⟨z,hz⟩ ≤ 3 * d.inner ⟨w,hw⟩ ⟨w,hw⟩ := by
    rw [hf.2,hg'.2,← integral_mul_left]
    exact integral_mono hg'.1 (hf.1.const_mul 3) (fun y => (cmp y).2)
  let f := I.inner a a + d.inner ⟨w,hw⟩ ⟨w,hw⟩
  let g := I.inner a a + e.inner ⟨z,hz⟩ ⟨z,hz⟩
  change f ≤ 3 * g ∧ g ≤ 3 * f
  dsimp only [f,g]
  constructor <;> linarith only [I.nonneg a,h₁,h₂]
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
