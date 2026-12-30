import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PaddedData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic

/-! Actual fibre coordinates at marked smooth points. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
variable {g n r : ℕ} (F : CurveFamilyData g n)


def point (a : F.B) (φ : PartialHomeomorph F.T (BaseModel g n × ℂ))
    (b : F.B) (w : ℂ) := φ.symm (chartAt (BaseModel g n) a b,w)

def disc (a : F.B) (x : F.T) (φ : PartialHomeomorph F.T (BaseModel g n × ℂ)) : Prop :=
  x ∈ φ.source ∧ φ x = (chartAt (BaseModel g n) a a, 0) ∧
    ContMDiffOn 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,BaseModel g n × ℂ) ω φ φ.source ∧
    ContMDiffOn 𝓘(ℂ,BaseModel g n × ℂ) 𝓘(ℂ,TotalModel g n) ω φ.symm φ.target ∧
    ∀ y ∈ φ.source, F.F.proj y ∈ (chartAt (BaseModel g n) a).source ∧
      (φ y).1 = chartAt (BaseModel g n) a (F.F.proj y)

theorem get_disc (a : F.B) (x : F.T) (hp : F.F.proj x = a)
    (hx : x ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n)) :
    ∃ φ, disc F a x φ :=
  exists_disc F a hp hx

variable {a : F.B} {x : F.T} {φ : PartialHomeomorph F.T (BaseModel g n × ℂ)}

theorem at_zero (h : disc F a x φ) : point F a φ a 0 = x := by
  unfold point
  rw [← h.2.1,φ.left_inv h.1]

theorem at_source (h : disc F a x φ) {y : F.T} (hy : y ∈ φ.source) :
    point F a φ (F.F.proj y) (φ y).2 = y := by
  unfold point
  rw [← (h.2.2.2.2 y hy).2,Prod.mk.eta,φ.left_inv hy]

def ok (a : F.B) (φ : PartialHomeomorph F.T (BaseModel g n × ℂ)) (b : F.B) (w : ℂ) :=
  b ∈ (chartAt (BaseModel g n) a).source ∧ (chartAt (BaseModel g n) a b,w) ∈ φ.target

theorem ok_near (h : disc F a x φ) :
    ∀ᶠ t in 𝓝 (a,(0 : ℂ)), ok F a φ t.1 t.2 := by
  have hf : Tendsto Prod.fst (𝓝 (a,(0 : ℂ))) (𝓝 a) := continuousAt_fst
  have hs : Tendsto Prod.snd (𝓝 (a,(0 : ℂ))) (𝓝 0) := continuousAt_snd
  have he := (chartAt (BaseModel g n) a).continuousAt (mem_chart_source _ a)
  have hφ : (chartAt (BaseModel g n) a a,(0 : ℂ)) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  exact Filter.Eventually.and
    (hf ((chartAt (BaseModel g n) a).open_source.mem_nhds (mem_chart_source _ a)))
    ((he.tendsto.comp hf).prod_mk_nhds hs
      (φ.open_target.mem_nhds hφ))

theorem point_cont (h : disc F a x φ) :
    Tendsto (fun p : F.B × ℂ => point F a φ p.1 p.2) (𝓝 (a,0)) (𝓝 x) := by
  have hf : Tendsto Prod.fst (𝓝 (a,(0 : ℂ))) (𝓝 a) := continuousAt_fst
  have hs : Tendsto Prod.snd (𝓝 (a,(0 : ℂ))) (𝓝 0) := continuousAt_snd
  have he := (chartAt (BaseModel g n) a).continuousAt (mem_chart_source _ a)
  have hφ : (chartAt (BaseModel g n) a a,(0 : ℂ)) ∈ φ.target := h.2.1 ▸ φ.map_source h.1
  rw [← at_zero F h]
  exact (φ.continuousAt_symm hφ).tendsto.comp
    ((he.tendsto.comp hf).prod_mk_nhds hs)

theorem point_proj (h : disc F a x φ) {b : F.B} {w : ℂ} (ho : ok F a φ b w) :
    F.F.proj (point F a φ b w) = b := disc_proj F h.2.2.2.2 ho.1 ho.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
