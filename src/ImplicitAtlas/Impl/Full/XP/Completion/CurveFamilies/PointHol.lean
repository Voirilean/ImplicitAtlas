import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Parameters

/-! Adjoining one freely varying fibre coordinate. -/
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

variable (hg : stableRange g n) (V : Opens F.B) (U : Opens (Coord r))

variable {a : F.B} {x : F.T} {φ : PartialHomeomorph F.T (BaseModel g n × ℂ)}
theorem moving_hol (h : disc F a x φ) (i : Fin r)
    (ho : ∀ t, ok F a φ (loc F hg V U t) (coord F hg V U t i)) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω
      (fun t => point F a φ (loc F hg V U t) (coord F hg V U t i)) := by
  intro t
  have hb : ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,BaseModel g n) ω (chartAt (BaseModel g n) a) (loc F hg V U t) :=
    (contMDiffOn_chart (I := 𝓘(ℂ,BaseModel g n)) (x := a)).contMDiffAt
      ((chartAt (BaseModel g n) a).open_source.mem_nhds (ho t).1)
  have hc := contMDiffAt_iff.mp (hb.comp t (loc_hol F hg V U t))
  have hd := contMDiffAt_iff.mp (coord_hol F hg V U i t)
  have hpair : ContMDiffAt 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,BaseModel g n × ℂ) ω
      (fun u => (chartAt (BaseModel g n) a (loc F hg V U u),coord F hg V U u i)) t :=
    contMDiffAt_iff.mpr ⟨hc.1.prod_mk_nhds hd.1,hc.2.prod hd.2⟩
  exact (h.2.2.2.1.contMDiffAt (φ.open_target.mem_nhds (ho t).2)).comp t hpair

theorem read_hol (h : disc F a x φ) (z : (res F V).T)
    (hz : (show restrictTotal F V V.isOpen from z).val ∈ φ.source) :
    ContMDiffAt 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,ℂ) ω
      (fun y : (res F V).T => (φ (show restrictTotal F V V.isOpen from y).val).2) z :=
  contDiff_snd.contMDiff.contMDiffAt.comp z
    ((h.2.2.1.contMDiffAt (φ.open_source.mem_nhds hz)).comp z
      (contMDiff_subtype_val (U := restrictTotal F V V.isOpen)).contMDiffAt)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
