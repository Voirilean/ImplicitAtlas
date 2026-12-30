import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Family
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

/-! Thickening a complex family by passive parameters. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

abbrev Coord (r : ℕ) := Fin r → ℂ

variable {g n : ℕ}
def baseChange (hg : stableRange g n) (r : ℕ) :
    (BaseModel g n × Coord r) ≃L[ℂ] BaseModel g (n+r) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    unfold Coord BaseModel
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    unfold stableRange at hg
    omega)

def totalChange (hg : stableRange g n) (r : ℕ) :
    (TotalModel g n × Coord r) ≃L[ℂ] TotalModel g (n+r) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    unfold Coord TotalModel
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    unfold stableRange at hg
    omega)

variable {E H W M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
  (Λ : (E × W) ≃L[ℂ] H) (U : Opens W)

abbrev Box (M : Type) := Re Λ (M × U)

scoped instance chartsBox : ChartedSpace (E × W) (M × U) := prodChartedSpace E M W U

scoped instance manifoldBox :
    IsManifold 𝓘(ℂ,E × W) ω (M × U) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold ((𝓘(ℂ,E)).prod (𝓘(ℂ,W))) ω (M × U))

def left (x : Box Λ U M) : M := (show M × U from x).1
def right (x : Box Λ U M) : U := (show M × U from x).2
def join (x : M) (w : U) : Box Λ U M := (x,w)

theorem left_hol : ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,E) ω (left Λ U (M := M)) := by
  have h : ContMDiff 𝓘(ℂ,E × W) 𝓘(ℂ,E) ω (Prod.fst : M × U → M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst (I := 𝓘(ℂ,E)) (J := 𝓘(ℂ,W))
  exact h.comp (ofRe_hol Λ (M × U))

theorem right_hol : ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,W) ω (right Λ U (M := M)) := by
  have h : ContMDiff 𝓘(ℂ,E × W) 𝓘(ℂ,W) ω (Prod.snd : M × U → U) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd (I := 𝓘(ℂ,E)) (J := 𝓘(ℂ,W))
  exact h.comp (ofRe_hol Λ (M × U))


variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N]

theorem join_hol {f : N → M} {g : N → U}
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ω f) (hg : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,W) ω g) :
    ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,H) ω (fun x => join Λ U (f x) (g x)) := by
  have h : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E × W) ω (fun x => (f x,g x)) := by
    rw [modelWithCornersSelf_prod]
    exact hf.prod_mk hg
  exact (toRe_hol Λ (M × U)).comp h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
