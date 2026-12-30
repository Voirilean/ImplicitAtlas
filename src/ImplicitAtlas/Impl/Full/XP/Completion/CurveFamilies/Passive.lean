import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MapSurj

/-! Keep both branches and add only passive coordinates in a node chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

def axes (k r : ℕ) : (Coord k × Coord r) ≃L[ℂ] Coord (k+r) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    unfold Coord
    rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun,Module.finrank_fin_fun])

def keep {D K W : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (L : (D × W) ≃L[ℂ] K) : ((ℂ × D) × W) ≃L[ℂ] (ℂ × K) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1.1,L (x.1.2,x.2))
      invFun := fun y => ((y.1,(L.symm y.2).1),(L.symm y.2).2)
      map_add' := fun x y => Prod.ext rfl (map_add L (x.1.2,x.2) (y.1.2,y.2))
      map_smul' := fun a x => Prod.ext rfl (map_smul L a (x.1.2,x.2))
      left_inv := fun x => by simp only [L.symm_apply_apply,Prod.mk.eta]
      right_inv := fun y => by simp only [Prod.mk.eta,L.apply_symm_apply] }

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

abbrev base := Box (baseChange hg r) U F.B
abbrev total := Box (totalChange hg r) U F.T

def proj := map (totalChange hg r) U (baseChange hg r) F.F.proj

theorem proj_hol :
    ContMDiff 𝓘(ℂ,TotalModel g (n+r)) 𝓘(ℂ,BaseModel g (n+r)) ω (proj F hg U) :=
  map_hol (totalChange hg r) U (baseChange hg r) F.hol

theorem regular (x : total F hg U) :
    Function.Surjective (mfderiv 𝓘(ℝ,TotalModel g (n+r)) 𝓘(ℝ,BaseModel g (n+r))
      (proj F hg U) x) ↔
      left (totalChange hg r) U x ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) :=
  dmap_surj (totalChange hg r) U (baseChange hg r) F.hol x

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
