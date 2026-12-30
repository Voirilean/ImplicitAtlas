import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapRecord
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExtend

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
  {D : Decoration C d} {M T : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace T] [ChartedSpace ℂ T]
  {U : Set M} {a : Site C → Fin d → ℂ → M}
  {f : PartialHomeomorph M T} {g : LiftedSite C D → PartialHomeomorph ℂ T}

theorem outer_map (h : cap_record C f g U a)
    (hs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target)) :
    ∃ L : T → M, EqOn L f.symm f.target ∧
      ∀ k z, z ∈ (g k).source → L (g k z) = tip C D a k z := by
  have hp : Pairwise (fun k l => Disjoint (g k '' (g k).source) (g l '' (g l).source)) := by
    intro k l hkl
    rw [(g k).image_source_eq_target,(g l).image_source_eq_target]
    exact hd hkl
  refine extend_map (u := fun k => g k) (D := fun k => (g k).source)
    (u' := tip C D a) (fun k => (g k).injOn) hp ?_
  intro k z hz he
  let x := f.symm (g k z)
  have hx : x ∈ U := h.1 ▸ f.map_target he
  have hm := (h.2.2.2.2.1 x hx k z ((hs k) ▸ hz)).mp (f.right_inv he)
  exact hm.2.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
