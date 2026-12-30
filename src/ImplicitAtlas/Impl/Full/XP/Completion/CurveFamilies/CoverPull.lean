import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverOutside

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {N J M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace M] [TopologicalSpace X] {P : J → N} {r : ℝ}
    {Z : N → X} {p : M → X}

def openRegion (P : J → N) (r : ℝ) := outside P (r/2)
def closedRegion (P : J → N) (r : ℝ) := central P (3*r/4)

def exterior (P : J → N) (r : ℝ) (Z : N → X) (p : M → X) := p ⁻¹' (Z '' openRegion P r)
def nucleus (P : J → N) (r : ℝ) (Z : N → X) (p : M → X) := p ⁻¹' (Z '' closedRegion P r)

theorem closed_open (hr : 0 < r) : closedRegion P r ⊆ openRegion P r :=
  central_sub _ (by linarith)

omit [TopologicalSpace M] [TopologicalSpace X] in
theorem nucleus_sub (hr : 0 < r) : nucleus P r Z p ⊆ exterior P r Z p :=
  preimage_mono (image_mono (closed_open hr))

theorem nucleus_compact [CompactSpace N] [CompactSpace M] [T2Space X]
    (hb : buffered P r) (hr : 0 < r) (hp : Continuous p)
    (hz : ContinuousOn Z (openRegion P r)) : IsCompact (nucleus P r Z p) :=
  (((central_compact hb (show 3*r/4 ≤ 2*r by linarith)).image_of_continuousOn
    (hz.mono (closed_open hr))).isClosed.preimage hp).isCompact

omit [TopologicalSpace M] [TopologicalSpace X] in
theorem exterior_nonempty [Nonempty N] (hb : buffered P r) (hr : 0 < r)
    (hp : Function.Surjective p) (Z : N → X) : (exterior P r Z p).Nonempty := by
  have h : (openRegion P r).Nonempty := by
    cases isEmpty_or_nonempty J with
    | inl he =>
      obtain ⟨x⟩ := (inferInstance : Nonempty N)
      exact ⟨x,fun hx => isEmptyElim (mem_iUnion.mp hx).choose⟩
    | inr he =>
      obtain ⟨j⟩ := he
      have hn : ‖(r : ℂ)‖ = r := Complex.norm_real _ |>.trans (Real.norm_of_nonneg hr.le)
      exact ⟨_,(outside_window hb (by linarith) j (z := (r : ℂ)) (by linarith)).mpr
        (by linarith)⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := hp (Z x)
  exact ⟨y,x,hx,hy.symm⟩

omit [TopologicalSpace M] [TopologicalSpace X] in
theorem exterior_gap {x : M} (hx : x ∈ exterior P r Z p) (hn : x ∉ nucleus P r Z p) :
    ∃ j z, r/2 < ‖z‖ ∧ ‖z‖ < 3*r/4 ∧ p x = Z ((window (P j)).symm z) := by
  obtain ⟨y,hy,he⟩ := hx
  have hh : y ∉ closedRegion P r := fun h => hn ⟨y,h,he⟩
  obtain ⟨j,z,hz,hw,rfl⟩ := outsiders _ hy hh
  exact ⟨j,z,hz,hw,he.symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
