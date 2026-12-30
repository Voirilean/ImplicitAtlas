import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPorts
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCollarPoint
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverGrid

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N J F K : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  {d : ℕ} {r : ℝ} {B : J → N} {R : J → ℝ}
  {P : J → Equiv.Perm (Fin d)} {L : J → Finset (Fin d)}

def shade (B : J → N) (r : ℝ) := outside B (5*r/8)
def arcBase (B : J → N) (P : J → Equiv.Perm (Fin d)) (L : J → Finset (Fin d))
    (k : Ports L) (z : ℂ) := (window (B k.1)).symm (z ^ speeds P L k)

theorem speed_pos (k : Ports L) : 0 < speeds P L k := degreeAt_pos _ _

theorem shade_grid [T2Space N] [CompactSpace N] [Finite J]
    (hr : 0 < r) (hb : buffered B r) :
    ∃ (t : Finset N) (V W : ↥t → Set N) (s : Finset N),
      shade B r ⊆ ⋃ j, V j ∧ (∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ IsOpen (W j) ∧
        W j ⊆ openRegion B r ∧ radial (W j)) ∧
      (∀ j k, samples (V j ∩ V k) (W j ∩ W k) s) := by
  have hs : shade B r ⊆ central B (5*r/8) := by
    intro x hx hy
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact hx (mem_iUnion.mpr ⟨j,z,Metric.ball_subset_closedBall hz,rfl⟩)
  obtain ⟨t,V,W,s,hv,hW,h⟩ := finite_grid
    (central_compact hb (show 5*r/8 ≤ 2*r by linarith))
    (outside_open hb (show r/2 ≤ 2*r by linarith)) (central_sub _ (by linarith))
  exact ⟨t,V,W,s,hs.trans hv,hW,h⟩

theorem shade_sub (hr : 0 < r) : shade B r ⊆ openRegion B r := by
  intro x hx hy
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact hx (mem_iUnion.mpr ⟨j,z,Metric.closedBall_subset_closedBall
    (show r/2 ≤ 5*r/8 by linarith) hz,rfl⟩)

theorem shade_core (hr : 0 < r) : closedRegion B r ⊆ shade B r :=
  central_sub _ (by linarith)

theorem arc_shade (hr : 0 < r) (hb : buffered B r) (hR : ∀ j, R j ≤ 2*r)
    (k : Ports L) {z : ℂ} (hz : z ∈ collar (speeds P L k) (r/2) (R k.1)) :
    arcBase B P L k z ∈ shade B r ↔ z ∈ collar (speeds P L k) (5*r/8) (R k.1) := by
  rw [shade,arcBase,outside_window hb (by linarith) _ (hz.2.2.le.trans (hR _)),
    collar_mem (speed_pos _) (by positivity)]
  exact ⟨fun h => ⟨h,hz.2.2⟩,And.left⟩

theorem strip_sub {e : ℕ} {R : ℝ} (hr : 0 < r) :
    collar e (5*r/8) R ⊆ collar e (r/2) R :=
  fun _ hz => ⟨hz.1,(show r/2 ≤ 5*r/8 by linarith).trans_lt hz.2.1,hz.2.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
