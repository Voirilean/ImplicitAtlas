import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRim
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPull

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
variable {J N M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ}


abbrev Ports (L : J → Finset (Fin d)) := Σ j : J, ↥(L j)
abbrev speeds (P : J → Equiv.Perm (Fin d)) (L : J → Finset (Fin d)) (k : Ports L) :=
  degreeAt (P k.1) k.2.val

variable {p : M → X} {Z : N → X} {r : ℝ} {B : J → N}
  {R : J → ℝ} {v : J → ℂ → X} {P : J → Equiv.Perm (Fin d)}
  {L : J → Finset (Fin d)} {u : J → Fin d → ℂ → M}

theorem rim_project (hr : 0 < r) (hb : buffered B r)
    (hR : ∀ j, R j ≤ 2*r)
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = Z ((window (B j)).symm z))
    (hu : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (u j))
    (k : Ports L) {z : ℂ} (hz : z ∈ collar (speeds P L k) (r/2) (R k.1)) :
    (window (B k.1)).symm (z ^ speeds P L k) ∈ openRegion B r ∧
      p (u k.1 k.2.val z) = Z ((window (B k.1)).symm (z ^ speeds P L k)) := by
  have h := (hu k.1).1 _ k.2.property z hz.2.1.le hz.2.2
  exact ⟨(outside_window hb (by linarith) k.1 (hz.2.2.le.trans (hR _))).mpr hz.2.1,
    h.2.trans (hv k.1 _ hz.2.1 hz.2.2)⟩

theorem rim_disjoint (hr : 0 < r) (hb : buffered B r)
    (hR : ∀ j, R j ≤ 2*r) (hi : InjOn Z (openRegion B r))
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = Z ((window (B j)).symm z))
    (hu : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (u j)) :
    Pairwise (fun k l : Ports L =>
      Disjoint (u k.1 k.2.val '' collar (speeds P L k) (r/2) (R k.1))
        (u l.1 l.2.val '' collar (speeds P L l) (r/2) (R l.1))) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ hne
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  obtain ⟨hz₁,hz₂⟩ := rim_project hr hb hR hv hu ⟨j,a⟩ hz
  obtain ⟨hw₁,hw₂⟩ := rim_project hr hb hR hv hu ⟨k,b⟩ hw
  have ht := hi hw₁ hz₁ (hw₂.symm.trans ((congrArg p he).trans hz₂))
  have hkj : k = j := (window_eq hb (hw.2.2.le.trans (hR k)) (hz.2.2.le.trans (hR j)) ht).1
  subst k
  have hab : a.val ≠ b.val := fun h => hne (congrArg (Sigma.mk j) (Subtype.ext h))
  exact disjoint_left.mp ((hu j).2.2.2.1 _ a.property _ b.property hab)
    ⟨z,hz,rfl⟩ ⟨w,hw,he⟩

theorem rim_fill (hr : 0 < r)
    (hR : ∀ j, r ≤ R j)
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = Z ((window (B j)).symm z))
    (hu : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (u j))
    {x : M} (hx : x ∈ exterior B r Z p) (hn : x ∉ nucleus B r Z p) :
    ∃ (k : Ports L) (z : ℂ), z ∈ collar (speeds P L k) (r/2) (R k.1) ∧
      ‖z ^ speeds P L k‖ ≤ 3*r/4 ∧ u k.1 k.2.val z = x := by
  obtain ⟨j,w,ha,hs,he⟩ := exterior_gap hx hn
  have hw := hs.trans_le (show 3*r/4 ≤ R j by linarith [hR j])
  obtain ⟨l,hl,z,hz,hx'⟩ :=
    (hu j).2.2.2.2 w ha hw x (he.trans (hv j w ha hw).symm)
  refine ⟨⟨j,⟨l,hl⟩⟩,z,(collar_mem (degreeAt_pos _ _) (by positivity)).mpr ?_,?_,hx'⟩
  · rw [hz]
    exact ⟨ha,hw⟩
  change ‖z ^ degreeAt (P j) l‖ ≤ 3*r/4
  rw [hz]
  exact hs.le

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
