import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRound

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
variable {N J : Type} [TopologicalSpace N] [ChartedSpace ℂ N] 

open Metric

def closedWindow (x : N) (s : ℝ) := (window x).symm '' closedBall 0 s
def openWindow (x : N) (s : ℝ) := (window x).symm '' ball 0 s

def outside (P : J → N) (s : ℝ) : Set N := (⋃ j, closedWindow (P j) s)ᶜ
def central (P : J → N) (s : ℝ) : Set N := (⋃ j, openWindow (P j) s)ᶜ

variable {P : J → N} {r a s : ℝ}

theorem outside_open [Finite J] [T2Space N] (hb : buffered P r) (ha : a ≤ 2*r) :
    IsOpen (outside P a) := by
  refine (IsCompact.isClosed (isCompact_iUnion fun j => ?_)).isOpen_compl
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((window (P j)).continuousOn_symm.mono ((closedBall_subset_closedBall ha).trans (hb.1 j)))

theorem central_compact [CompactSpace N] (hb : buffered P r) (hs : s ≤ 2*r) :
    IsCompact (central P s) := by
  apply IsClosed.isCompact
  apply IsOpen.isClosed_compl
  refine isOpen_iUnion fun j => (window (P j)).symm.isOpen_image_of_subset_source isOpen_ball ?_
  exact ball_subset_closedBall.trans ((closedBall_subset_closedBall hs).trans (hb.1 j))

theorem central_sub (P : J → N) (h : a < s) : central P s ⊆ outside P a := by
  intro x hx hy
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact hx (mem_iUnion.mpr ⟨j,z,closedBall_subset_ball h hz,rfl⟩)

theorem window_eq (hb : buffered P r) {j k : J} {z w : ℂ} (hz : ‖z‖ ≤ 2*r)
    (hw : ‖w‖ ≤ 2*r) (he : (window (P j)).symm z = (window (P k)).symm w) :
    j = k ∧ z = w := by
  have hz' := mem_closedBall_zero_iff.mpr hz
  have hw' := mem_closedBall_zero_iff.mpr hw
  have hj : j = k := by
    by_contra h
    exact disjoint_left.mp (hb.2 h) ⟨z,hz',rfl⟩ ⟨w,hw',he.symm⟩
  subst k
  exact ⟨rfl,(window (P j)).symm.injOn (hb.1 j hz') (hb.1 j hw') he⟩

theorem outside_window (hb : buffered P r) (ha : a ≤ 2*r) (j : J)
    {z : ℂ} (hz : ‖z‖ ≤ 2*r) :
    (window (P j)).symm z ∈ outside P a ↔ a < ‖z‖ := by
  constructor
  · intro hx
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨j,z,mem_closedBall_zero_iff.mpr h,rfl⟩)
  intro h hx
  obtain ⟨k,w,hw,he⟩ := mem_iUnion.mp hx
  have hw' := mem_closedBall_zero_iff.mp hw
  have hz' := (window_eq hb (hw'.trans ha) hz he).2
  exact (not_lt_of_ge hw') (hz'.symm ▸ h)

theorem outsiders (P : J → N)
    {x : N} (hx : x ∈ outside P a) (hc : x ∉ central P s) :
    ∃ j z, a < ‖z‖ ∧ ‖z‖ < s ∧ (window (P j)).symm z = x := by
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp (not_not.mp hc)
  have h := mem_ball_zero_iff.mp hz
  have hl : a < ‖z‖ := by
    by_contra! hn
    exact hx (mem_iUnion.mpr ⟨j,z,mem_closedBall_zero_iff.mpr hn,rfl⟩)
  exact ⟨j,z,hl,h,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
