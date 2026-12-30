import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCfg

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

def window (x : N) : PartialHomeomorph N ℂ :=
  (chartAt ℂ x).transHomeomorph (Homeomorph.addRight (-(chartAt ℂ x x)))

theorem window_val (x y : N) : window x y = chartAt ℂ x y - chartAt ℂ x x :=
  (sub_eq_add_neg _ _).symm

theorem window_inv (x : N) (z : ℂ) :
    (window x).symm z = (chartAt ℂ x).symm (z + chartAt ℂ x x) := by
  show (chartAt ℂ x).symm (z + -(-(chartAt ℂ x x))) = _
  rw [neg_neg]

theorem window_self (x : N) : (window x).symm 0 = x := by
  rw [window_inv,zero_add,(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

def buffered (p : J → N) (r : ℝ) : Prop :=
  (∀ j, closedBall 0 (2*r) ⊆ (window (p j)).target) ∧
  Pairwise (fun j k => Disjoint ((window (p j)).symm '' closedBall 0 (2*r))
    ((window (p k)).symm '' closedBall 0 (2*r)))

theorem window_translate (x : N) {r : ℝ} :
    (window x).symm '' closedBall 0 r =
      (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z + chartAt ℂ x x,?_,(window_inv x z).symm⟩
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
  rintro ⟨z,hz,rfl⟩
  refine ⟨z - chartAt ℂ x x,?_,?_⟩
  · simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
  rw [window_inv,sub_add_cancel]

theorem window_target (x : N) {r : ℝ} :
    closedBall 0 r ⊆ (window x).target ↔
    closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target := by
  have h : ∀ z, z ∈ (window x).target ↔ z + chartAt ℂ x x ∈ (chartAt ℂ x).target := by
    intro z
    show z + -(-(chartAt ℂ x x)) ∈ (chartAt ℂ x).target ↔ _
    rw [neg_neg]
  constructor
  · intro hs z hz
    have h' : z - chartAt ℂ x x ∈ closedBall 0 r := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
    simpa only [sub_add_cancel] using (h _).mp (hs h')
  intro hs z hz
  apply (h _).mpr
  apply hs
  simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz

theorem round_radius [T2Space N] [Finite J] (p : J → N) (hi : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ buffered p r := by
  classical
  let e := Finite.equivFin J
  obtain ⟨S,hp,_⟩ := exists_setup (p ∘ e.symm) (hi.comp e.symm.injective)
    ∅ finite_empty (fun _ h => h)
  let r := min (S.ρ / 2) (1/2)
  have hr : 2*r ≤ S.ρ := by linarith [show r ≤ S.ρ / 2 from min_le_left _ _]
  have he : ∀ j, S.p (e j) = p j := by simp [hp]
  refine ⟨r,lt_min (half_pos S.pos) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_,?_⟩
  · intro j
    rw [← he j,window_target]
    exact (closedBall_subset_closedBall hr).trans (S.sub _)
  intro j k hjk
  rw [← he j,← he k,window_translate,window_translate]
  exact (S.disj _ _ (e.injective.ne hjk)).mono
    (image_mono (closedBall_subset_closedBall hr)) (image_mono (closedBall_subset_closedBall hr))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
