import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPlaceMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExpandChart

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {T : Type} [TopologicalSpace T]
    (g : LiftedSite C D → PartialHomeomorph ℂ T)
variable (hs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))

variable [ChartedSpace ℂ T] (hg : ∀ k, chartAt ℂ (g k 0) = (g k).symm)

abbrev Shift (d : ℕ) := Fin C.m × Fin d

variable {l : ℕ} (u : Fin l → T)

def pin : Shift C d ⊕ Fin l → T :=
  Sum.elim (fun j => g (schifferIndex C D j) 0) u

def patch (x : T) := (chartAt ℂ x).symm '' Metric.closedBall (chartAt ℂ x x) C.ρ

include hs hg in
theorem cap_origin (k : LiftedSite C D) :
    chartAt ℂ (g k 0) (g k 0) = 0 := by
  rw [hg]
  exact (g k).left_inv (origin_in_source C g hs k)

include hs hg in
theorem pin_region (j : Shift C d) :
    patch C (pin C g u (.inl j)) = island C g (schifferIndex C D j) := by
  let k := schifferIndex C D j
  change patch C (g k 0) = _
  rw [patch,cap_origin C g hs hg,hg,shift_island]
  rfl

include hs hg in
theorem pin_target (j : Shift C d) :
    Metric.closedBall 0 C.ρ ⊆ (chartAt ℂ (g (schifferIndex C D j) 0)).target := by
  rw [hg]
  change Metric.closedBall _ _ ⊆ (g (schifferIndex C D j)).source
  rw [hs,shift_degree]
  intro z hz
  change z ^ 1 ∈ Metric.ball (0 : ℂ) (2*C.ρ)
  rw [pow_one]
  exact Metric.closedBall_subset_ball (show C.ρ < 2*C.ρ by linarith [C.H.pos]) hz

variable {m : ℕ} (q : Fin (n+m) → T)
    (hu : ∀ j, chartAt ℂ (u j) (u j) = 0)
    (ht : ∀ j, Metric.closedBall 0 C.ρ ⊆ (chartAt ℂ (u j)).target)
    (hv : ∀ j, (chartAt ℂ (u j)).symm '' Metric.closedBall 0 C.ρ ⊆ reserve C g \ range q)
    (hw : Pairwise (fun j k => Disjoint ((chartAt ℂ (u j)).symm '' Metric.closedBall 0 C.ρ)
        ((chartAt ℂ (u k)).symm '' Metric.closedBall 0 C.ρ)))

include hs hg hu ht in
theorem pin_sub (j : Shift C d ⊕ Fin l) :
    Metric.closedBall (chartAt ℂ (pin C g u j) (pin C g u j)) C.ρ ⊆
      (chartAt ℂ (pin C g u j)).target := by
  rcases j with j|j
  · simp only [pin,Sum.elim_inl,cap_origin C g hs hg]
    exact pin_target C g hs hg _
  simp only [pin,Sum.elim_inr,hu]
  exact ht _

include hs hd hg hu hv hw in
theorem pin_disjoint : Pairwise (fun j k => Disjoint (patch C (pin C g u j)) (patch C (pin C g u k))) := by
  have hmix : ∀ j k, Disjoint (patch C (pin C g u (.inl j))) (patch C (pin C g u (.inr k))) := by
    intro j k
    rw [pin_region C g hs hg]
    change Disjoint _ (patch C (u k))
    rw [patch,hu]
    exact disjoint_left.mpr fun _ h h' => not_reserved C g _ h (hv k h').1
  rintro (j|j) (k|k) h
  · rw [pin_region C g hs hg,pin_region C g hs hg]
    apply disjoint_left.mpr
    intro a ha hb
    exact h (congrArg Sum.inl ((shift_injective C D) (island_unique C g hs hd ha hb)))
  · exact hmix j k
  · exact (hmix k j).symm
  change Disjoint (patch C (u j)) (patch C (u k))
  rw [patch,patch,hu,hu]
  exact hw fun he => h (congrArg Sum.inr he)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
