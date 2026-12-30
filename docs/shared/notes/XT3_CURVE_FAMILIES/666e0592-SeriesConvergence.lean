import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contraction

/-! Absolute convergence of the series of corrections. The same
geometric bound works for the base, discs and divided fields on
both branches, over the full open domains. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def sumSeries (u : ℕ → E) (t : ℂ) := ∑' k, t^(k+1) • u k

theorem convergence {u : ℕ → E} {r : ℝ} {t : ℂ} (hu : ∀ k, ‖u k‖ ≤ r)
    (ht : t ∈ ball (0 : ℂ) 1) :
    Summable (fun k : ℕ => ‖t^(k+1) • u k‖) ∧
    Tendsto (fun n => poly n u t) atTop (𝓝 (sumSeries u t)) := by
  have h := (summable_geometric_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp ht)).mul_right
    (‖t‖ * r)
  have hs : Summable (fun k : ℕ => ‖t^(k+1) • u k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
    intro k
    rw [norm_smul,norm_pow,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)) (by positivity)
  exact ⟨hs,hs.of_norm.hasSum.tendsto_sum_nat⟩

theorem convergent {x : BaseModel g n → ℕ → Sol D} {r : ℝ}
    (hb : bounded D x r) (ha : ∀ v k, D.Adm (x v k))
    {v : BaseModel g n} (hv : v ∈ closedBall (0 : BaseModel g n) 1)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    Summable (fun k : ℕ => ‖t^(k+1) • (x v k).v‖) ∧
    (∀ i, ∀ z ∈ ball (0 : ℂ) D.r, Summable (fun k : ℕ => ‖t^(k+1) * (x v k).w i z‖)) ∧
    (∀ j, ∀ z ∈ ball (0 : ℂ) D.δr,
      Summable (fun k : ℕ => ‖t^(k+1) * dslope ((x v k).u j) 0 z‖) ∧
      Summable (fun k : ℕ => ‖t^(k+1) * dslope ((x v k).uy j) 0 z‖)) := by
  refine ⟨(convergence (u := fun k => (x v k).v) (fun k => (hb v hv k).1) ht).1,?_,?_⟩
  · intro i z hz
    exact (convergence (u := fun k => (x v k).w i z) (fun k => (hb v hv k).2.1 i z hz) ht).1
  intro j z hz
  exact ⟨(convergence (u := fun k => dslope ((x v k).u j) 0 z) (r := r / D.δr)
    (fun k => BranchUnit.slope_bound ((ha v k).2.1 j).2 ((ha v k).2.1 j).1
      (fun w hw => ((hb v hv k).2.2 j w hw).1) hz) ht).1,
    (convergence (u := fun k => dslope ((x v k).uy j) 0 z) (r := r / D.δr)
    (fun k => BranchUnit.slope_bound ((ha v k).2.2 j).2 ((ha v k).2.2 j).1
      (fun w hw => ((hb v hv k).2.2 j w hw).2) hz) ht).1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
