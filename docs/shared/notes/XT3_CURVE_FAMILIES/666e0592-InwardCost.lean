import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AxisBound
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ParameterBound

/-! A single majorant, uniform in all directions, for the norm of
the actual linear data that occur at every step of the iteration. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : I → BaseModel g n → ℕ → Sol (outer D)}

set_option maxHeartbeats 1800000 in
theorem inward_cost (hj : joint (outer (outer D)) P φ X Y)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family (outer D) P φ X Y σ δ x) (hb : budget l δ N β)
    (h : restricted (outer D) l N β x) :
    cost l δ N (fun i k B => ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
      inward_bound D (rhs (outer D) P φ X Y σ δ x i k v) B) := by
  let z := rhs (outer D) P φ X Y σ δ x
  have hτ : cost l δ N (fun i k B => ∀ j, ∀ v ∈ closedBall (0 : (BaseModel g n)) 1, ‖(z i k v).s j‖ ≤ B) := by
    apply cost.all
    intro j
    exact parameter_bound (outer D) P φ X Y σ j (hσ j) (h0 j) hδ hn hx hb h
  have hg : cost l δ N (fun i k B => ∀ a j, ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
      ∀ w ∈ (outer D).Ov a j, D.G a j w ∈ ball (0 : ℂ) D.r → ‖(z i k v).θ a j w‖ ≤ B) := by
    apply cost.all
    intro a
    apply cost.all
    intro j
    let U := {w ∈ (outer D).Ov a j | D.G a j w ∈ ball (0 : ℂ) D.r}
    have hc := smooth_bound (outer D) P φ X Y σ a j U (fun _ hw => hw.1) (r_lt D)
      (fun _ hw => (mem_ball_zero_iff.mp hw.2).le) hj hδ hn hx hb h
    exact hc.imp (Eventually.of_forall fun _ _ _ _ _ hh v hv w hw he => hh (w,v) ⟨⟨hw,he⟩,hv⟩)
  have hx' : cost l δ N (fun i k B => ∀ a j, ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
      ∀ w ∈ (outer D).Ax a j, (w ∈ ball (0 : ℂ) D.r ∨ D.Xb a j w ∈ ball (0 : ℂ) D.δr) →
        ‖(z i k v).θx a j w‖ ≤ B) := by
    apply cost.all
    intro a
    apply cost.all
    intro j
    let U := {w ∈ (outer D).Ax a j | w ∈ ball (0 : ℂ) D.r}
    let V := {w ∈ (outer D).Ax a j | D.Xb a j w ∈ ball (0 : ℂ) D.δr}
    have hu := x_bound (outer D) P φ X Y σ a j U (fun _ hw => hw.1)
      (Or.inl ⟨D.r,r_lt D,fun _ hw => (mem_ball_zero_iff.mp hw.2).le⟩) hj hδ hn hx hb h
    have hv := x_bound (outer D) P φ X Y σ a j V (fun _ hw => hw.1)
      (Or.inr ⟨D.δr,d_lt D,fun _ hw => (mem_ball_zero_iff.mp hw.2).le⟩) hj hδ hn hx hb h
    apply (hu.both hv).imp
    refine Eventually.of_forall fun _ _ _ _ _ hh v hv w hw he => ?_
    rcases he with h₁|h₂
    · exact hh.1 (w,v) ⟨⟨hw,h₁⟩,hv⟩
    exact hh.2 (w,v) ⟨⟨hw,h₂⟩,hv⟩
  have hy' : cost l δ N (fun i k B => ∀ a j, ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
      ∀ w ∈ (outer D).Ay a j, (w ∈ ball (0 : ℂ) D.r ∨ D.Yb a j w ∈ ball (0 : ℂ) D.δr) →
        ‖(z i k v).θy a j w‖ ≤ B) := by
    apply cost.all
    intro a
    apply cost.all
    intro j
    let U := {w ∈ (outer D).Ay a j | w ∈ ball (0 : ℂ) D.r}
    let V := {w ∈ (outer D).Ay a j | D.Yb a j w ∈ ball (0 : ℂ) D.δr}
    have hu := y_bound (outer D) P φ X Y σ a j U (fun _ hw => hw.1)
      (Or.inl ⟨D.r,r_lt D,fun _ hw => (mem_ball_zero_iff.mp hw.2).le⟩) hj hδ hn hx hb h
    have hv := y_bound (outer D) P φ X Y σ a j V (fun _ hw => hw.1)
      (Or.inr ⟨D.δr,d_lt D,fun _ hw => (mem_ball_zero_iff.mp hw.2).le⟩) hj hδ hn hx hb h
    apply (hu.both hv).imp
    refine Eventually.of_forall fun _ _ _ _ _ hh v hv w hw he => ?_
    rcases he with h₁|h₂
    · exact hh.1 (w,v) ⟨⟨hw,h₁⟩,hv⟩
    exact hh.2 (w,v) ⟨⟨hw,h₂⟩,hv⟩
  apply (hg.both (hx'.both (hy'.both hτ))).imp
  refine Eventually.of_forall fun _ _ _ _ _ hh v hv => ?_
  exact ⟨fun a j => hh.1 a j v hv,fun a j => hh.2.1 a j v hv,
    fun a j => hh.2.2.1 a j v hv,fun j => hh.2.2.2 j v hv⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
