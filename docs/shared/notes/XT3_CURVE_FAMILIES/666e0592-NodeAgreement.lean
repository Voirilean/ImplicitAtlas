import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ReadNode
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Rechart

/-! Uniform agreement on each overlap between a smooth disc and the controlled part of a plumbing chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)
    {a : BaseModel g n → BaseModel g n}
    {U : Fin D.m → ℂ × BaseModel g n → ℂ} {A B : Fin D.δ → ℂ × BaseModel g n → ℂ}
    {X Y : Fin D.δ → Q.T → ℂ} {τ : Fin D.δ → Q.B → ℂ}
    {φ : Fin D.m → Q.T → ℂ} {ψ : Fin D.m → ℂ → Q.B → Q.T}
    {V : Set Q.B} {W : Fin D.m → Set Q.T}
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)

    {O : Fin D.δ → Set Q.T} {N : Set Q.B} {s : ℝ}

set_option maxHeartbeats 1100000 in
theorem node_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B) 
    (hc : discs D Q c V W φ ψ) (he : matched D Q c e ψ)

    (hl : linked D Q c e O X Y)
    (hN : IsOpen N) (hcN : c ∈ N)
    (hi : Smoothing.inverseData Q N D.δrPlus O X Y τ)
    (hr : 3/4 < D.r) (hs : s < D.δr)
    (i : Fin D.m) (j : Fin D.δ) (hτ : ContinuousAt (τ j) c)
    (ho : raw Q (O j) (X j) (Y j) (τ j)) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) (3/4), ψ i z t ∈ O j →
      ‖X j (ψ i z t)‖ < s → ‖Y j (ψ i z t)‖ < s →
      reads D j (imagePoint D Q c a U i z t) (baseMap D Q c a t)
        (change Q c (X j) (Y j) (A j) (B j) (ψ i z t))
        (change Q c (Y j) (X j) (B j) (A j) (ψ i z t)) := by
  obtain ⟨Z,hz,hh⟩ := hi
  let P := fun z t => reads D j (imagePoint D Q c a U i z t) (baseMap D Q c a t)
      (action (A j) (B j) (X j (ψ i z t)) (Y j (ψ i z t)) (param Q c t))
      (action (B j) (A j) (Y j (ψ i z t)) (X j (ψ i z t)) (param Q c t))
  have heq := near_node Q c hN hcN (hs.trans D.hδr_lt) hτ ho.2.2.2.2.1 (hz j) (hh j)
    (ψ i) P (fun z hw => disc_cont D Q c hc i (D.ball_sub (closedBall_subset_ball hr hw)))
    (fun z hw hm hx hy => local_read D Q c h i j
      (linked.dom D Q c e hl he i j (closedBall_subset_ball hr hw) hm
        (hx.trans_lt hs) (hy.trans_lt hs)))
  filter_upwards [heq,hc.1.mem_nhds hc.2.1] with t ht hv z hw hm hx hy
  have hp := ((hc.2.2 i).2.2.2.2.1 z (D.ball_sub (closedBall_subset_ball hr hw)) t hv).2.1
  have hprod := ho.2.2.2.1 _ hm
  rw [hp] at hprod
  rw [change,change,hp]
  exact ht z hw hm hp hprod hx hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
