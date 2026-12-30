import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AxisAgreement

/-! The analytic maps satisfy the smooth overlap equations and fix each marked origin. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : BaseModel g n → ℕ → Sol D} {C : ℝ} (r : ℝ)

theorem agrees.smooth (h : controlled D x C) (j : Fin D.m)
    {z : ℂ} {f : ℂ × BaseModel g n → ℂ}
    (ha : AnalyticAt ℂ f (z,0)) (hz : f (z,0) ∈ ball (0 : ℂ) D.r) :
    agrees (fun p => chart D x j (pull r f p,p.2))
      (fun v m p => Majorant.disc D (x v) m j (alongLine r f v m p,p.2)) z (f (z,0)) := by
  have hu := agrees.pulledField r ha (controlled.w D h j) hz
  have hh := ((agrees.pullback r ha).pair hu).comp (g := fun p => p.1 - p.2)
    (analyticAt_fst.sub analyticAt_snd)
  simp only [sub_zero] at hh
  exact hh

def corrected (x : BaseModel g n → ℕ → Sol D) (T : F.T → ℂ) (i : Fin D.m)
    (p : ℂ × BaseModel g n) := target D T i (chart D x i p,origin D x p.2)

theorem agrees.transition (h : controlled D x C) {z : ℂ} {T : F.T → ℂ} {i : Fin D.m}
    (hz : z ∈ ball (0 : ℂ) D.r) (ht : AnalyticAt ℂ (target D T i) (z,0)) :
    agrees (corrected D x T i)
      (fun v m p => target D T i (Majorant.disc D (x v) m i p,Majorant.base D (x v) m p.2))
      z (target D T i (z,0)) :=
  ((agrees.disc D h i hz).pair (agrees.base D h)).comp ht

set_option maxHeartbeats 850000 in
theorem smooth_germ (hj : joint D P φ X Y) (h : controlled D x C)
    (hf : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v))
    (i j : Fin D.m) {z : ℂ} (hz : z ∈ D.Ov i j) :
    ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
      corrected D x (D.φ j) i p = chart D x j (pull r (φ j ∘ P i) p,p.2) := by
  apply agrees.eq_on (u := fun v m p =>
    target D (D.φ j) i (Majorant.disc D (x v) m i p,base D (x v) m p.2))
    (w := fun v m p => Majorant.disc D (x v) m j (alongLine r (φ j ∘ P i) v m p,p.2))
    (D.isOpen_Ov i j) hz
  · intro w hw
    obtain ⟨ha,he⟩ := hj.1 i j w hw
    exact ⟨_,_,agrees.transition D h hw.1 (analyticAt_shift (D.Φ_analytic hw)),
      agrees.smooth D r h j ha (by rw [Function.comp_apply,he];exact (D.Ov_spec hw).2.1)⟩
  exact fun w hw v _ m => ((hf v m).1.2.1.1 i j w hw).2

theorem mark_zero (h : controlled D x C) (i : Fin D.m)
    (hm : ∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) (v : BaseModel g n) :
    chart D x i (0,v) = 0 := by
  simp [chart,sumField,fun k => (h.2.1 v k).1.2 i hm]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
