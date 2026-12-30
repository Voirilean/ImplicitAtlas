import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LineFields
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothingCost
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InverseDrift

/-! The weighted sum of the smoothing coefficients is uniformly
quadratic in the common scale of all the line restrictions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Smoothing
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × (BaseModel g n) → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → (BaseModel g n) → ℂ)
    {x : I → (BaseModel g n) → ℕ → Sol D}

set_option maxHeartbeats 800000 in
theorem parameter_bound (j : Fin D.δ) (hσ : AnalyticAt ℂ (σ j) 0) (h0 : σ j 0 = 0)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family D P φ X Y σ δ x) (hb : budget l δ N β) (h : restricted D l N β x) :
    cost l δ N (fun i k B => ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
      ‖(rhs D P φ X Y σ δ x i k v).s j‖ ≤ B) := by
  have hv : ∀ v ∈ closedBall (0 : (BaseModel g n)) 1, ‖id v‖ ≤ 1 := fun _ h => mem_closedBall_zero_iff.mp h
  obtain ⟨hu,hw⟩ := on_axes D h hv j
  have hc := cross_estimate (drift_base hσ h0 hδ hv) hb hδ hn D.hδr hu hw
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j
  have ha : AnalyticAt ℂ (fun a => centred D a j) 0 :=
    (L.analyticAt _).comp (f := centred D) (hol D).analyticAt
  have ha0 : centred D 0 j = 0 := by rw [centred_zero];rfl
  apply smoothing_cost ha ha0 hb hδ (on_base D h hv) hc
  refine Eventually.of_forall fun i v _ => ?_
  have hf := (hx i v (N i)).1.1
  refine ⟨?_,(hx i v (N i)).1.2.2 j,?_,?_⟩
  · have hA := (hf.2.2.2.1 j 0 (mem_ball_self D.hδr)).1
    have hB := (hf.2.2.2.2 j 0 (mem_ball_self D.hδr)).1
    have hσ' : AnalyticAt ℂ (σ j) (line (δ i) v 0) := by simpa [line] using hσ
    have ha' : AnalyticAt ℂ (fun a => centred D a j) (base D (x i v) (N i) 0) := by
      rw [hf.2.1];exact ha
    exact (ha'.comp (f := base D (x i v) (N i)) hf.1).sub
      ((hσ'.comp (f := line (δ i) v) (line_an _ _ _)).mul
        ((analyticAt_const.sub (hA.comp (analyticAt_const.prod analyticAt_id))).mul
          (analyticAt_const.sub (hB.comp (analyticAt_const.prod analyticAt_id)))))
  · unfold rhs datum data cochain
    rw [neg_neg]
    rfl
  intro k _
  have hp := L.hasFDerivAt.comp (0 : (BaseModel g n)) ((hol D).differentiableAt le_top).hasFDerivAt
  exact (congrArg (fun H : (BaseModel g n) →L[ℂ] ℂ => H (x i v k).v) hp.fderiv).trans
    ((Transport.centred_deriv D (x i v k).v j).trans ((hx i v k).2.2.2.2.2 j))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
