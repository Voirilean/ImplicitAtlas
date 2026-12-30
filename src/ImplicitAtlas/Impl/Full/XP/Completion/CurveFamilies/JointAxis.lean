import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointOverlap

/-! The full rational unit transformations satisfy both analytic branch overlap equations. -/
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

set_option maxHeartbeats 1100000 in
theorem left_germ (hj : joint D P φ X Y) (h : controlled D x C)
    (hf : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v))
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ D.Ax i j) :
    ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
      corrected D x (D.X j) i p =
        action (first D x j) (second D x j) (pull r (X j ∘ P i) p) (pull r (Y j ∘ P i) p) p.2 := by
  apply agrees.eq_on (u := fun v m p =>
    target D (D.X j) i (Majorant.disc D (x v) m i p,base D (x v) m p.2))
    (w := fun v m p => readAxis D X Y (Majorant.left D (x v) m) (Majorant.right D (x v) m)
      j (along D P r v i p) p.2) (D.isOpen_Ax i j) hz
  · intro w hw
    have hd := D.Ax_sub _ _ hw
    obtain ⟨hX,hx,hY,hy⟩ := hj.2 i j w hd
    refine ⟨_,X j (P i (w,0)),agrees.transition D h hw.1 (analyticAt_shift (Ξx_analytic D hd)),?_⟩
    exact agrees.axis r (a := fun v k => (x v k).u j) (b' := fun v k => (x v k).uy j)
      (controlled.l D h j) (controlled.rightAxis D h j) hX hY D.hδr
      (by rw [Function.comp_apply,hx]; exact mem_ball_zero_iff.mpr (D.work_bound hd.2).1)
      (by rw [Function.comp_apply,hy]; exact mem_ball_zero_iff.mpr (D.work_bound hd.2).2)
  exact fun w hw v _ m => ((hf v m).1.2.1.2.1 i j w hw).2

set_option maxHeartbeats 1100000 in
theorem right_germ (hj : joint D P φ X Y) (h : controlled D x C)
    (hf : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v))
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ D.Ay i j) :
    ∀ᶠ p in 𝓝 (z,(0 : BaseModel g n)),
      corrected D x (D.Y j) i p =
        action (second D x j) (first D x j) (pull r (Y j ∘ P i) p) (pull r (X j ∘ P i) p) p.2 := by
  apply agrees.eq_on (u := fun v m p =>
    target D (D.Y j) i (Majorant.disc D (x v) m i p,base D (x v) m p.2))
    (w := fun v m p => readAxis D Y X (Majorant.right D (x v) m) (Majorant.left D (x v) m)
      j (along D P r v i p) p.2) (D.isOpen_Ay i j) hz
  · intro w hw
    have hd := D.Ay_sub _ _ hw
    obtain ⟨hX,hx,hY,hy⟩ := hj.2 i j w hd
    refine ⟨_,Y j (P i (w,0)),agrees.transition D h hw.1 (analyticAt_shift (Ξy_analytic D hd)),?_⟩
    exact agrees.axis r (a := fun v k => (x v k).uy j) (b' := fun v k => (x v k).u j)
      (controlled.rightAxis D h j) (controlled.l D h j) hY hX D.hδr
      (by rw [Function.comp_apply,hy]; exact mem_ball_zero_iff.mpr (D.work_bound hd.2).2)
      (by rw [Function.comp_apply,hx]; exact mem_ball_zero_iff.mpr (D.work_bound hd.2).1)
  exact fun w hw v _ m => ((hf v m).1.2.1.2.2 i j w hw).2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
