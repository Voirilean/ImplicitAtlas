import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchGerm

/-! Adding a homogeneous term to a pair of analytic node cochains.
The derivative of the corrected chart on the axis only sees its own
branch, although the formula off the axis uses both fields. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open BranchUnit

def axis (r : ℝ) (A : ℂ × ℂ → ℂ) : Prop :=
  ∀ x ∈ ball (0 : ℂ) r, AnalyticAt ℂ A (x,0) ∧ A (x,0) = 0

def insertField (A : ℂ × ℂ → ℂ) (u : ℂ → ℂ) (d : ℕ) (p : ℂ × ℂ) :=
  A p + p.2^d * dslope u 0 p.1

def liftAxis (A B : ℂ × ℂ → ℂ) (u v : ℂ → ℂ) (x y t s : ℂ) :=
  X (fun z => A (z,t) + s * dslope u 0 z)
    (fun z => B (z,t) + s * dslope v 0 z) x y

variable {r : ℝ} {A B : ℂ × ℂ → ℂ} {u v : ℂ → ℂ} {d : ℕ}

theorem insert_axis (hr : 0 < r) (ha : axis r A) (hu : DifferentiableOn ℂ u (ball 0 r))
    (hd : 0 < d) : axis r (insertField A u d) := by
  intro x hx
  exact ⟨(ha x hx).1.add ((analyticAt_snd.pow d).mul
    ((slope_analytic hr hu x hx).comp (f := Prod.fst) analyticAt_fst)),
    by simp [insertField,(ha x hx).2,zero_pow hd.ne']⟩

theorem lift_deriv (hr : 0 < r) (ha : axis r A) (hb : axis r B)
    (hu : u 0 = 0) (v : ℂ → ℂ) {x : ℂ} (hx : x ∈ ball (0 : ℂ) r) :
    HasDerivAt (fun s => liftAxis A B u v x 0 0 s) (-u x) 0 := by
  refine (in_family u v hu x).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro s
  simp only [liftAxis,X,(ha x hx).2,(hb 0 (mem_ball_self hr)).2,zero_add]

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {p : W} {x y t s : W → ℂ}

theorem lift_analytic (hr : 0 < r) (ha : axis r A) (hb : axis r B)
    (hu : DifferentiableOn ℂ u (ball 0 r)) (hv : DifferentiableOn ℂ v (ball 0 r))
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) (ht : AnalyticAt ℂ t p)
    (hs : AnalyticAt ℂ s p) (hx0 : x p ∈ ball (0 : ℂ) r)
    (hy0 : y p ∈ ball (0 : ℂ) r) (ht0 : t p = 0) (hs0 : s p = 0) :
    AnalyticAt ℂ (fun w => liftAxis A B u v (x w) (y w) (t w) (s w)) p := by
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  have hA : AnalyticAt ℂ A (x p,t p) := by rw [ht0]; exact (ha _ hx0).1
  have hB : AnalyticAt ℂ B (y p,t p) := by rw [ht0]; exact (hb _ hy0).1
  have hB' : AnalyticAt ℂ B (0,t p) := by rw [ht0]; exact (hb _ h0).1
  have ha' := (hA.comp (f := fun w => (x w,t w)) (hx.prod ht)).add
    (hs.mul ((slope_analytic hr hu _ hx0).comp (f := x) hx))
  have hb' := (hB.comp (f := fun w => (y w,t w)) (hy.prod ht)).add
    (hs.mul ((slope_analytic hr hv _ hy0).comp (f := y) hy))
  have hb0 := (hB'.comp (f := fun w => (0,t w)) (analyticAt_const.prod ht)).add
    (hs.mul (show AnalyticAt ℂ (fun _ : W => dslope v 0 0) p from analyticAt_const))
  refine hx.mul (((analyticAt_const.sub ha').mul (analyticAt_const.sub hb0)).div
    (analyticAt_const.sub hb') ?_)
  simp [ht0,hs0,(hb _ hy0).2]

end
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
