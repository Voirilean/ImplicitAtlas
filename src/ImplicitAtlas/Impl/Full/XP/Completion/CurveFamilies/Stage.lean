import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.HigherDatum
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CancelBranch

/-! Analyticity and central values on the full overlap sets,
with no uniform parameter radius assumed. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Transport Principal
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (a : ℂ → BaseModel g n) (U : Fin D.m → ℂ × ℂ → ℂ)

variable (X Y : Fin D.δ → S → ℂ) (A B : Fin D.δ → ℂ × ℂ → ℂ)

def source : Prop :=
  geometry D P φ ∧
  (∀ i j, ∀ z ∈ D.Ov i j, AnalyticAt ℂ (φ j ∘ P i) (z,0)) ∧
  (∀ i j, ∀ z ∈ D.Dom i j, AnalyticAt ℂ (X j ∘ P i) (z,0) ∧
    X j (P i (z,0)) = D.Xb i j z ∧ AnalyticAt ℂ (Y j ∘ P i) (z,0) ∧ Y j (P i (z,0)) = D.Yb i j z)

def fields : Prop :=
  AnalyticAt ℂ a 0 ∧ a 0 = 0 ∧ discs D U ∧ (∀ j, axis D.δr (A j)) ∧ (∀ j, axis D.δr (B j))

def readAxis (j : Fin D.δ) (p : S) (t : ℂ) := evalAxis (A j) (B j) (X j p) (Y j p) t

def fitted (d : ℕ) : Prop :=
  compatible D P φ a U (readAxis D X Y A B) (readAxis D Y X B A) d

theorem read_analytic {x y : ℂ × ℂ → ℂ} {r : ℝ} {A B : ℂ × ℂ → ℂ} {z : ℂ}
    (hr : 0 < r) (hA : axis r A) (hB : axis r B)
    (hx : AnalyticAt ℂ x (z,0)) (hy : AnalyticAt ℂ y (z,0))
    (hx0 : x (z,0) ∈ ball (0 : ℂ) r) (hy0 : y (z,0) ∈ ball (0 : ℂ) r) :
    AnalyticAt ℂ (fun p => evalAxis A B (x p) (y p) p.2) (z,0) := by
  have hu : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) (ball 0 r) := differentiableOn_const _
  have h := lift_analytic hr hA hB hu hu hx hy (t := Prod.snd) (s := fun _ => 0)
    analyticAt_snd analyticAt_const hx0 hy0 rfl rfl
  simpa only [evalAxis,liftAxis,zero_mul,add_zero] using h

theorem residual_an {T : F.T → ℂ} {V : S → ℂ → ℂ} {i : Fin D.m} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) D.r) (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hu : discs D U)
    (hf : AnalyticAt ℂ (target D T i) (z,0))
    (hv : AnalyticAt ℂ (fun p => V (P i p) p.2) (z,0)) :
    AnalyticAt ℂ (residual D P a U T V i) (z,0) := by
  have h : AnalyticAt ℂ (target D T i) (U i (z,0),a 0) := by rw [(hu i z hz).2,ha0];exact hf
  exact (h.comp (f := fun p => (U i p,a p.2))
    ((hu i z hz).1.prod (ha.comp (f := Prod.snd) analyticAt_snd))).sub hv

theorem holomorphic (hp : source D P φ X Y) (hf : fields D a U A B) :
    fitted D P φ a U X Y A B 0 := by
  obtain ⟨ha,ha0,hu,hA,hB⟩ := hf
  refine ⟨?_,?_,?_⟩
  · intro i j z hz
    refine ⟨residual_an D P a U hz.1 ha ha0 hu (analyticAt_shift (D.Φ_analytic hz)) ?_,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    have hi : AnalyticAt ℂ (U j) (φ j (P i (z,0)),0) := by
      rw [(hp.1 i j z hz).2.2]
      exact (hu _ _ (D.Ov_spec hz).2.1).1
    exact hi.comp (f := fun p => (φ j (P i p),p.2)) ((hp.2.1 i j z hz).prod analyticAt_snd)
  · intro i j z hz
    have h := D.Ax_sub i j hz
    obtain ⟨hx,hx0,hy,hy0⟩ := hp.2.2 i j z h
    refine ⟨residual_an D P a U hz.1 ha ha0 hu (analyticAt_shift (Ξx_analytic D h)) ?_,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    exact read_analytic D.hδr (hA j) (hB j) hx hy
      (by rw [hx0];exact mem_ball_zero_iff.mpr (D.work_bound h.2).1)
      (by rw [hy0];exact mem_ball_zero_iff.mpr (D.work_bound h.2).2)
  intro i j z hz
  have h := D.Ay_sub i j hz
  obtain ⟨hx,hx0,hy,hy0⟩ := hp.2.2 i j z h
  refine ⟨residual_an D P a U hz.1 ha ha0 hu (analyticAt_shift (Ξy_analytic D h)) ?_,
    fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  exact read_analytic D.hδr (hB j) (hA j) hy hx
    (by rw [hy0];exact mem_ball_zero_iff.mpr (D.work_bound h.2).2)
    (by rw [hx0];exact mem_ball_zero_iff.mpr (D.work_bound h.2).1)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
