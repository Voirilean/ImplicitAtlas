import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.StepDefs

/-! The central fibre provides the initial approximation,
including on the axes of every plumbing chart. -/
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

open Smoothing
variable (σ : Fin D.δ → ℂ → ℂ)

theorem flat_one {f : ℂ → ℂ} (h : f 0 = 0) : flat 1 f := by
  intro k hk
  have e : k = 0 := by omega
  rw [e,cf_zero,h]

theorem initial (hp : source D P φ X Y) (hσ : ∀ j, σ j 0 = 0) :
    stage D P φ 0 (fun _ p => p.1) X Y 0 0 σ 1 := by
  have hf : fields D 0 (fun _ p => p.1) 0 0 :=
    ⟨analyticAt_const,rfl,fun _ _ _ => ⟨analyticAt_fst,rfl⟩,
      fun _ _ _ => ⟨analyticAt_const,rfl⟩,fun _ _ _ => ⟨analyticAt_const,rfl⟩⟩
  have hh := holomorphic D P φ _ _ X Y _ _ hp hf
  refine ⟨hf,⟨?_,?_,?_⟩,?_⟩
  · intro i j z hz
    refine ⟨(hh.1 i j z hz).1,flat_one ?_⟩
    change target D (D.φ j) i (z,0) - φ j (P i (z,0)) = 0
    rw [centre,(hp.1 i j z hz).2.2]
    exact sub_self _
  · intro i j z hz
    refine ⟨(hh.2.1 i j z hz).1,flat_one ?_⟩
    change target D (D.X j) i (z,0) - evalAxis 0 0 (X j (P i (z,0))) (Y j (P i (z,0))) 0 = 0
    rw [centre,(hp.2.2 i j z (D.Ax_sub _ _ hz)).2.1]
    simp [evalAxis,BranchUnit.X,core,WorkingCover.Xb]
  · intro i j z hz
    refine ⟨(hh.2.2 i j z hz).1,flat_one ?_⟩
    change target D (D.Y j) i (z,0) - evalAxis 0 0 (Y j (P i (z,0))) (X j (P i (z,0))) 0 = 0
    rw [centre,(hp.2.2 i j z (D.Ay_sub _ _ hz)).2.2.2]
    simp [evalAxis,BranchUnit.X,core,WorkingCover.Yb]
  intro j
  apply flat_one
  simp [equation,smoothing,hσ,centred_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
