import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Initial
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Advance

/-! Compatible tower of solutions at every finite order,
all constructed on the same open cover. -/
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

theorem next_solution (hg : stableRange g n) (hks : KSInjective F b)
    {d : ℕ} (hd : 0 < d) (hp : source D P φ X Y) (h : stage D P φ a U X Y A B σ d) :
    ∃ x, D.Adm x ∧ D.Solves x (data D P φ a U X Y A B σ d) := by
  apply CousinLinear.NodalLinear.solve D (homogeneous_unique D hg hks) (decompose_buffered D hg)
  exact dat_ok D P φ a U _ _ hd _ hp.1 h.1.2.2.1 h.1.1 h.1.2.1 h.2.1

theorem tower (hg : stableRange g n) (hks : KSInjective F b) (hp : source D P φ X Y)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (hσ0 : ∀ j, σ j 0 = 0) :
    ∃ (a : ℕ → ℂ → BaseModel g n) (U : ℕ → Fin D.m → ℂ × ℂ → ℂ)
      (A B : ℕ → Fin D.δ → ℂ × ℂ → ℂ) (x : ℕ → Sol D),
      (a 0 = 0 ∧ U 0 = (fun _ p => p.1) ∧ A 0 = 0 ∧ B 0 = 0) ∧
      ∀ d, stage D P φ (a d) (U d) X Y (A d) (B d) σ (d+1) ∧ D.Adm (x d) ∧
        D.Solves (x d) (data D P φ (a d) (U d) X Y (A d) (B d) σ (d+1)) ∧
        a (d+1) = baseStep D (a d) (d+1) (x d) ∧ U (d+1) = discStep D (U d) (d+1) (x d) ∧
        A (d+1) = axisStep D (A d) (d+1) (x d).u ∧ B (d+1) = axisStep D (B d) (d+1) (x d).uy := by
  let V := (ℂ → BaseModel g n) × (Fin D.m → ℂ × ℂ → ℂ) ×
    (Fin D.δ → ℂ × ℂ → ℂ) × (Fin D.δ → ℂ × ℂ → ℂ)
  let T := fun d : ℕ => {p : V // stage D P φ p.1 p.2.1 X Y p.2.2.1 p.2.2.2 σ (d+1)}
  have hs : ∀ d, ∀ p : T d, ∃ x, D.Adm x ∧ D.Solves x
      (data D P φ p.1.1 p.1.2.1 X Y p.1.2.2.1 p.1.2.2.2 σ (d+1)) :=
    fun d p => next_solution D P φ _ _ X Y _ _ σ hg hks (Nat.succ_pos d) hp p.2
  choose x hx using hs
  let init : T 0 := ⟨⟨0,fun _ p => p.1,0,0⟩,initial D P φ X Y σ hp hσ0⟩
  let step := fun d (p : T d) => (⟨⟨baseStep D p.1.1 (d+1) (x d p),
    discStep D p.1.2.1 (d+1) (x d p),axisStep D p.1.2.2.1 (d+1) (x d p).u,
    axisStep D p.1.2.2.2 (d+1) (x d p).uy⟩,
    advance D P φ _ _ X Y _ _ σ (Nat.succ_pos d) hp hσ hσ0 p.2 (hx d p).1 (hx d p).2⟩ : T (d+1))
  let seq : ∀ d, T d := Nat.rec (motive := T) init step
  have hi : seq 0 = init := by rfl
  have heq (d : ℕ) : seq (d+1) = step d (seq d) := by rfl
  exact ⟨fun d => (seq d).1.1,fun d => (seq d).1.2.1,fun d => (seq d).1.2.2.1,
    fun d => (seq d).1.2.2.2,fun d => x d (seq d),⟨
      congrArg (fun p : T 0 => p.1.1) hi,
      congrArg (fun p : T 0 => p.1.2.1) hi,
      congrArg (fun p : T 0 => p.1.2.2.1) hi,
      congrArg (fun p : T 0 => p.1.2.2.2) hi⟩,
    fun d => ⟨(seq d).2,(hx d (seq d)).1,(hx d (seq d)).2,
      congrArg (fun p : T (d+1) => p.1.1) (heq d),
      congrArg (fun p : T (d+1) => p.1.2.1) (heq d),
      congrArg (fun p : T (d+1) => p.1.2.2.1) (heq d),
      congrArg (fun p : T (d+1) => p.1.2.2.2) (heq d)⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
