import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Inner

/-! Linear interpolation of all components, including both branch
fields, using equality of the data only on their domains. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {J : Type} (a : J → ℂ) (x : J → Sol D) (z : J → Dat D)

def fields (s : Finset J) : Sol D :=
  ⟨∑ j ∈ s, a j • (x j).v,∑ j ∈ s, a j • (x j).w,
    ∑ j ∈ s, a j • (x j).u,∑ j ∈ s, a j • (x j).uy⟩

def data (s : Finset J) : Dat D :=
  ⟨∑ j ∈ s, a j • (z j).θ,∑ j ∈ s, a j • (z j).θx,
    ∑ j ∈ s, a j • (z j).θy,∑ j ∈ s, a j • (z j).s⟩

theorem assemble {y : Sol D} {w : Dat D} (hy : D.Solves y w)
    (hx : ∀ j, D.Adm (x j)) (hs : ∀ j, D.Solves (x j) (z j)) (s : Finset J) :
    D.Adm (fields D a x s) ∧ D.Solves (fields D a x s) (data D a z s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [fields,data,Finset.sum_empty]
    exact ⟨adm_zero D _,by simpa only [zero_smul] using solves_smul D 0 hy⟩
  | @insert j s hj ih =>
    simp only [fields,data,Finset.sum_insert hj]
    exact ⟨adm_add D (adm_smul D (a j) (v' := (a j) • (x j).v) (hx j)) ih.1,
      solves_add D (solves_smul D (a j) (hs j)) ih.2⟩

theorem transfer (hg : stableRange g n) (hks : KSInjective F b)
    {y : Sol D} {w : Dat D} (hy : D.Adm y) (hw : D.Solves y w)
    (hx : ∀ j, D.Adm (x j)) (hs : ∀ j, D.Solves (x j) (z j)) (s : Finset J)
    (h₁ : ∀ i j, ∀ p ∈ D.Ov i j, w.θ i j p = ∑ k ∈ s, a k * (z k).θ i j p)
    (h₂ : ∀ i j, ∀ p ∈ D.Ax i j, w.θx i j p = ∑ k ∈ s, a k * (z k).θx i j p)
    (h₃ : ∀ i j, ∀ p ∈ D.Ay i j, w.θy i j p = ∑ k ∈ s, a k * (z k).θy i j p)
    (h₄ : ∀ j, w.s j = ∑ k ∈ s, a k * (z k).s j) :
    y.v = ∑ k ∈ s, a k • (x k).v ∧
    (∀ i, ∀ p ∈ ball (0 : ℂ) D.r, y.w i p = ∑ k ∈ s, a k * (x k).w i p) ∧
    (∀ j, ∀ p ∈ ball (0 : ℂ) D.δr, y.u j p = ∑ k ∈ s, a k * (x k).u j p) ∧
    (∀ j, ∀ p ∈ ball (0 : ℂ) D.δr, y.uy j p = ∑ k ∈ s, a k * (x k).uy j p) := by
  obtain ⟨ha,he⟩ := assemble D a x z hw hx hs s
  have he' : D.Solves (fields D a x s) w := by
    refine solves_congr D he rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i j p hp => ?_) (fun i j p hp => ?_) (fun i j p hp => ?_) (funext fun j => ?_)
    · simpa only [data,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h₁ i j p hp
    · simpa only [data,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h₂ i j p hp
    · simpa only [data,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h₃ i j p hp
    · simpa only [data,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h₄ j
  have hz := hom_of_sub D hw he'
  have ho := homogeneous_unique D hg hks _ (adm_sub D hy ha) hz
  simp only [WorkingCover.ZeroSol,fields,Pi.sub_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,sub_eq_zero] at ho
  exact ⟨ho.1,ho.2.1,fun j p hp => (ho.2.2 j p hp).1,fun j p hp => (ho.2.2 j p hp).2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
