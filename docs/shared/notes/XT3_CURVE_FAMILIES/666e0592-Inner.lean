import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Expand

/-! Interior estimates without any assumptions on the size of the
linear solution or the data near the outer boundary. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def data_bound (z : Dat D) (M : ℝ) : Prop :=
  (∀ i j, ∀ p ∈ D.Ov i j, ‖z.θ i j p‖ ≤ M) ∧
  (∀ i j, ∀ p ∈ D.Ax i j, ‖z.θx i j p‖ ≤ M) ∧
  (∀ i j, ∀ p ∈ D.Ay i j, ‖z.θy i j p‖ ≤ M) ∧
  (∀ j, ‖z.s j‖ ≤ M)

def field_bound (x : Sol D) (M : ℝ) : Prop :=
  ‖x.v‖ ≤ M ∧
  (∀ i, ∀ p ∈ ball (0 : ℂ) D.r, ‖x.w i p‖ ≤ M) ∧
  (∀ j, ∀ p ∈ ball (0 : ℂ) D.δr, ‖x.u j p‖ ≤ M ∧ ‖x.uy j p‖ ≤ M)

theorem estimate (hg : stableRange g n) (hks : KSInjective F b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Dat D, D.DatOk z →
      ∀ x : Sol D, D.Adm x → D.Solves x z →
      ∀ M, data_bound D z M → field_bound D x (C * M) := by
  have hi : ∀ x : Sol D, D.Adm x → D.Hom x → D.ZeroSol x := fun x hx hh =>
    homogeneous_unique D hg hks x hx hh
  have he : ∀ z : Dat D, D.DatOk z → ∃ x : Sol D, D.Adm x ∧ D.Solves x z :=
    CousinLinear.NodalLinear.solve D hi (decompose_buffered D hg)
  obtain ⟨C, hC, hb⟩ := CousinLinear.NodalLinear.solve_bounded D hi he
  refine ⟨C,hC,?_⟩
  intro z hz x hx hs M hM
  obtain ⟨y,hy,hv,hw,hu,hy'⟩ := hb M z hz hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  have ha : D.Adm ⟨x.v - y.v,x.w - y.w,x.u - y.u,x.uy - y.uy⟩ := adm_sub D hx hy
  obtain ⟨ev,ew,eu⟩ := hi _ ha (hom_of_sub D hs hy')
  refine ⟨?_,?_,?_⟩
  · have e : x.v = y.v := sub_eq_zero.mp ev
    rwa [e]
  · intro i p hp
    have e : x.w i p = y.w i p := sub_eq_zero.mp (ew i p hp)
    rw [e]
    exact hw i p hp
  · intro j p hp
    have e : x.u j p = y.u j p := sub_eq_zero.mp (eu j p hp).1
    have e' : x.uy j p = y.uy j p := sub_eq_zero.mp (eu j p hp).2
    rw [e,e']
    exact hu j p hp

theorem inner_estimate (hg : stableRange g n) (hks : KSInjective F b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Dat (outer D), (outer D).DatOk z →
      ∀ x : Sol (outer D), (outer D).Adm x → (outer D).Solves x z →
      ∀ M, data_bound D (restrict D z) M → field_bound D (shrink D x) (C * M) := by
  obtain ⟨C,hC,h⟩ := estimate D hg hks
  exact ⟨C,hC,fun _ hz _ hx hs => h _ (compatible D hz) _ (admissible D hx) (solution D hs)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
