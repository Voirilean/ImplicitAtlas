import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Leading

/-! The leading residual of a family of corrected coordinate maps,
in a smooth chart or either coordinate of a plumbing chart. -/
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

variable (X Y : Fin D.δ → S → ℂ → ℂ)

def geometry : Prop :=
  ∀ i j, ∀ z ∈ D.Ov i j,
    (∀ᶠ t in 𝓝 (0 : ℂ), P j (φ j (P i (z,t)),t) = P i (z,t)) ∧
    AnalyticAt ℂ (fun t => φ j (P i (z,t))) 0 ∧ φ j (P i (z,0)) = D.G i j z

def discs : Prop :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) D.r, AnalyticAt ℂ (U i) (z,0) ∧ U i (z,0) = z

def compatible (d : ℕ) : Prop :=
  (∀ i j, ∀ z ∈ D.Ov i j, good d (residual D P a U (D.φ j) (smoothRead D φ U j) i) z) ∧
  (∀ i j, ∀ z ∈ D.Ax i j, good d (residual D P a U (D.X j) (X j) i) z) ∧
  (∀ i j, ∀ z ∈ D.Ay i j, good d (residual D P a U (D.Y j) (Y j) i) z)

def cochain (d : ℕ) (s : Fin D.δ → ℂ) : Dat D where
  θ i j := term D P a U d (D.φ j) (smoothRead D φ U j) i
  θx i j := term D P a U d (D.X j) (X j) i
  θy i j := term D P a U d (D.Y j) (Y j) i
  s := s

theorem dat_ok {d : ℕ} (hd : 0 < d) (s : Fin D.δ → ℂ)
    (hp : geometry D P φ) (hu : discs D U) (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0)
    (hc : compatible D P φ a U X Y d) :
    D.DatOk (cochain D P φ a U X Y d s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    exact negative_hol (g := D.G i j) d (fun z hz => (hc.1 i j z hz).1)
      (fun _ h => (D.G_differentiableOn i j).analyticAt ((D.isOpen_Ov i j).mem_nhds h))
      (fun _ h => D.G_deriv_ne h)
  · intro i j k z hij hik
    have hjk := Ov_trans D hij hik
    obtain ⟨hp',hw,hw0⟩ := hp i j z hij
    obtain ⟨hui,hi⟩ := hu i z hij.1
    obtain ⟨huj,hj⟩ := hu j _ (D.Ov_spec hij).2.1
    exact leading D P φ a U hij (D.φ k) (smoothRead D φ U k) hd hp' hw hw0 ha ha0
      hui hi huj hj (analyticAt_shift (D.Φ_analytic hjk)) (hc.1 i j z hij)
      (by filter_upwards [(D.isOpen_Ov j k).mem_nhds hjk] with y h using hc.1 j k y h)
      (deriv_G_cocycle D hij hik) (D.G_deriv_ne hjk)
  · intro i j
    constructor
    · exact negative_hol (g := D.Xb i j) d (fun z hz => (hc.2.1 i j z hz).1)
        (fun _ h => (D.Xb_differentiableOn i j).analyticAt
          ((D.isOpen_Dom i j).mem_nhds (D.Ax_sub i j h))) (fun _ h => D.deriv_Xb_ne h)
    exact negative_hol (g := D.Yb i j) d (fun z hz => (hc.2.2 i j z hz).1)
      (fun _ h => (D.Yb_differentiableOn i j).analyticAt
        ((D.isOpen_Dom i j).mem_nhds (D.Ay_sub i j h))) (fun _ h => D.deriv_Yb_ne h)
  · intro i j k z hij hik
    have hjk := Ax_trans D hij hik
    obtain ⟨hp',hw,hw0⟩ := hp i j z hij
    obtain ⟨hui,hi⟩ := hu i z hij.1
    obtain ⟨huj,hj⟩ := hu j _ (D.Ov_spec hij).2.1
    apply eq_sub_iff_add_eq.mpr
    exact (leading D P φ a U hij (D.X k) (X k) hd hp' hw hw0 ha ha0
      hui hi huj hj (analyticAt_shift (Ξx_analytic D (D.Ax_sub _ _ hjk))) (hc.1 i j z hij)
      (by filter_upwards [(D.isOpen_Ax j k).mem_nhds hjk] with y h using hc.2.1 j k y h)
      (deriv_Xb_cocycle D hij (D.Ax_sub _ _ hik)) (D.deriv_Xb_ne hjk)).symm
  intro i j k z hij hik
  have hjk := Ay_trans D hij hik
  obtain ⟨hp',hw,hw0⟩ := hp i j z hij
  obtain ⟨hui,hi⟩ := hu i z hij.1
  obtain ⟨huj,hj⟩ := hu j _ (D.Ov_spec hij).2.1
  apply eq_sub_iff_add_eq.mpr
  exact (leading D P φ a U hij (D.Y k) (Y k) hd hp' hw hw0 ha ha0
    hui hi huj hj (analyticAt_shift (Ξy_analytic D (D.Ay_sub _ _ hjk))) (hc.1 i j z hij)
    (by filter_upwards [(D.isOpen_Ay j k).mem_nhds hjk] with y h using hc.2.2 j k y h)
    (deriv_Yb_cocycle D hij (D.Ay_sub _ _ hik)) (D.deriv_Yb_ne hjk)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
