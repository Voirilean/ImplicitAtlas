import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Exterior

/-! Solving on the full open sets with bounds only for transitions
with one end in the inner cover. The orientation of the smooth-to-smooth
terms is fixed so that the target field is evaluated on the inner disc. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)


def inward_bound (z : Dat (outer D)) (M : ℝ) : Prop :=
  (∀ i j, ∀ p ∈ (outer D).Ov i j, D.G i j p ∈ ball (0 : ℂ) D.r → ‖z.θ i j p‖ ≤ M) ∧
  (∀ i j, ∀ p ∈ (outer D).Ax i j,
    (p ∈ ball (0 : ℂ) D.r ∨ D.Xb i j p ∈ ball (0 : ℂ) D.δr) → ‖z.θx i j p‖ ≤ M) ∧
  (∀ i j, ∀ p ∈ (outer D).Ay i j,
    (p ∈ ball (0 : ℂ) D.r ∨ D.Yb i j p ∈ ball (0 : ℂ) D.δr) → ‖z.θy i j p‖ ≤ M) ∧
  (∀ j, ‖z.s j‖ ≤ M)

theorem inward_inner {z : Dat (outer D)} {M : ℝ} (h : inward_bound D z M) :
    data_bound D (restrict D z) M := by
  refine ⟨?_,fun i j p hp => h.2.1 i j p (ax D i j hp) (.inl hp.1),
    fun i j p hp => h.2.2.1 i j p (ay D i j hp) (.inl hp.1),h.2.2.2⟩
  intro i j p hp
  apply h.1 i j p (ov D i j hp)
  obtain ⟨q,hq,e⟩ := hp.2
  unfold WorkingCover.G
  rw [← e,(D.psi_mem j (D.ball_sub hq)).2.2]
  exact hq

section
variable {E : Type} [NormedAddCommGroup E]
    {f : ℂ → ℂ} {K : E → ℂ → ℂ} {v : E} {p θ w u : ℂ} {A B M : ℝ}

theorem from_target (hA : 0 ≤ A) (h : control f K p A) (hv : ‖v‖ ≤ B)
    (hu : ‖u‖ ≤ B) (ht : ‖θ‖ ≤ M)
    (he : θ = K v p + (u / deriv f p - w)) :
    ‖w‖ ≤ A * B + B * A + M := by
  have e : w = K v p + u * (deriv f p)⁻¹ - θ := by
    rw [← div_eq_mul_inv,he]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((h.2.2 v).trans (mul_le_mul_of_nonneg_left hv hA)) ?_)) ht)
  rw [norm_mul]
  exact mul_le_mul hu h.2.1 (norm_nonneg _) ((norm_nonneg _).trans hu)

theorem from_source (hA : 0 ≤ A) (h : control f K p A) (hv : ‖v‖ ≤ B)
    (hw : ‖w‖ ≤ B) (ht : ‖θ‖ ≤ M) (hn : deriv f p ≠ 0)
    (he : θ = K v p + (u / deriv f p - w)) :
    ‖u‖ ≤ (M + A * B + B) * A := by
  have e : u = (θ - K v p + w) * deriv f p := by
    rw [he,add_sub_cancel_left,sub_add_cancel,div_mul_cancel₀ _ hn]
  rw [e,norm_mul]
  refine mul_le_mul ?_ h.1 (norm_nonneg _) (by
    have := (norm_nonneg _).trans hw
    have := (norm_nonneg _).trans ht
    positivity)
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ht ((h.2.2 v).trans (mul_le_mul_of_nonneg_left hv hA)))) hw)
end

theorem smooth_extension {x : Sol (outer D)} {z : Dat (outer D)} {A B M : ℝ}
    (hA : 0 ≤ A) (ha : controlled (outer D) A) (hb : field_bound D (shrink D x) B)
    (hm : inward_bound D z M) (hs : (outer D).Solves x z) :
    ∀ i, ∀ p ∈ ball (0 : ℂ) (outer D).r, ‖x.w i p‖ ≤ A * B + B * A + M := by
  intro i p hp
  rcases inward D i hp with ⟨j,h,h'⟩|⟨j,h,h'⟩|⟨j,h,h'⟩
  · exact from_target hA (ha.1 i j p h) hb.1 (hb.2.1 j _ h') (hm.1 i j p h h') (hs.1 i j p h)
  · exact from_target hA (ha.2.1 i j p h) hb.1 (hb.2.2 j _ h').1
      (hm.2.1 i j p h (.inr h')) (hs.2.1 i j p h)
  · exact from_target hA (ha.2.2 i j p h) hb.1 (hb.2.2 j _ h').2
      (hm.2.2.1 i j p h (.inr h')) (hs.2.2.1 i j p h)

theorem branch_extension {x : Sol (outer D)} {z : Dat (outer D)} {A B M : ℝ}
    (hA : 0 ≤ A) (ha : controlled (outer D) A) (hb : field_bound D (shrink D x) B)
    (hm : inward_bound D z M) (hs : (outer D).Solves x z)
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∀ j, ∀ p ∈ ball (0 : ℂ) (outer D).δr,
      ‖x.u j p‖ ≤ B + (M + A * B + B) * A ∧ ‖x.uy j p‖ ≤ B + (M + A * B + B) * A := by
  intro j p hp
  by_cases he : ‖p‖ < D.δr
  · have h := hb.2.2 j p (mem_ball_zero_iff.mpr he)
    exact ⟨h.1.trans (le_add_of_nonneg_right (by positivity)),
      h.2.trans (le_add_of_nonneg_right (by positivity))⟩
  constructor
  · obtain ⟨i,t,ht,h,e⟩ := exterior_x D j (mem_ball_zero_iff.mp hp) (le_of_not_gt he)
    have hu := from_source hA (ha.2.1 i j t h) hb.1 (hb.2.1 i t ht)
      (hm.2.1 i j t h (.inl ht)) ((outer D).deriv_Xb_ne h)
      (u := x.u j (D.Xb i j t)) (hs.2.1 i j t h)
    rw [e] at hu
    exact hu.trans (le_add_of_nonneg_left hB)
  · obtain ⟨i,t,ht,h,e⟩ := exterior_y D j (mem_ball_zero_iff.mp hp) (le_of_not_gt he)
    have hu := from_source hA (ha.2.2 i j t h) hb.1 (hb.2.1 i t ht)
      (hm.2.2.1 i j t h (.inl ht)) ((outer D).deriv_Yb_ne h)
      (u := x.uy j (D.Yb i j t)) (hs.2.2.1 i j t h)
    rw [e] at hu
    exact hu.trans (le_add_of_nonneg_left hB)

theorem extension_estimate (hg : stableRange g n) (hks : KSInjective F b) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Dat (outer D), (outer D).DatOk z →
      ∀ x : Sol (outer D), (outer D).Adm x → (outer D).Solves x z →
      ∀ M, 0 ≤ M → inward_bound D z M → field_bound (outer D) x (L * M) := by
  obtain ⟨A,hA,ha⟩ := bounds (outer D)
  obtain ⟨C,hC,hc⟩ := inner_estimate D hg hks
  refine ⟨C + (1 + A * C + C) * A + (A * C + C * A + 1), by positivity,?_⟩
  intro z hz x hx hs M hM hm
  have hb := hc z hz x hx hs M (inward_inner D hm)
  have hw := smooth_extension D hA.le ha hb hm hs
  have hu := branch_extension D hA.le ha hb hm hs (by positivity) hM
  have h₁ : 0 ≤ (M + A * (C * M) + C * M) * A := by positivity
  have h₂ : 0 ≤ A * (C * M) + C * M * A + M := by positivity
  have h₃ : 0 ≤ C * M := by positivity
  refine ⟨hb.1.trans (by linarith),fun i p hp => (hw i p hp).trans (by linarith),?_⟩
  intro j p hp
  exact ⟨(hu j p hp).1.trans (by linarith),(hu j p hp).2.trans (by linarith)⟩


theorem solve_inward (hg : stableRange g n) (hks : KSInjective F b) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Dat (outer D), (outer D).DatOk z →
      ∃ x : Sol (outer D), (outer D).Adm x ∧ (outer D).Solves x z ∧
      ∀ M, 0 ≤ M → inward_bound D z M → field_bound (outer D) x (L * M) := by
  obtain ⟨L,hL,he⟩ := extension_estimate D hg hks
  refine ⟨L,hL,?_⟩
  intro z hz
  obtain ⟨x,hx,hs⟩ := CousinLinear.NodalLinear.solve (outer D)
    (homogeneous_unique (outer D) hg hks) (decompose_buffered (outer D) hg) z hz
  exact ⟨x,hx,hs,he z hz x hx hs⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
