import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.RingInverse

/-!
# Local `C¹` Complex Frame for an Almost Complex Structure `J(z)`

Constructs a local `C¹` frame `Φ : ℂ → (Fin m → ℂ) →L[ℝ] E` intertwining `Complex.I`
with `J z` on `Ω` and invertible with `C¹` inverse on a ball `ball z₁ R₀ ⊆ Ω`,
reducing `‖∂_s v + J ∂_t v‖ ≤ C ‖v‖` to the standard Euclidean `∂̄` system on
`closedBall z₁ (R₀ / 2)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open Set Metric Topology Filter
open scoped ContDiff

/-! ### Complex vector space structure induced by `J₀` -/

private def complexModuleOfJ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J₀ : E →ₗ[ℝ] E) (hJ₀ : ∀ x, J₀ (J₀ x) = -x) : Module ℂ E where
  smul c x := c.re • x + c.im • J₀ x
  one_smul x := by change (1 : ℂ).re • x + (1 : ℂ).im • J₀ x = x; simp
  mul_smul c d x := by
    change (c * d).re • x + (c * d).im • J₀ x =
      c.re • (d.re • x + d.im • J₀ x) + c.im • J₀ (d.re • x + d.im • J₀ x)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ₀, smul_add, smul_neg,
      smul_smul, sub_smul, add_smul]
    abel
  smul_zero c := by change c.re • (0 : E) + c.im • J₀ 0 = 0; simp
  smul_add c x y := by
    change c.re • (x + y) + c.im • J₀ (x + y) =
      (c.re • x + c.im • J₀ x) + (c.re • y + c.im • J₀ y)
    simp only [map_add, smul_add]; abel
  add_smul c d x := by
    change (c + d).re • x + (c + d).im • J₀ x =
      (c.re • x + c.im • J₀ x) + (d.re • x + d.im • J₀ x)
    simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul x := by change (0 : ℂ).re • x + (0 : ℂ).im • J₀ x = 0; simp

private theorem complexModuleOfJ_isScalarTower {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J₀ : E →ₗ[ℝ] E) (hJ₀ : ∀ x, J₀ (J₀ x) = -x) :
    letI := complexModuleOfJ J₀ hJ₀
    IsScalarTower ℝ ℂ E := by
  letI := complexModuleOfJ J₀ hJ₀
  exact ⟨fun r c x => by
    change (r • c).re • x + (r • c).im • J₀ x = r • (c.re • x + c.im • J₀ x)
    simp [Complex.real_smul, smul_add, smul_smul]⟩

/-! ### Local `C¹` frame and reduction -/

set_option maxHeartbeats 800000

theorem local_complex_frame_reduction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ℂ} {J : ℂ → E →L[ℝ] E} {v : ℂ → E} {C : ℝ}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJ2 : ∀ z ∈ Ω, ∀ x, J z (J z x) = -x) (hv : ContDiffOn ℝ 1 v Ω)
    (hcr : ∀ z ∈ Ω, ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ C * ‖v z‖)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) :
    ∃ (m : ℕ) (R₀ C' : ℝ) (w : ℂ → (Fin m → ℂ)),
      0 < R₀ ∧ 0 ≤ C' ∧ ball z₁ R₀ ⊆ Ω ∧ ContDiffOn ℝ 1 w (ball z₁ R₀) ∧
      (∀ z ∈ ball z₁ R₀, w z = 0 ↔ v z = 0) ∧
      (∀ z ∈ closedBall z₁ (R₀ / 2),
        ∑ k : Fin m,
          ‖fderiv ℝ (fun ζ => w ζ k) z 1 +
            Complex.I * fderiv ℝ (fun ζ => w ζ k) z Complex.I‖ ^ 2 ≤
          C' * ∑ k : Fin m, ‖w z k‖ ^ 2) := by
  letI : Module ℂ E := complexModuleOfJ (J z₁).toLinearMap (hJ2 z₁ hz₁)
  haveI : IsScalarTower ℝ ℂ E := complexModuleOfJ_isScalarTower (J z₁).toLinearMap (hJ2 z₁ hz₁)
  haveI : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let m : ℕ := Module.finrank ℂ E
  let b : Basis (Fin m) ℂ E := Module.finBasis ℂ E
  let reProj (k : Fin m) : (Fin m → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
  let imProj (k : Fin m) : (Fin m → ℂ) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)
  let Φ (z : ℂ) : (Fin m → ℂ) →L[ℝ] E :=
    ∑ k : Fin m, ((reProj k).smulRight (b k) + (imProj k).smulRight (J z (b k)))
  have hΦ_apply : ∀ z w, Φ z w = ∑ k : Fin m, ((w k).re • b k + (w k).im • J z (b k)) := by
    intro z w; simp [Φ, reProj, imProj, ContinuousLinearMap.sum_apply]
  have hΦ_intertwine : ∀ z ∈ Ω, ∀ w, J z (Φ z w) = Φ z (Complex.I • w) := by
    intro z hz w
    rw [hΦ_apply, hΦ_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_smul, hJ2 z hz, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im, zero_mul, one_mul,
      zero_sub, zero_add, neg_smul, smul_neg]
    abel
  have hΦ_cd : ContDiffOn ℝ 1 Φ Ω := by
    refine ContDiffOn.sum fun k _ => contDiffOn_const.add ?_
    have hsmul : ContDiff ℝ 1 (fun x : E => (imProj k).smulRight x) :=
      ((ContinuousLinearMap.smulRightL ℝ (Fin m → ℂ) E (imProj k)).contDiff).of_le le_top
    have heval : ContDiffOn ℝ 1 (fun z => J z (b k)) Ω :=
      ((ContinuousLinearMap.apply ℝ E (b k)).contDiff.of_le le_top).comp_contDiffOn hJ
    exact hsmul.comp_contDiffOn heval
  have hΦ_z₁_bij : Function.Bijective (Φ z₁) := by
    have heq : Φ z₁ = fun w => b.equivFun.symm w := funext fun w => by
      rw [hΦ_apply, Basis.equivFun_symm_apply]; exact Finset.sum_congr rfl fun k _ => rfl
    simpa only [heq] using b.equivFun.symm.bijective
  let e₀ : (Fin m → ℂ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (Φ z₁).toLinearMap hΦ_z₁_bij).toContinuousLinearEquiv
  let Ψ (z : ℂ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) := e₀.symm.toContinuousLinearMap.comp (Φ z)
  have hΨ_cd : ContDiffOn ℝ 1 Ψ Ω :=
    ((ContinuousLinearMap.compL ℝ (Fin m → ℂ) E (Fin m → ℂ)
      e₀.symm.toContinuousLinearMap).contDiff.of_le le_top).comp_contDiffOn hΦ_cd
  have hΨ_unit_z₁ : IsUnit (Ψ z₁) := by
    have : Ψ z₁ = 1 := by ext w k; exact congrFun (e₀.symm_apply_apply w) k
    rw [this]; exact isUnit_one
  have hU_open : IsOpen (Ω ∩ Ψ ⁻¹' {A | IsUnit A}) :=
    hΨ_cd.continuousOn.isOpen_inter_preimage hΩ Units.isOpen
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_open z₁ ⟨hz₁, hΨ_unit_z₁⟩
  have hball_sub : ball z₁ R₀ ⊆ Ω := fun z hz => (hR₀_sub hz).1
  have hΨ_unit : ∀ z ∈ ball z₁ R₀, IsUnit (Ψ z) := fun z hz => (hR₀_sub hz).2
  let Φ_inv (z : ℂ) : E →L[ℝ] (Fin m → ℂ) :=
    (Ring.inverse (Ψ z)).comp e₀.symm.toContinuousLinearMap
  have hΦ_inv_cd : ContDiffOn ℝ 1 Φ_inv (ball z₁ R₀) := by
    have hΨ_inv : ContDiffOn ℝ 1 (fun z => Ring.inverse (Ψ z)) (ball z₁ R₀) :=
      contDiffOn_ring_inverse_one.comp (hΨ_cd.mono hball_sub) hΨ_unit
    have hcomp : ContDiff ℝ 1
        (fun A : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) => A.comp e₀.symm.toContinuousLinearMap) :=
      (((ContinuousLinearMap.compL ℝ E (Fin m → ℂ) (Fin m → ℂ)).flip
        e₀.symm.toContinuousLinearMap).contDiff).of_le le_top
    exact hcomp.comp_contDiffOn hΨ_inv
  have hΦ_inv_left : ∀ z ∈ ball z₁ R₀, ∀ u, Φ_inv z (Φ z u) = u := fun z hz u => by
    obtain ⟨u_unit, hu_eq⟩ := hΨ_unit z hz
    have hmul : Ring.inverse (Ψ z) * Ψ z = 1 := by
      rw [← hu_eq, Ring.inverse_unit]; exact u_unit.inv_mul
    exact congrArg (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) => L u) hmul
  have hΦ_inv_right : ∀ z ∈ ball z₁ R₀, ∀ x, Φ z (Φ_inv z x) = x := fun z hz x => by
    obtain ⟨u_unit, hu_eq⟩ := hΨ_unit z hz
    have hmul : Ψ z * Ring.inverse (Ψ z) = 1 := by
      rw [← hu_eq, Ring.inverse_unit]; exact u_unit.mul_inv
    exact e₀.symm.injective (congrArg (fun L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) => L (e₀.symm x)) hmul)
  let w (z : ℂ) : Fin m → ℂ := Φ_inv z (v z)
  have hw_cd : ContDiffOn ℝ 1 w (ball z₁ R₀) := hΦ_inv_cd.clm_apply (hv.mono hball_sub)
  have hw_zero_iff : ∀ z ∈ ball z₁ R₀, w z = 0 ↔ v z = 0 := fun z hz =>
    ⟨fun h => by rw [← hΦ_inv_right z hz (v z)]; simp [w, h], fun h => by simp [w, h]⟩
  let K : Set ℂ := closedBall z₁ (R₀ / 2)
  have hK_sub : K ⊆ ball z₁ R₀ := closedBall_subset_ball (by linarith)
  have hK_comp : IsCompact K := isCompact_closedBall z₁ (R₀ / 2)
  have hΦ_fderiv_cont : ContinuousOn (fderiv ℝ Φ) (ball z₁ R₀) := by
    have hcd1 : ContDiffOn ℝ ((0 : ℕ) + 1) Φ (ball z₁ R₀) := by
      simpa using hΦ_cd.mono hball_sub
    have hcd0 : ContDiffOn ℝ 0 (fderiv ℝ Φ) (ball z₁ R₀) := by
      simpa using ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).1 hcd1).2.2
    exact contDiffOn_zero.1 hcd0
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hΦ_inv_cd.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn ((hΦ_cd.continuousOn.mono hball_sub).mono hK_sub)
  obtain ⟨M₃₁, hM₃₁⟩ := hK_comp.exists_bound_of_continuousOn
    ((hΦ_fderiv_cont.mono hK_sub).clm_apply (continuousOn_const (c := (1 : ℂ))))
  obtain ⟨M₃₂, hM₃₂⟩ := hK_comp.exists_bound_of_continuousOn
    ((hΦ_fderiv_cont.mono hK_sub).clm_apply (continuousOn_const (c := Complex.I)))
  obtain ⟨M₄, hM₄⟩ := hK_comp.exists_bound_of_continuousOn ((hJ.continuousOn.mono hball_sub).mono hK_sub)
  let M₁' := max M₁ 0; let M₂' := max M₂ 0; let M₃' := max (max M₃₁ M₃₂) 0; let M₄' := max M₄ 0
  let C₀ : ℝ := M₁' * (max C 0 * M₂' + M₃' + M₄' * M₃')
  refine ⟨m, R₀, (m : ℝ) * C₀ ^ 2, w, hR₀_pos, by positivity, hball_sub, hw_cd, hw_zero_iff, ?_⟩
  intro z hzK
  have hzB : z ∈ ball z₁ R₀ := hK_sub hzK
  have hzΩ : z ∈ Ω := hball_sub hzB
  have hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((hΦ_cd.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt le_rfl).hasFDerivAt
  have hw_diff : HasFDerivAt w (fderiv ℝ w z) z :=
    ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hzB)).differentiableAt le_rfl).hasFDerivAt
  have hv_eq : v =ᶠ[𝓝 z] fun ζ => Φ ζ (w ζ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) fun ζ hζ => (hΦ_inv_right ζ hζ (v ζ)).symm
  have hv_fderiv : ∀ h : ℂ, fderiv ℝ v z h = (fderiv ℝ Φ z h) (w z) + Φ z (fderiv ℝ w z h) := fun h => by
    rw [hv_eq.fderiv_eq, (hΦ_diff.clm_apply hw_diff).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  have hDbar_eq : fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I =
      Φ_inv z ((fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)) -
        (fderiv ℝ Φ z 1) (w z) - J z ((fderiv ℝ Φ z Complex.I) (w z))) := by
    have hmain : Φ z (fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I) =
        (fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)) -
        (fderiv ℝ Φ z 1) (w z) - J z ((fderiv ℝ Φ z Complex.I) (w z)) := by
      rw [map_add, ← hΦ_intertwine z hzΩ, hv_fderiv 1, hv_fderiv Complex.I, map_add]; abel
    rw [← hmain, hΦ_inv_left z hzB]
  have h1 : ‖Φ_inv z‖ ≤ M₁' := (hM₁ z hzK).trans (le_max_left _ _)
  have h2 : ‖Φ z‖ ≤ M₂' := (hM₂ z hzK).trans (le_max_left _ _)
  have h3₁ : ‖fderiv ℝ Φ z 1‖ ≤ M₃' := (hM₃₁ z hzK).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h3₂ : ‖fderiv ℝ Φ z Complex.I‖ ≤ M₃' := (hM₃₂ z hzK).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h4 : ‖J z‖ ≤ M₄' := (hM₄ z hzK).trans (le_max_left _ _)
  have hv_norm : ‖v z‖ ≤ M₂' * ‖w z‖ := by
    rw [← hΦ_inv_right z hzB (v z)]
    exact ((Φ z).le_opNorm (w z)).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hcr_z : ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ max C 0 * M₂' * ‖w z‖ := by
    calc ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖
        ≤ C * ‖v z‖ := hcr z hzΩ
      _ ≤ max C 0 * ‖v z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * (M₂' * ‖w z‖) := mul_le_mul_of_nonneg_left hv_norm (le_max_right _ _)
      _ = max C 0 * M₂' * ‖w z‖ := by ring
  have ht1 : ‖(fderiv ℝ Φ z 1) (w z)‖ ≤ M₃' * ‖w z‖ :=
    ((fderiv ℝ Φ z 1).le_opNorm _).trans (mul_le_mul_of_nonneg_right h3₁ (norm_nonneg _))
  have ht2 : ‖J z ((fderiv ℝ Φ z Complex.I) (w z))‖ ≤ M₄' * M₃' * ‖w z‖ := by
    have hI : ‖(fderiv ℝ Φ z Complex.I) (w z)‖ ≤ M₃' * ‖w z‖ :=
      ((fderiv ℝ Φ z Complex.I).le_opNorm _).trans (mul_le_mul_of_nonneg_right h3₂ (norm_nonneg _))
    calc ‖J z ((fderiv ℝ Φ z Complex.I) (w z))‖
        ≤ ‖J z‖ * ‖(fderiv ℝ Φ z Complex.I) (w z)‖ := (J z).le_opNorm _
      _ ≤ M₄' * (M₃' * ‖w z‖) := mul_le_mul h4 hI (norm_nonneg _) (le_max_right _ _)
      _ = M₄' * M₃' * ‖w z‖ := by ring
  have hpi_bound : ‖fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I‖ ≤ C₀ * ‖w z‖ := by
    rw [hDbar_eq]
    calc ‖Φ_inv z _‖
        ≤ ‖Φ_inv z‖ * ‖(fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)) -
            (fderiv ℝ Φ z 1) (w z) - J z ((fderiv ℝ Φ z Complex.I) (w z))‖ := (Φ_inv z).le_opNorm _
      _ ≤ M₁' * (‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ +
            ‖(fderiv ℝ Φ z 1) (w z)‖ + ‖J z ((fderiv ℝ Φ z Complex.I) (w z))‖) :=
          mul_le_mul h1 ((norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _))
            (norm_nonneg _) (le_max_right _ _)
      _ ≤ M₁' * (max C 0 * M₂' * ‖w z‖ + M₃' * ‖w z‖ + M₄' * M₃' * ‖w z‖) := by gcongr
      _ = C₀ * ‖w z‖ := by dsimp only [C₀]; ring
  have hcoord_fderiv : ∀ (k : Fin m) (h : ℂ), fderiv ℝ (fun ζ => w ζ k) z h = fderiv ℝ w z h k := fun k h => by
    have hcomp : HasFDerivAt (fun ζ => w ζ k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) k).comp (fderiv ℝ w z)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) k).hasFDerivAt.comp z hw_diff
    rw [hcomp.fderiv]; rfl
  have hnorm_w_sq : ‖w z‖ ^ 2 ≤ ∑ k : Fin m, ‖w z k‖ ^ 2 := by
    have hle : ‖w z‖ ≤ Real.sqrt (∑ k : Fin m, ‖w z k‖ ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro k
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖w z j‖) (Finset.mem_univ k))
    calc ‖w z‖ ^ 2 ≤ (Real.sqrt (∑ k : Fin m, ‖w z k‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ∑ k : Fin m, ‖w z k‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  calc ∑ k : Fin m, ‖fderiv ℝ (fun ζ => w ζ k) z 1 + Complex.I * fderiv ℝ (fun ζ => w ζ k) z Complex.I‖ ^ 2
      = ∑ k : Fin m, ‖(fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I) k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [hcoord_fderiv k 1, hcoord_fderiv k Complex.I]; rfl
    _ ≤ ∑ _k : Fin m, ‖fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ k) 2
    _ = (m : ℝ) * ‖fderiv ℝ w z 1 + Complex.I • fderiv ℝ w z Complex.I‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (C₀ * ‖w z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpi_bound 2) (Nat.cast_nonneg m)
    _ = ((m : ℝ) * C₀ ^ 2) * ‖w z‖ ^ 2 := by ring
    _ ≤ ((m : ℝ) * C₀ ^ 2) * ∑ k : Fin m, ‖w z k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_w_sq (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg C₀))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
