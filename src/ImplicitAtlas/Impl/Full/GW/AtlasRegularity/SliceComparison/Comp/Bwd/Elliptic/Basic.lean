import Mathlib.Analysis.Hofer
import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Core

/-!
# Local `C¹` elliptic stability for perturbed `J`-holomorphic maps (Pardon B.1.9)

Proves `ImplicitAtlas.Full.GW.SliceHomeoBwdStages.PerturbedC1Close` by contradiction using
the quantitative local Cauchy-Beurling `C¹` estimate `Core.local_dbar_c1_bound`, complex
coordinates `exists_complex_coords`, and Hofer's point-picking lemma `hofer`.
-/

noncomputable section
set_option maxSynthPendingDepth 3

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Core

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by simp

private lemma devI_conj_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (J : E →L[ℝ] E) (e : E ≃L[ℝ] Cn n) (he : ∀ y, e (J y) = I • e y) :
    devI ((e : E →L[ℝ] Cn n).comp (J.comp (e.symm : Cn n →L[ℝ] E))) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [devI_apply, ContinuousLinearMap.zero_apply]
  change (2 : ℝ)⁻¹ • (v + I • e (J (e.symm v))) = 0
  rw [he, e.apply_symm_apply, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

private lemma norm_devI_sub {n : ℕ} (M₁ M₂ : Cn n →L[ℝ] Cn n) :
    ‖devI M₁ - devI M₂‖ ≤ ‖M₁ - M₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.sub_apply, devI_apply, devI_apply, ← smul_sub]
  have h1 : (v + I • M₁ v) - (v + I • M₂ v) = I • (M₁ - M₂) v := by
    rw [ContinuousLinearMap.sub_apply, smul_sub]; abel
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, Complex.norm_I, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((M₁ - M₂).le_opNorm v)

private lemma norm_devI_conj_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (e : E ≃L[ℝ] Cn n) (L₁ L₂ : E →L[ℝ] E) :
    ‖devI ((e : E →L[ℝ] Cn n).comp (L₁.comp (e.symm : Cn n →L[ℝ] E))) -
      devI ((e : E →L[ℝ] Cn n).comp (L₂.comp (e.symm : Cn n →L[ℝ] E)))‖ ≤
      ‖(e : E →L[ℝ] Cn n)‖ * ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖L₁ - L₂‖ := by
  refine (norm_devI_sub _ _).trans ?_
  have hsub : (e : E →L[ℝ] Cn n).comp (L₁.comp (e.symm : Cn n →L[ℝ] E)) -
      (e : E →L[ℝ] Cn n).comp (L₂.comp (e.symm : Cn n →L[ℝ] E)) =
      (e : E →L[ℝ] Cn n).comp ((L₁ - L₂).comp (e.symm : Cn n →L[ℝ] E)) := by
    ext v; simp [map_sub]
  rw [hsub]
  calc ‖(e : E →L[ℝ] Cn n).comp ((L₁ - L₂).comp (e.symm : Cn n →L[ℝ] E))‖
      ≤ ‖(e : E →L[ℝ] Cn n)‖ * ‖(L₁ - L₂).comp (e.symm : Cn n →L[ℝ] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e : E →L[ℝ] Cn n)‖ * (‖L₁ - L₂‖ * ‖(e.symm : Cn n →L[ℝ] E)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖(e : E →L[ℝ] Cn n)‖ * ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖L₁ - L₂‖ := by ring

private lemma hasFDerivAt_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (e : E →L[ℝ] Cn n) (f : ℂ → E) (x : ℂ) (ρ : ℝ) (c : Cn n) (ζ : ℂ)
    (hf : DifferentiableAt ℝ f (x + ρ • ζ)) :
    HasFDerivAt (fun ξ => e (f (x + ρ • ξ)) - c)
      (ρ • e.comp (fderiv ℝ f (x + ρ • ζ))) ζ := by
  have haff : HasFDerivAt (fun ξ : ℂ => x + ρ • ξ) (ρ • ContinuousLinearMap.id ℝ ℂ) ζ :=
    ((hasFDerivAt_id ζ).const_smul ρ).const_add x
  have h1 := (e.hasFDerivAt.comp (x + ρ • ζ) hf.hasFDerivAt).comp ζ haff
  have h2 := h1.sub (hasFDerivAt_const c ζ)
  convert h2 using 1
  ext v
  simp [ContinuousLinearMap.comp_apply, map_smul]

private lemma norm_prod_fderiv_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ × E → E} {u : ℂ → E} {z : ℂ}
    (hF : DifferentiableAt ℝ F (z, u z)) (hu : DifferentiableAt ℝ u z) :
    ‖fderiv ℝ (fun x => F (x, u x)) z‖ ≤ ‖fderiv ℝ F (z, u z)‖ * (1 + ‖fderiv ℝ u z‖) := by
  have hpair : HasFDerivAt (fun x => (x, u x))
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ u z)) z :=
    (hasFDerivAt_id z).prod hu.hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp z hpair
  rw [show (fun x => F (x, u x)) = F ∘ (fun x => (x, u x)) from rfl, hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  simp only [ContinuousLinearMap.id_apply, max_le_iff]
  constructor
  · nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ u z)]
  · exact ((fderiv ℝ u z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-- Compactness and uniform local `C¹` bounds around `u₀(closedBall 0 r₂)`. -/
private lemma exists_compact_bounds
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E} {V : Set E} (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
    {u₀ : ℂ → E} {F₀ : ℂ × E → E}
    (hu₀V : MapsTo u₀ (ball 0 1) V) (hu₀ : ContDiffOn ℝ ∞ u₀ (ball 0 1))
    (hF₀ : ContDiffOn ℝ ∞ F₀ (ball 0 1 ×ˢ V))
    {r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    ∃ (η LA CF₀ LF₀ Cu₀ Lu₀ : ℝ),
      0 < η ∧ 0 ≤ LA ∧ 0 ≤ CF₀ ∧ 0 ≤ LF₀ ∧ 0 ≤ Cu₀ ∧ 0 ≤ Lu₀ ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ p, ‖p - u₀ z‖ ≤ η → p ∈ V) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ p q,
        ‖p - u₀ z‖ ≤ η → ‖q - u₀ z‖ ≤ η → ‖A p - A q‖ ≤ LA * ‖p - q‖) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ p, ‖p - u₀ z‖ ≤ η →
        ‖F₀ (z, p)‖ ≤ CF₀ ∧ ‖fderiv ℝ F₀ (z, p)‖ ≤ LF₀) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ p, ‖p - u₀ z‖ ≤ η →
        ‖F₀ (z, p) - F₀ (z, u₀ z)‖ ≤ LF₀ * ‖p - u₀ z‖) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ‖fderiv ℝ u₀ z‖ ≤ Cu₀) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ y ∈ closedBall (0 : ℂ) r₂,
        ‖u₀ z - u₀ y‖ ≤ Cu₀ * ‖z - y‖) ∧
      (∀ z ∈ closedBall (0 : ℂ) r₂, ∀ y ∈ closedBall (0 : ℂ) r₂,
        ‖fderiv ℝ u₀ z 1 - fderiv ℝ u₀ y 1‖ ≤ Lu₀ * ‖z - y‖) := by
  have hsubB : closedBall (0 : ℂ) r₂ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₂1
  have hK0 : IsCompact (closedBall (0 : ℂ) r₂) := isCompact_closedBall 0 r₂
  have hK : IsCompact (u₀ '' closedBall (0 : ℂ) r₂) :=
    hK0.image_of_continuousOn (hu₀.continuousOn.mono hsubB)
  have hKV : u₀ '' closedBall (0 : ℂ) r₂ ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩; exact hu₀V (hsubB hz)
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_thickening_subset_open hV hKV
  let η : ℝ := δ₀ / 2
  have hη : 0 < η := half_pos hδ₀
  let KE : Set E := cthickening η (u₀ '' closedBall (0 : ℂ) r₂)
  have hKE_sub : KE ⊆ V :=
    (cthickening_subset_thickening' hδ₀ (by dsimp only [η]; linarith) (u₀ '' closedBall (0 : ℂ) r₂)).trans hthick
  have hKE_compact : IsCompact KE := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine (isCompact_closedBall (0 : E) (R + η + 1)).of_isClosed_subset isClosed_cthickening ?_
    intro p hp
    have hinf : infDist p (u₀ '' closedBall (0 : ℂ) r₂) ≤ η := by
      rw [Metric.infDist, ← ENNReal.toReal_ofReal hη.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.1 hp)
    have hne : (u₀ '' closedBall (0 : ℂ) r₂).Nonempty :=
      ⟨u₀ 0, 0, mem_closedBall_self hr₂0.le, rfl⟩
    obtain ⟨q, hq, hdist⟩ := hK.exists_infDist_eq_dist hne p
    have hqR : dist q 0 ≤ R := hR hq
    rw [mem_closedBall]
    calc dist p 0 ≤ dist p q + dist q 0 := dist_triangle p q 0
      _ = infDist p (u₀ '' closedBall (0 : ℂ) r₂) + dist q 0 := by rw [hdist]
      _ ≤ η + R := add_le_add hinf hqR
      _ ≤ R + η + 1 := by linarith
  have hmem_KE : ∀ z ∈ closedBall (0 : ℂ) r₂, ∀ p, ‖p - u₀ z‖ ≤ η → p ∈ KE := by
    intro z hz p hp
    rw [mem_cthickening_iff]
    have hmem_img : u₀ z ∈ u₀ '' closedBall (0 : ℂ) r₂ := ⟨z, hz, rfl⟩
    exact (EMetric.infEdist_le_edist_of_mem hmem_img).trans
      (by rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hp)
  -- Bound fderiv A on KE
  have hAd_cont : ContinuousOn (fderiv ℝ A) KE :=
    (hA.continuousOn_fderiv_of_isOpen hV (by simp)).mono hKE_sub
  obtain ⟨LA0, hLA0⟩ := hKE_compact.exists_bound_of_continuousOn hAd_cont
  set LA : ℝ := max LA0 0
  have hLA_nn : 0 ≤ LA := le_max_right _ _
  -- Bound F₀ and fderiv F₀ on closedBall 0 r₂ ×ˢ KE
  have hP_comp : IsCompact (closedBall (0 : ℂ) r₂ ×ˢ KE) := hK0.prod hKE_compact
  have hP_sub : closedBall (0 : ℂ) r₂ ×ˢ KE ⊆ ball (0 : ℂ) 1 ×ˢ V :=
    prod_mono hsubB hKE_sub
  obtain ⟨CF0, hCF0⟩ := hP_comp.exists_bound_of_continuousOn (hF₀.continuousOn.mono hP_sub)
  obtain ⟨LF0, hLF0⟩ := hP_comp.exists_bound_of_continuousOn
    ((hF₀.continuousOn_fderiv_of_isOpen (isOpen_ball.prod hV) (by simp)).mono hP_sub)
  set CF₀ : ℝ := max CF0 0
  set LF₀ : ℝ := max LF0 0
  -- Bound fderiv u₀ and fderiv (pd 1 u₀) on closedBall 0 r₂
  have hu₀d_cont : ContinuousOn (fderiv ℝ u₀) (closedBall (0 : ℂ) r₂) :=
    (hu₀.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsubB
  obtain ⟨Cu0, hCu0⟩ := hK0.exists_bound_of_continuousOn hu₀d_cont
  set Cu₀ : ℝ := max Cu0 0
  have hpd1_cd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u₀ z 1) (ball (0 : ℂ) 1) :=
    (hu₀.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  obtain ⟨Lu0, hLu0⟩ := hK0.exists_bound_of_continuousOn
    ((hpd1_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsubB)
  set Lu₀ : ℝ := max Lu0 0
  have hA_diffOn : DifferentiableOn ℝ A V := hA.differentiableOn one_le_infty
  have hF₀_diffOn : DifferentiableOn ℝ F₀ (ball (0 : ℂ) 1 ×ˢ V) := hF₀.differentiableOn one_le_infty
  have hu₀_diffOn : DifferentiableOn ℝ u₀ (ball (0 : ℂ) 1) := hu₀.differentiableOn one_le_infty
  have hpd1_diffOn : DifferentiableOn ℝ (fun z => fderiv ℝ u₀ z 1) (ball (0 : ℂ) 1) :=
    hpd1_cd.differentiableOn one_le_infty
  refine ⟨η, LA, CF₀, LF₀, Cu₀, Lu₀, hη, hLA_nn, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz p hp; exact hKE_sub (hmem_KE z hz p hp)
  · intro z hz p q hp hq
    have hsub_cb : closedBall (u₀ z) η ⊆ KE := fun w hw =>
      hmem_KE z hz w (by rwa [mem_closedBall, dist_eq_norm] at hw)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hA_diffOn.differentiableAt (hV.mem_nhds (hKE_sub (hsub_cb hw))))
      (fun w hw => (hLA0 w (hsub_cb hw)).trans (le_max_left _ _))
      (convex_closedBall _ _)
      (by rwa [mem_closedBall, dist_eq_norm])
      (by rwa [mem_closedBall, dist_eq_norm])
  · intro z hz p hp
    have hmem : (z, p) ∈ closedBall (0 : ℂ) r₂ ×ˢ KE := ⟨hz, hmem_KE z hz p hp⟩
    exact ⟨(hCF0 (z, p) hmem).trans (le_max_left _ _),
      (hLF0 (z, p) hmem).trans (le_max_left _ _)⟩
  · intro z hz p hp
    have hsub_cb : closedBall (u₀ z) η ⊆ KE := fun w hw =>
      hmem_KE z hz w (by rwa [mem_closedBall, dist_eq_norm] at hw)
    have hslice : ∀ w ∈ closedBall (u₀ z) η,
        DifferentiableAt ℝ (fun q => F₀ (z, q)) w ∧ ‖fderiv ℝ (fun q => F₀ (z, q)) w‖ ≤ LF₀ := by
      intro w hw
      have hF_diff : DifferentiableAt ℝ F₀ (z, w) :=
        hF₀_diffOn.differentiableAt ((isOpen_ball.prod hV).mem_nhds ⟨hsubB hz, hKE_sub (hsub_cb hw)⟩)
      have hpair : HasFDerivAt (fun q : E => (z, q))
          ((0 : E →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ E)) w :=
        (hasFDerivAt_const z w).prod (hasFDerivAt_id w)
      have hcomp := hF_diff.hasFDerivAt.comp w hpair
      have hcomp' : HasFDerivAt (fun q => F₀ (z, q))
          ((fderiv ℝ F₀ (z, w)).comp ((0 : E →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ E))) w := hcomp
      refine ⟨hcomp'.differentiableAt, ?_⟩
      rw [hcomp'.fderiv]
      have hinr : ‖(0 : E →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ E)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.id_apply, Prod.norm_def, norm_zero,
          max_eq_right (norm_nonneg v), one_mul]
      calc ‖(fderiv ℝ F₀ (z, w)).comp ((0 : E →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ E))‖
          ≤ ‖fderiv ℝ F₀ (z, w)‖ * ‖(0 : E →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ E)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ LF₀ * 1 := mul_le_mul ((hLF0 (z, w) ⟨hz, hsub_cb hw⟩).trans (le_max_left _ _))
            hinr (norm_nonneg _) (le_max_right _ _)
        _ = LF₀ := mul_one _
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hslice w hw).1) (fun w hw => (hslice w hw).2)
      (convex_closedBall _ _)
      (mem_closedBall_self hη.le) (by rwa [mem_closedBall, dist_eq_norm])
  · intro z hz; exact (hCu0 z hz).trans (le_max_left _ _)
  · intro z hz y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hu₀_diffOn.differentiableAt (isOpen_ball.mem_nhds (hsubB hw)))
      (fun w hw => (hCu0 w hw).trans (le_max_left _ _))
      (convex_closedBall _ _) hy hz
  · intro z hz y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hpd1_diffOn.differentiableAt (isOpen_ball.mem_nhds (hsubB hw)))
      (fun w hw => (hLu0 w hw).trans (le_max_left _ _))
      (convex_closedBall _ _) hy hz

set_option maxHeartbeats 800000 in
/-- Case 1 (Hofer bubbling): unbounded gradients on `closedBall 0 r₁` yield a contradiction. -/
private lemma case_unbounded
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E} {V : Set E} (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
    (hJ : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    {u₀ : ℂ → E} {F₀ : ℂ × E → E}
    (hu₀V : MapsTo u₀ (ball 0 1) V) (hu₀ : ContDiffOn ℝ ∞ u₀ (ball 0 1))
    (hF₀ : ContDiffOn ℝ ∞ F₀ (ball 0 1 ×ˢ V))
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂1 : r₂ < 1)
    {u : ℕ → ℂ → E} {F : ℕ → ℂ × E → E}
    (huV : ∀ k, MapsTo (u k) (ball 0 1) V)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball 0 1))
    (hF : ∀ k, ContDiffOn ℝ ∞ (F k) (ball 0 1 ×ˢ V))
    (hEq : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ (u k) z I - A (u k z) (fderiv ℝ (u k) z 1) = F k (z, u k z))
    (huc : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, ‖u k z - u₀ z‖ < 1 / ((k : ℝ) + 1))
    (hFc : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ V, ‖p - u₀ z‖ < 1 / ((k : ℝ) + 1) →
      ‖F k (z, p) - F₀ (z, p)‖ < 1 / ((k : ℝ) + 1) ∧
      ‖fderiv ℝ (F k) (z, p) - fderiv ℝ F₀ (z, p)‖ < 1 / ((k : ℝ) + 1))
    (hunb : ∀ M : ℝ, ∃ k, ∃ w ∈ closedBall (0 : ℂ) r₁, M < ‖fderiv ℝ (u k) w‖) :
    False := by
  obtain ⟨η, LA, CF₀, LF₀, Cu₀, _, hη, hLA, hCF₀, hLF₀, hCu₀, _,
    hV_nbhd, hA_lip, hF₀_bd, _, _, hu₀_lip, _⟩ :=
    exists_compact_bounds hV hA hu₀V hu₀ hF₀ (hr₁0.trans hr₁₂) hr₂1
  have hsub2 : closedBall (0 : ℂ) r₂ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₂1
  -- For each j, pick k_j ≥ j and w_j ∈ closedBall 0 r₁ with ‖Du_{k_j}(w_j)‖ > j
  have hstep : ∀ j : ℕ, ∃ k ≥ j, ∃ w ∈ closedBall (0 : ℂ) r₁, (j : ℝ) < ‖fderiv ℝ (u k) w‖ := by
    intro j
    have hbd_each : ∀ i : ℕ, ∃ B : ℝ, ∀ w ∈ closedBall (0 : ℂ) r₁, ‖fderiv ℝ (u i) w‖ ≤ B := by
      intro i
      exact (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
        (((hu i).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono
          (closedBall_subset_ball (hr₁₂.trans hr₂1)))
    choose B hB using hbd_each
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨k, w, hw, hgt⟩ := hunb 0
      exact ⟨k, Nat.zero_le k, w, hw, by simpa using hgt⟩
    · have hne : (Finset.range j).Nonempty := ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hj0)⟩
      let M' : ℝ := max (j : ℝ) ((Finset.range j).sup' hne B)
      obtain ⟨k, w, hw, hgt⟩ := hunb M'
      have hkj : j ≤ k := by
        by_contra hlt
        push_neg at hlt
        have hle1 : ‖fderiv ℝ (u k) w‖ ≤ B k := hB k w hw
        have hle2 : B k ≤ (Finset.range j).sup' hne B :=
          Finset.le_sup' B (Finset.mem_range.2 hlt)
        have hle3 : (Finset.range j).sup' hne B ≤ M' := le_max_right _ _
        linarith
      exact ⟨k, hkj, w, hw, lt_of_le_of_lt (le_max_left _ _) hgt⟩
  choose kj hkj wj hwj hDuw using hstep
  -- Apply Hofer point-picking on closedBall 0 r₂ for each j
  set d : ℝ := (r₂ - r₁) / 4
  have hd : 0 < d := by dsimp only [d]; linarith
  haveI : CompleteSpace (closedBall (0 : ℂ) r₂) :=
    (isCompact_closedBall (0 : ℂ) r₂).isComplete.completeSpace_coe
  have hhofer : ∀ j : ℕ, ∃ (ε' : ℝ) (x : ℂ),
      0 < ε' ∧ ε' ≤ d ∧ x ∈ closedBall (0 : ℂ) r₂ ∧
      dist x (wj j) ≤ 2 * d ∧
      d * ‖fderiv ℝ (u (kj j)) (wj j)‖ ≤ ε' * ‖fderiv ℝ (u (kj j)) x‖ ∧
      ∀ y, dist y x ≤ ε' →
        y ∈ closedBall (0 : ℂ) r₂ ∧
        ‖fderiv ℝ (u (kj j)) y‖ ≤ 2 * ‖fderiv ℝ (u (kj j)) x‖ := by
    intro j
    have hwj2 : wj j ∈ closedBall (0 : ℂ) r₂ := closedBall_subset_closedBall hr₁₂.le (hwj j)
    have hFc_j : Continuous fun y : closedBall (0 : ℂ) r₂ => ‖fderiv ℝ (u (kj j)) y.1‖ :=
      continuous_norm.comp
        (((hu (kj j)).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub2).restrict
    obtain ⟨ε', hε'0, x', hε'd, hdist, hprod, hloc⟩ :=
      hofer (⟨wj j, hwj2⟩ : closedBall (0 : ℂ) r₂) d hd hFc_j (fun _ => norm_nonneg _)
    refine ⟨ε', x'.1, hε'0, hε'd, x'.2, hdist, hprod, fun y hy => ?_⟩
    have hy2 : y ∈ closedBall (0 : ℂ) r₂ := by
      rw [mem_closedBall]
      have h1 : dist y 0 ≤ dist y x'.1 + dist x'.1 0 := dist_triangle y x'.1 0
      have h2 : dist x'.1 0 ≤ dist x'.1 (wj j) + dist (wj j) 0 := dist_triangle x'.1 (wj j) 0
      have hd1 : dist x'.1 (wj j) ≤ 2 * d := hdist
      have hd2 : dist (wj j) 0 ≤ r₁ := by simpa [mem_closedBall] using hwj j
      dsimp only [d] at hd1 hε'd
      linarith
    exact ⟨hy2, hloc ⟨y, hy2⟩ (by show dist x'.1 y ≤ ε'; rwa [dist_comm])⟩
  choose εj xj hεj0 hεjd hxj2 hdistj hprodj hlocj using hhofer
  -- Extract convergent subsequence xj (φ m) → x_lim ∈ closedBall 0 r₂
  obtain ⟨x_lim, hx_lim, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) r₂).tendsto_subseq hxj2
  have hx_limV : u₀ x_lim ∈ V := hu₀V (hsub2 hx_lim)
  obtain ⟨n, e, he⟩ := exists_complex_coords (A (u₀ x_lim)) (hJ (u₀ x_lim) hx_limV)
  obtain ⟨ε₁, C₁, hε₁, hC₁, hloc_est⟩ := local_dbar_c1_bound n
  -- Abbreviations for sequence along φ
  let L : ℕ → ℝ := fun m => ‖fderiv ℝ (u (kj (φ m))) (xj (φ m))‖
  let δ : ℕ → ℝ := fun m => 1 / ((kj (φ m) : ℝ) + 1)
  have hL_ge : ∀ m, (φ m : ℝ) < L m := fun m => by
    have h1 : d * (φ m : ℝ) < d * ‖fderiv ℝ (u (kj (φ m))) (wj (φ m))‖ :=
      mul_lt_mul_of_pos_left (hDuw (φ m)) hd
    have h2 : d * ‖fderiv ℝ (u (kj (φ m))) (wj (φ m))‖ ≤ εj (φ m) * L m := hprodj (φ m)
    have h3 : εj (φ m) * L m ≤ d * L m :=
      mul_le_mul_of_nonneg_right (hεjd (φ m)) (norm_nonneg _)
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 (h2.trans h3)) hd.le
  have hL_tend : Tendsto (fun m => (L m)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_atTop_mono (fun m => (hL_ge m).le)
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hkj_tend : Tendsto (fun m => (kj (φ m) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.cast_le.2 (hkj (φ m)))
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have h1 : Tendsto (fun m => ((kj (φ m) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hkj_tend)
    simpa [δ, one_div] using h1
  have hu₀_tend : Tendsto (fun m => ‖u₀ (xj (φ m)) - u₀ x_lim‖) atTop (𝓝 0) := by
    have hc : ContinuousAt u₀ x_lim := (hu₀.contDiffAt (isOpen_ball.mem_nhds (hsub2 hx_lim))).continuousAt
    have ht : Tendsto (fun m => u₀ (xj (φ m)) - u₀ x_lim) atTop (𝓝 (u₀ x_lim - u₀ x_lim)) :=
      (hc.tendsto.comp hφ_tend).sub tendsto_const_nhds
    simpa [sub_self] using ht.norm
  -- Constants for bounds
  set Ce : ℝ := ‖(e : E →L[ℝ] Cn n)‖ * ‖(e.symm : Cn n →L[ℝ] E)‖
  set Lb : ℝ := 2 * Ce * LA
  set Lw : ℝ := 2 * ‖(e : E →L[ℝ] Cn n)‖
  set LR : ℝ := 3 * ‖(e : E →L[ℝ] Cn n)‖ * (LF₀ + 1)
  let ab : ℕ → ℝ := fun m => Ce * LA * (δ m + 3 * Cu₀ * (L m)⁻¹ + ‖u₀ (xj (φ m)) - u₀ x_lim‖)
  let aw : ℕ → ℝ := fun m => ‖(e : E →L[ℝ] Cn n)‖ * (δ m + 3 * Cu₀ * (L m)⁻¹)
  let aR : ℕ → ℝ := fun m => (L m)⁻¹ * ‖(e : E →L[ℝ] Cn n)‖ * (1 + CF₀)
  have hab_tend : Tendsto ab atTop (𝓝 0) := by
    have h0 : Tendsto (fun m => δ m + 3 * Cu₀ * (L m)⁻¹ + ‖u₀ (xj (φ m)) - u₀ x_lim‖) atTop (𝓝 0) := by
      simpa using (hδ_tend.add (hL_tend.const_mul (3 * Cu₀))).add hu₀_tend
    simpa [ab] using h0.const_mul (Ce * LA)
  have haw_tend : Tendsto aw atTop (𝓝 0) := by
    have h0 : Tendsto (fun m => δ m + 3 * Cu₀ * (L m)⁻¹) atTop (𝓝 0) := by
      simpa using hδ_tend.add (hL_tend.const_mul (3 * Cu₀))
    simpa [aw] using h0.const_mul ‖(e : E →L[ℝ] Cn n)‖
  have haR_tend : Tendsto aR atTop (𝓝 0) := by
    simpa [aR] using (hL_tend.mul_const ‖(e : E →L[ℝ] Cn n)‖).mul_const (1 + CF₀)
  have hrtb_tend : Tendsto (fun m => Real.sqrt (ab m * (ab m + Lb))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m => ab m * (ab m + Lb)) atTop (𝓝 0) := by
      simpa using hab_tend.mul (hab_tend.add tendsto_const_nhds)
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h0
  have hRHS_tend : Tendsto (fun m =>
      ‖(e.symm : Cn n →L[ℝ] E)‖ *
        (C₁ * (aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
          Real.sqrt (aR m * (aR m + LR))))) atTop (𝓝 0) := by
    have hrtw : Tendsto (fun m => Real.sqrt (aw m * (aw m + Lw))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => aw m * (aw m + Lw)) atTop (𝓝 0) := by
        simpa using haw_tend.mul (haw_tend.add tendsto_const_nhds)
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hrtr : Tendsto (fun m => Real.sqrt (aR m * (aR m + LR))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => aR m * (aR m + LR)) atTop (𝓝 0) := by
        simpa using haR_tend.mul (haR_tend.add tendsto_const_nhds)
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hsum : Tendsto (fun m => aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
        Real.sqrt (aR m * (aR m + LR))) atTop (𝓝 0) := by
      simpa using ((haw_tend.add haR_tend).add hrtw).add hrtr
    simpa using (hsum.const_mul C₁).const_mul ‖(e.symm : Cn n →L[ℝ] E)‖
  -- Pick a single large m where all smallness conditions hold
  have hev_L1 : ∀ᶠ m in atTop, (1 : ℝ) ≤ L m :=
    (tendsto_atTop_mono (fun m => (hL_ge m).le)
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)).eventually_ge_atTop 1
  have hev_R4 : ∀ᶠ m in atTop, 4 ≤ d * (φ m : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).const_mul_atTop hd).eventually_ge_atTop 4
  have hev_η : ∀ᶠ m in atTop, δ m + 3 * Cu₀ * (L m)⁻¹ + ‖u₀ (xj (φ m)) - u₀ x_lim‖ < η :=
    (show Tendsto (fun m => δ m + 3 * Cu₀ * (L m)⁻¹ + ‖u₀ (xj (φ m)) - u₀ x_lim‖) atTop (𝓝 0) by
      simpa using (hδ_tend.add (hL_tend.const_mul (3 * Cu₀))).add hu₀_tend).eventually
      (gt_mem_nhds hη)
  have hev_δ1 : ∀ᶠ m in atTop, δ m < 1 := hδ_tend.eventually (gt_mem_nhds one_pos)
  have hev_ab : ∀ᶠ m in atTop, ab m ≤ ε₁ :=
    (hab_tend.eventually (gt_mem_nhds hε₁)).mono fun _ h => h.le
  have hev_rtb : ∀ᶠ m in atTop, Real.sqrt (ab m * (ab m + Lb)) ≤ ε₁ :=
    (hrtb_tend.eventually (gt_mem_nhds hε₁)).mono fun _ h => h.le
  have hev_RHS : ∀ᶠ m in atTop,
      ‖(e.symm : Cn n →L[ℝ] E)‖ *
        (C₁ * (aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
          Real.sqrt (aR m * (aR m + LR)))) < 1 :=
    hRHS_tend.eventually (gt_mem_nhds one_pos)
  obtain ⟨m, hL1, hR4, hηm, hδ1, habm, hrtbm, hRHSm⟩ :=
    (hev_L1.and (hev_R4.and (hev_η.and (hev_δ1.and (hev_ab.and (hev_rtb.and hev_RHS)))))).exists
  -- Set up rescaled map w, Ae, R at this index m
  set k := kj (φ m)
  set x := xj (φ m)
  set Lm := L m
  set δm := δ m
  have hLm_pos : 0 < Lm := lt_of_lt_of_le one_pos hL1
  have hδm_pos : 0 < δm := by positivity
  have h4_le_ε : 4 * Lm⁻¹ ≤ εj (φ m) := by
    have h1 : 4 ≤ εj (φ m) * Lm := by
      have h2 : d * (φ m : ℝ) < d * ‖fderiv ℝ (u k) (wj (φ m))‖ :=
        mul_lt_mul_of_pos_left (hDuw (φ m)) hd
      linarith [hprodj (φ m)]
    rwa [mul_inv_le_iff₀ hLm_pos]
  have hmap4 : ∀ ζ ∈ ball (0 : ℂ) 4,
      dist (x + Lm⁻¹ • ζ) x ≤ εj (φ m) ∧
      x + Lm⁻¹ • ζ ∈ closedBall (0 : ℂ) r₂ ∧
      ‖fderiv ℝ (u k) (x + Lm⁻¹ • ζ)‖ ≤ 2 * Lm := by
    intro ζ hζ
    have hdist : dist (x + Lm⁻¹ • ζ) x ≤ εj (φ m) := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hζ4 : ‖ζ‖ < 4 := by rwa [mem_ball_zero_iff] at hζ
      exact (mul_le_mul_of_nonneg_left hζ4.le (by positivity)).trans (by linarith)
    exact ⟨hdist, hlocj (φ m) (x + Lm⁻¹ • ζ) hdist⟩
  have hmap3 : ∀ ζ ∈ closedBall (0 : ℂ) 3,
      x + Lm⁻¹ • ζ ∈ closedBall (0 : ℂ) r₂ ∧
      ‖fderiv ℝ (u k) (x + Lm⁻¹ • ζ)‖ ≤ 2 * Lm := fun ζ hζ =>
    (hmap4 ζ (closedBall_subset_ball (by norm_num) hζ)).2
  let w : ℂ → Cn n := fun ζ => e (u k (x + Lm⁻¹ • ζ) - u₀ x)
  let Ae : ℂ → Cn n →L[ℝ] Cn n := fun ζ =>
    (e : E →L[ℝ] Cn n).comp ((A (u k (x + Lm⁻¹ • ζ))).comp (e.symm : Cn n →L[ℝ] E))
  let R : ℂ → Cn n := fun ζ => Lm⁻¹ • e (F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)))
  -- Verify ContDiffOn 1 w (ball 0 4)
  have hw_cd : ContDiffOn ℝ 1 w (ball (0 : ℂ) 4) := by
    have haff : ContDiffOn ℝ 1 (fun ζ : ℂ => x + Lm⁻¹ • ζ) (ball (0 : ℂ) 4) :=
      (contDiff_const.add (contDiff_id.const_smul Lm⁻¹)).contDiffOn.of_le one_le_infty
    have huk : ContDiffOn ℝ 1 (u k) (ball (0 : ℂ) 1) := (hu k).of_le one_le_infty
    have h1 : ContDiffOn ℝ 1 (fun ζ => u k (x + Lm⁻¹ • ζ) - u₀ x) (ball (0 : ℂ) 4) :=
      (huk.comp haff (fun ζ hζ => hsub2 (hmap4 ζ hζ).2.1)).sub contDiffOn_const
    exact (e.contDiff.of_le one_le_infty).comp_contDiffOn h1
  -- Verify derivative of w on ball 0 4
  have hdw : ∀ ζ ∈ ball (0 : ℂ) 4,
      fderiv ℝ w ζ = Lm⁻¹ • (e : E →L[ℝ] Cn n).comp (fderiv ℝ (u k) (x + Lm⁻¹ • ζ)) := by
    intro ζ hζ
    have hdiff : DifferentiableAt ℝ (u k) (x + Lm⁻¹ • ζ) :=
      ((hu k).contDiffAt (isOpen_ball.mem_nhds (hsub2 (hmap4 ζ hζ).2.1))).differentiableAt one_le_infty
    have hfd := hasFDerivAt_rescale (e : E →L[ℝ] Cn n) (u k) x Lm⁻¹ (e (u₀ x)) ζ hdiff
    have heq_w : w = fun ξ => e (u k (x + Lm⁻¹ • ξ)) - e (u₀ x) := by
      funext ξ; exact map_sub e _ _
    rw [heq_w]
    exact hfd.fderiv
  -- Verify PDE for w on closedBall 0 3
  have hw_eq : ∀ ζ ∈ closedBall (0 : ℂ) 3, pd I w ζ - Ae ζ (pd 1 w ζ) = R ζ := by
    intro ζ hζ
    have hζ4 : ζ ∈ ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num) hζ
    have hmem1 : x + Lm⁻¹ • ζ ∈ ball (0 : ℂ) 1 := hsub2 (hmap3 ζ hζ).1
    simp only [pd, hdw ζ hζ4, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      Ae, R, ContinuousLinearEquiv.coe_coe, map_smul, e.symm_apply_apply]
    rw [← smul_sub, ← map_sub, hEq k (x + Lm⁻¹ • ζ) hmem1]
  -- Verify bounds for w, devI ∘ Ae, R on closedBall 0 3
  have hwb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖w ζ‖ ≤ aw m := by
    intro ζ hζ
    have hy2 := (hmap3 ζ hζ).1
    have h1 : ‖u k (x + Lm⁻¹ • ζ) - u₀ x‖ ≤ δm + 3 * Cu₀ * Lm⁻¹ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (u k (x + Lm⁻¹ • ζ))
        (u₀ (x + Lm⁻¹ • ζ)) (u₀ x)
      have hc1 : ‖u k (x + Lm⁻¹ • ζ) - u₀ (x + Lm⁻¹ • ζ)‖ < δm := huc k _ (hsub2 hy2)
      have hc2 : ‖u₀ (x + Lm⁻¹ • ζ) - u₀ x‖ ≤ Cu₀ * ‖(x + Lm⁻¹ • ζ) - x‖ :=
        hu₀_lip _ hy2 x (hxj2 (φ m))
      have hζ3 : ‖ζ‖ ≤ 3 := by simpa [mem_closedBall, dist_zero_right] using hζ
      have hnorm : ‖(x + Lm⁻¹ • ζ) - x‖ ≤ 3 * Lm⁻¹ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hζ3 (inv_nonneg.2 hLm_pos.le)]
      have hc2' : Cu₀ * ‖(x + Lm⁻¹ • ζ) - x‖ ≤ 3 * Cu₀ * Lm⁻¹ := by
        have := mul_le_mul_of_nonneg_left hnorm hCu₀; linarith
      linarith
    exact ((e : E →L[ℝ] Cn n).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hwl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖w ζ - w ξ‖ ≤ Lw * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hw_cd.contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hz))).differentiableAt le_rfl)
      (fun z hz => ?_) (convex_closedBall _ _) hξ hζ
    rw [hdw z (closedBall_subset_ball (by norm_num) hz), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc Lm⁻¹ * ‖(e : E →L[ℝ] Cn n).comp (fderiv ℝ (u k) (x + Lm⁻¹ • z))‖
        ≤ Lm⁻¹ * (‖(e : E →L[ℝ] Cn n)‖ * ‖fderiv ℝ (u k) (x + Lm⁻¹ • z)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ Lm⁻¹ * (‖(e : E →L[ℝ] Cn n)‖ * (2 * Lm)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmap3 z hz).2 (norm_nonneg _)) (by positivity)
      _ = Lw := by dsimp only [Lw]; field_simp [hLm_pos.ne']; ring
  have hu_near_x_lim : ∀ ζ ∈ closedBall (0 : ℂ) 3,
      ‖u k (x + Lm⁻¹ • ζ) - u₀ x_lim‖ ≤ δm + 3 * Cu₀ * Lm⁻¹ + ‖u₀ x - u₀ x_lim‖ := by
    intro ζ hζ
    have hy2 := (hmap3 ζ hζ).1
    have hc1 : ‖u k (x + Lm⁻¹ • ζ) - u₀ (x + Lm⁻¹ • ζ)‖ < δm := huc k _ (hsub2 hy2)
    have hc2 : ‖u₀ (x + Lm⁻¹ • ζ) - u₀ x‖ ≤ Cu₀ * ‖(x + Lm⁻¹ • ζ) - x‖ :=
      hu₀_lip _ hy2 x (hxj2 (φ m))
    have hζ3 : ‖ζ‖ ≤ 3 := by simpa [mem_closedBall, dist_zero_right] using hζ
    have hnorm : ‖(x + Lm⁻¹ • ζ) - x‖ ≤ 3 * Lm⁻¹ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLm_pos.le)]
      calc Lm⁻¹ * ‖ζ‖ ≤ Lm⁻¹ * 3 := mul_le_mul_of_nonneg_left hζ3 (inv_nonneg.2 hLm_pos.le)
        _ = 3 * Lm⁻¹ := mul_comm _ _
    have hc2' : ‖u₀ (x + Lm⁻¹ • ζ) - u₀ x‖ ≤ 3 * Cu₀ * Lm⁻¹ :=
      hc2.trans ((mul_le_mul_of_nonneg_left hnorm hCu₀).trans_eq (by ring))
    calc ‖u k (x + Lm⁻¹ • ζ) - u₀ x_lim‖
        ≤ ‖u k (x + Lm⁻¹ • ζ) - u₀ x‖ + ‖u₀ x - u₀ x_lim‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (‖u k (x + Lm⁻¹ • ζ) - u₀ (x + Lm⁻¹ • ζ)‖ + ‖u₀ (x + Lm⁻¹ • ζ) - u₀ x‖) +
            ‖u₀ x - u₀ x_lim‖ :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ ≤ (δm + 3 * Cu₀ * Lm⁻¹) + ‖u₀ x - u₀ x_lim‖ :=
          add_le_add_right (add_le_add hc1.le hc2') _
      _ = δm + 3 * Cu₀ * Lm⁻¹ + ‖u₀ x - u₀ x_lim‖ := by ring
  have hbb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖devI (Ae ζ)‖ ≤ ab m := by
    intro ζ hζ
    have hzero := devI_conj_eq_zero (A (u₀ x_lim)) e he
    rw [← sub_zero (devI (Ae ζ)), ← hzero]
    refine (norm_devI_conj_sub e _ _).trans ?_
    have hdist_x_lim : ‖u k (x + Lm⁻¹ • ζ) - u₀ x_lim‖ ≤ η := (hu_near_x_lim ζ hζ).trans hηm.le
    have hAl : ‖A (u k (x + Lm⁻¹ • ζ)) - A (u₀ x_lim)‖ ≤ LA * ‖u k (x + Lm⁻¹ • ζ) - u₀ x_lim‖ :=
      hA_lip x_lim hx_lim _ (u₀ x_lim) hdist_x_lim (by simp [hη.le])
    calc Ce * ‖A (u k (x + Lm⁻¹ • ζ)) - A (u₀ x_lim)‖
        ≤ Ce * (LA * ‖u k (x + Lm⁻¹ • ζ) - u₀ x_lim‖) :=
          mul_le_mul_of_nonneg_left hAl (by positivity)
      _ ≤ Ce * (LA * (δm + 3 * Cu₀ * Lm⁻¹ + ‖u₀ x - u₀ x_lim‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_near_x_lim ζ hζ) hLA) (by positivity)
      _ = ab m := by ring
  have hbl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖devI (Ae ζ) - devI (Ae ξ)‖ ≤ Lb * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    refine (norm_devI_conj_sub e _ _).trans ?_
    have hAl : ‖A (u k (x + Lm⁻¹ • ζ)) - A (u k (x + Lm⁻¹ • ξ))‖ ≤
        LA * ‖u k (x + Lm⁻¹ • ζ) - u k (x + Lm⁻¹ • ξ)‖ :=
      hA_lip x_lim hx_lim _ _ ((hu_near_x_lim ζ hζ).trans hηm.le) ((hu_near_x_lim ξ hξ).trans hηm.le)
    have hul : ‖u k (x + Lm⁻¹ • ζ) - u k (x + Lm⁻¹ • ξ)‖ ≤ 2 * ‖ζ - ξ‖ := by
      have hfd_u : ∀ z ∈ closedBall (0 : ℂ) 3,
          DifferentiableAt ℝ (fun t => u k (x + Lm⁻¹ • t)) z ∧
          ‖fderiv ℝ (fun t => u k (x + Lm⁻¹ • t)) z‖ ≤ 2 := by
        intro z hz
        have hdiff : DifferentiableAt ℝ (u k) (x + Lm⁻¹ • z) :=
          ((hu k).differentiableOn one_le_infty).differentiableAt
            (isOpen_ball.mem_nhds (hsub2 (hmap3 z hz).1))
        have haff : HasFDerivAt (fun t : ℂ => x + Lm⁻¹ • t) (Lm⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
          ((hasFDerivAt_id z).const_smul Lm⁻¹).const_add x
        have hcomp' : HasFDerivAt (fun t => u k (x + Lm⁻¹ • t))
            ((fderiv ℝ (u k) (x + Lm⁻¹ • z)).comp (Lm⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
          hdiff.hasFDerivAt.comp z haff
        refine ⟨hcomp'.differentiableAt, ?_⟩
        rw [hcomp'.fderiv]
        have heq : (fderiv ℝ (u k) (x + Lm⁻¹ • z)).comp (Lm⁻¹ • ContinuousLinearMap.id ℝ ℂ) =
            Lm⁻¹ • fderiv ℝ (u k) (x + Lm⁻¹ • z) := by ext v; simp [map_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc Lm⁻¹ * ‖fderiv ℝ (u k) (x + Lm⁻¹ • z)‖ ≤ Lm⁻¹ * (2 * Lm) :=
              mul_le_mul_of_nonneg_left (hmap3 z hz).2 (by positivity)
          _ = 2 := by field_simp [hLm_pos.ne']
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hfd_u z hz).1) (fun z hz => (hfd_u z hz).2)
        (convex_closedBall _ _) hξ hζ
    calc Ce * ‖A (u k (x + Lm⁻¹ • ζ)) - A (u k (x + Lm⁻¹ • ξ))‖
        ≤ Ce * (LA * (2 * ‖ζ - ξ‖)) :=
          mul_le_mul_of_nonneg_left (hAl.trans (mul_le_mul_of_nonneg_left hul hLA)) (by positivity)
      _ = Lb * ‖ζ - ξ‖ := by ring
  have hRb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖R ζ‖ ≤ aR m := by
    intro ζ hζ
    have hy2 := (hmap3 ζ hζ).1
    have hy1 : x + Lm⁻¹ • ζ ∈ ball (0 : ℂ) 1 := hsub2 hy2
    have huδ : ‖u k (x + Lm⁻¹ • ζ) - u₀ (x + Lm⁻¹ • ζ)‖ < δm := huc k _ hy1
    have huη : ‖u k (x + Lm⁻¹ • ζ) - u₀ (x + Lm⁻¹ • ζ)‖ ≤ η := by
      have h0 : 0 ≤ 3 * Cu₀ * Lm⁻¹ := by positivity
      linarith [norm_nonneg (u₀ x - u₀ x_lim)]
    have hF1 := (hFc k _ hy1 _ (huV k hy1) huδ).1
    have hF2 := (hF₀_bd _ hy2 _ huη).1
    have hFn : ‖F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ))‖ ≤ 1 + CF₀ := by
      have htri : ‖F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ))‖ ≤
          ‖F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)) - F₀ (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ))‖ +
          ‖F₀ (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ))‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)) - F₀ (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)))
          (F₀ (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)))
      linarith
    simp only [R, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLm_pos.le)]
    calc Lm⁻¹ * ‖e (F k (x + Lm⁻¹ • ζ, u k (x + Lm⁻¹ • ζ)))‖
        ≤ Lm⁻¹ * (‖(e : E →L[ℝ] Cn n)‖ * (1 + CF₀)) :=
          mul_le_mul_of_nonneg_left
            (((e : E →L[ℝ] Cn n).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hFn (norm_nonneg _))) (by positivity)
      _ = aR m := by ring
  have hRl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖R ζ - R ξ‖ ≤ LR * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    have hfd_R : ∀ z ∈ closedBall (0 : ℂ) 3, DifferentiableAt ℝ R z ∧ ‖fderiv ℝ R z‖ ≤ LR := by
      intro z hz
      set y := x + Lm⁻¹ • z
      have hy2 : y ∈ closedBall (0 : ℂ) r₂ := (hmap3 z hz).1
      have hy1 : y ∈ ball (0 : ℂ) 1 := hsub2 hy2
      have hdiff_u : DifferentiableAt ℝ (u k) y :=
        ((hu k).differentiableOn one_le_infty).differentiableAt (isOpen_ball.mem_nhds hy1)
      have hdiff_F : DifferentiableAt ℝ (F k) (y, u k y) :=
        ((hF k).differentiableOn one_le_infty).differentiableAt
          ((isOpen_ball.prod hV).mem_nhds ⟨hy1, huV k hy1⟩)
      have hdiff_comp : DifferentiableAt ℝ (fun t => F k (t, u k t)) y :=
        hdiff_F.comp y (differentiableAt_id.prod hdiff_u)
      have hfd := hasFDerivAt_rescale (Lm⁻¹ • (e : E →L[ℝ] Cn n))
        (fun t => F k (t, u k t)) x Lm⁻¹ 0 z hdiff_comp
      have heq_R : R = fun ξ => (Lm⁻¹ • (e : E →L[ℝ] Cn n)) (F k (x + Lm⁻¹ • ξ, u k (x + Lm⁻¹ • ξ))) - 0 := by
        funext ξ; simp [R]
      rw [heq_R]
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      have huδ : ‖u k y - u₀ y‖ < δm := huc k y hy1
      have huη : ‖u k y - u₀ y‖ ≤ η := by
        have h0 : 0 ≤ 3 * Cu₀ * Lm⁻¹ := by positivity
        linarith [norm_nonneg (u₀ x - u₀ x_lim)]
      have hdF_bd : ‖fderiv ℝ (F k) (y, u k y)‖ ≤ LF₀ + 1 := by
        have h1 := (hFc k y hy1 _ (huV k hy1) huδ).2
        have h2 := (hF₀_bd y hy2 _ huη).2
        have h3 : ‖fderiv ℝ (F k) (y, u k y)‖ ≤
            ‖fderiv ℝ (F k) (y, u k y) - fderiv ℝ F₀ (y, u k y)‖ + ‖fderiv ℝ F₀ (y, u k y)‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (fderiv ℝ (F k) (y, u k y) - fderiv ℝ F₀ (y, u k y)) (fderiv ℝ F₀ (y, u k y))
        linarith
      have hcomp_bd : ‖fderiv ℝ (fun t => F k (t, u k t)) y‖ ≤ (LF₀ + 1) * (1 + 2 * Lm) :=
        (norm_prod_fderiv_le hdiff_F hdiff_u).trans
          (mul_le_mul hdF_bd (add_le_add_left (hmap3 z hz).2 1) (by positivity) (by positivity))
      have hinv_le1 : Lm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      calc ‖Lm⁻¹ • (Lm⁻¹ • (e : E →L[ℝ] Cn n)).comp (fderiv ℝ (fun t => F k (t, u k t)) y)‖
          = Lm⁻¹ * ‖(Lm⁻¹ • (e : E →L[ℝ] Cn n)).comp (fderiv ℝ (fun t => F k (t, u k t)) y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ Lm⁻¹ * (‖Lm⁻¹ • (e : E →L[ℝ] Cn n)‖ * ‖fderiv ℝ (fun t => F k (t, u k t)) y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ = Lm⁻¹ * (Lm⁻¹ * ‖(e : E →L[ℝ] Cn n)‖ * ‖fderiv ℝ (fun t => F k (t, u k t)) y‖) := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ Lm⁻¹ * (Lm⁻¹ * ‖(e : E →L[ℝ] Cn n)‖ * ((LF₀ + 1) * (1 + 2 * Lm))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcomp_bd (by positivity)) (by positivity)
        _ = Lm⁻¹ * ‖(e : E →L[ℝ] Cn n)‖ * (LF₀ + 1) * (Lm⁻¹ + 2) := by
            field_simp [hLm_pos.ne']; ring
        _ ≤ 1 * ‖(e : E →L[ℝ] Cn n)‖ * (LF₀ + 1) * (1 + 2) := by
            have h1 : Lm⁻¹ * ‖(e : E →L[ℝ] Cn n)‖ * (LF₀ + 1) ≤
                1 * ‖(e : E →L[ℝ] Cn n)‖ * (LF₀ + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _)) (by positivity)
            exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = LR := by ring
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hfd_R z hz).1) (fun z hz => (hfd_R z hz).2)
      (convex_closedBall _ _) hξ hζ
  -- Apply local_dbar_c1_bound
  have hest := hloc_est w R Ae (aw m) Lw (ab m) Lb (aR m) LR
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hw_cd hw_eq hwb hwl hbb hbl hRb hRl habm hrtbm
  -- Lower bound ‖fderiv ℝ w 0‖ via Lm = ‖fderiv ℝ (u k) x‖
  have hdw0 : fderiv ℝ w 0 = Lm⁻¹ • (e : E →L[ℝ] Cn n).comp (fderiv ℝ (u k) x) := by
    simpa using hdw 0 (mem_ball_self (by norm_num))
  have hrecover : Lm⁻¹ • fderiv ℝ (u k) x = (e.symm : Cn n →L[ℝ] E).comp (fderiv ℝ w 0) := by
    rw [hdw0]; ext v; simp [map_smul]
  have hone : (1 : ℝ) ≤ ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖fderiv ℝ w 0‖ := by
    calc (1 : ℝ) = Lm⁻¹ * Lm := (inv_mul_cancel₀ hLm_pos.ne').symm
      _ = ‖Lm⁻¹ • fderiv ℝ (u k) x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = ‖(e.symm : Cn n →L[ℝ] E).comp (fderiv ℝ w 0)‖ := by rw [hrecover]
      _ ≤ ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖fderiv ℝ w 0‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
  have hcontr : (1 : ℝ) < 1 :=
    lt_of_le_of_lt (hone.trans (mul_le_mul_of_nonneg_left hest (norm_nonneg _))) hRHSm
  exact lt_irrefl 1 hcontr

set_option maxHeartbeats 800000 in
/-- Case 2 (Uniform gradient bound): bounded gradients on `closedBall 0 r₁` yield a contradiction. -/
private lemma case_bounded
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E} {V : Set E} (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
    (hJ : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    {u₀ : ℂ → E} {F₀ : ℂ × E → E}
    (hu₀V : MapsTo u₀ (ball 0 1) V) (hu₀ : ContDiffOn ℝ ∞ u₀ (ball 0 1))
    (hF₀ : ContDiffOn ℝ ∞ F₀ (ball 0 1 ×ˢ V))
    (hEq₀ : ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ u₀ z I - A (u₀ z) (fderiv ℝ u₀ z 1) = F₀ (z, u₀ z))
    {r r₁ ε M : ℝ} (hr0 : 0 < r) (hrr₁ : r < r₁) (hr₁1 : r₁ < 1) (hε : 0 < ε) (hM0 : 0 ≤ M)
    {u : ℕ → ℂ → E} {F : ℕ → ℂ × E → E} {zk : ℕ → ℂ}
    (huV : ∀ k, MapsTo (u k) (ball 0 1) V)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball 0 1))
    (hF : ∀ k, ContDiffOn ℝ ∞ (F k) (ball 0 1 ×ˢ V))
    (hEq : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ (u k) z I - A (u k z) (fderiv ℝ (u k) z 1) = F k (z, u k z))
    (huc : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, ‖u k z - u₀ z‖ < 1 / ((k : ℝ) + 1))
    (hFc : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ V, ‖p - u₀ z‖ < 1 / ((k : ℝ) + 1) →
      ‖F k (z, p) - F₀ (z, p)‖ < 1 / ((k : ℝ) + 1) ∧
      ‖fderiv ℝ (F k) (z, p) - fderiv ℝ F₀ (z, p)‖ < 1 / ((k : ℝ) + 1))
    (hzk : ∀ k, zk k ∈ ball (0 : ℂ) r)
    (hfar : ∀ k, ε ≤ ‖fderiv ℝ (u k) (zk k) - fderiv ℝ u₀ (zk k)‖)
    (hbd : ∀ k, ∀ z ∈ closedBall (0 : ℂ) r₁, ‖fderiv ℝ (u k) z‖ ≤ M) :
    False := by
  obtain ⟨η, LA, _, LF₀, Cu₀, Lu₀, hη, hLA, _, hLF₀, hCu₀, hLu₀,
    _, hA_lip, hF₀_bd, hF₀_lip, hCu₀_bd, hu₀_lip, hLu₀_lip⟩ :=
    exists_compact_bounds hV hA hu₀V hu₀ hF₀ (hr0.trans hrr₁) hr₁1
  have hsub1 : closedBall (0 : ℂ) r₁ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₁1
  -- Extract convergent subsequence zk (φ m) → z_lim ∈ closedBall 0 r
  have hzk_cb : ∀ k, zk k ∈ closedBall (0 : ℂ) r := fun k => ball_subset_closedBall (hzk k)
  obtain ⟨z_lim, hz_lim, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hzk_cb
  have hz_lim1 : z_lim ∈ closedBall (0 : ℂ) r₁ := closedBall_subset_closedBall hrr₁.le hz_lim
  have hz_limV : u₀ z_lim ∈ V := hu₀V (hsub1 hz_lim1)
  obtain ⟨n, e, he⟩ := exists_complex_coords (A (u₀ z_lim)) (hJ (u₀ z_lim) hz_limV)
  obtain ⟨ε₁, C₁, hε₁, hC₁, hloc_est⟩ := local_dbar_c1_bound n
  -- Choose a fixed small scale ρ > 0
  set Ce : ℝ := ‖(e : E →L[ℝ] Cn n)‖ * ‖(e.symm : Cn n →L[ℝ] E)‖
  set K_b : ℝ := Ce * LA * (3 * Cu₀ + M) + 1
  have hKb_pos : 0 < K_b := by positivity
  obtain ⟨ρ, hρ_pos, hρ_ball, hρ_η, hρ_b⟩ : ∃ ρ : ℝ,
      0 < ρ ∧ 4 * ρ ≤ (r₁ - r) / 2 ∧ 3 * Cu₀ * ρ ≤ η / 2 ∧ K_b * ρ ≤ ε₁ / 4 := by
    let ρ₀ : ℝ := min ((r₁ - r) / 8) (min (η / (6 * Cu₀ + 1)) (ε₁ / (4 * K_b)))
    have hρ₀ : 0 < ρ₀ := lt_min (div_pos (sub_pos.2 hrr₁) (by norm_num))
      (lt_min (div_pos hη (by positivity)) (div_pos hε₁ (by positivity)))
    refine ⟨ρ₀, hρ₀, ?_, ?_, ?_⟩
    · have : ρ₀ ≤ (r₁ - r) / 8 := min_le_left _ _
      linarith
    · have h1 : ρ₀ ≤ η / (6 * Cu₀ + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : 0 < 6 * Cu₀ + 1 := by positivity
      have h3 : (6 * Cu₀ + 1) * ρ₀ ≤ η := by rwa [le_div_iff₀' h2] at h1
      nlinarith [hρ₀]
    · have h1 : ρ₀ ≤ ε₁ / (4 * K_b) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 0 < 4 * K_b := by positivity
      have h3 : 4 * (K_b * ρ₀) ≤ ε₁ := by
        rw [← mul_assoc]; exact (le_div_iff₀' h2).1 h1
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [h3])
  -- Sequences along φ
  let δ : ℕ → ℝ := fun m => 1 / ((φ m : ℝ) + 1)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hφ_tend_r : Tendsto (fun m => (φ m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    have h1 : Tendsto (fun m => ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hφ_tend_r)
    simpa [δ, one_div] using h1
  have hu₀_tend : Tendsto (fun m => ‖u₀ (zk (φ m)) - u₀ z_lim‖) atTop (𝓝 0) := by
    have hc : ContinuousAt u₀ z_lim := (hu₀.contDiffAt (isOpen_ball.mem_nhds (hsub1 hz_lim1))).continuousAt
    have ht : Tendsto (fun m => u₀ (zk (φ m)) - u₀ z_lim) atTop (𝓝 (u₀ z_lim - u₀ z_lim)) :=
      (hc.tendsto.comp hφ_tend).sub tendsto_const_nhds
    simpa [sub_self] using ht.norm
  -- Constants for w, R, b bounds
  set Lw : ℝ := ρ * ‖(e : E →L[ℝ] Cn n)‖ * (M + Cu₀)
  set LR_raw : ℝ := LA * (M + Cu₀) * Cu₀ + LA * η * Lu₀ + (LF₀ + 1) * (1 + M) + LF₀ * (1 + Cu₀)
  set LR : ℝ := ρ ^ 2 * ‖(e : E →L[ℝ] Cn n)‖ * LR_raw
  set Lb : ℝ := Ce * LA * M * ρ
  let aw : ℕ → ℝ := fun m => ‖(e : E →L[ℝ] Cn n)‖ * δ m
  let aR : ℕ → ℝ := fun m => ρ * ‖(e : E →L[ℝ] Cn n)‖ * (LA * Cu₀ + 1 + LF₀) * δ m
  let ab : ℕ → ℝ := fun m => Ce * LA * (δ m + 3 * Cu₀ * ρ + ‖u₀ (zk (φ m)) - u₀ z_lim‖)
  have haw_tend : Tendsto aw atTop (𝓝 0) := by
    have h := hδ_tend.const_mul ‖(e : E →L[ℝ] Cn n)‖
    rwa [mul_zero] at h
  have haR_tend : Tendsto aR atTop (𝓝 0) := by
    have h := hδ_tend.const_mul (ρ * ‖(e : E →L[ℝ] Cn n)‖ * (LA * Cu₀ + 1 + LF₀))
    rwa [mul_zero] at h
  have hRHS_tend : Tendsto (fun m =>
      ρ⁻¹ * ‖(e.symm : Cn n →L[ℝ] E)‖ *
        (C₁ * (aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
          Real.sqrt (aR m * (aR m + LR))))) atTop (𝓝 0) := by
    have hrtw : Tendsto (fun m => Real.sqrt (aw m * (aw m + Lw))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => aw m * (aw m + Lw)) atTop (𝓝 0) := by
        simpa using haw_tend.mul (haw_tend.add tendsto_const_nhds)
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hrtr : Tendsto (fun m => Real.sqrt (aR m * (aR m + LR))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => aR m * (aR m + LR)) atTop (𝓝 0) := by
        simpa using haR_tend.mul (haR_tend.add tendsto_const_nhds)
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hsum : Tendsto (fun m => aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
        Real.sqrt (aR m * (aR m + LR))) atTop (𝓝 0) := by
      simpa using ((haw_tend.add haR_tend).add hrtw).add hrtr
    have hprod := ((hsum.const_mul C₁).const_mul ‖(e.symm : Cn n →L[ℝ] E)‖).const_mul ρ⁻¹
    simp only [mul_zero] at hprod
    exact hprod.congr fun m => by ring
  -- Pick a large index m
  have hev_δ1 : ∀ᶠ m in atTop, δ m < 1 := hδ_tend.eventually (gt_mem_nhds one_pos)
  have hev_η : ∀ᶠ m in atTop, δ m + ‖u₀ (zk (φ m)) - u₀ z_lim‖ < η / 2 :=
    (show Tendsto (fun m => δ m + ‖u₀ (zk (φ m)) - u₀ z_lim‖) atTop (𝓝 0) by
      simpa using hδ_tend.add hu₀_tend).eventually (gt_mem_nhds (half_pos hη))
  have hev_ab_small : ∀ᶠ m in atTop, Ce * LA * (δ m + ‖u₀ (zk (φ m)) - u₀ z_lim‖) < ε₁ / 4 := by
    have h0 : Tendsto (fun m => Ce * LA * (δ m + ‖u₀ (zk (φ m)) - u₀ z_lim‖)) atTop (𝓝 0) := by
      simpa using (hδ_tend.add hu₀_tend).const_mul (Ce * LA)
    exact h0.eventually (gt_mem_nhds (by positivity))
  have hev_RHS : ∀ᶠ m in atTop,
      ρ⁻¹ * ‖(e.symm : Cn n →L[ℝ] E)‖ *
        (C₁ * (aw m + aR m + Real.sqrt (aw m * (aw m + Lw)) +
          Real.sqrt (aR m * (aR m + LR)))) < ε :=
    hRHS_tend.eventually (gt_mem_nhds hε)
  obtain ⟨m, hδ1, hηm, hab_sm, hRHSm⟩ :=
    (hev_δ1.and (hev_η.and (hev_ab_small.and hev_RHS))).exists
  set k := φ m
  set z₀ := zk k
  set δm := δ m
  have hδm_pos : 0 < δm := by positivity
  -- Verify ab m ≤ ε₁ and √(ab m * (ab m + Lb)) ≤ ε₁
  have hCeLA : 0 ≤ Ce * LA := mul_nonneg (by positivity) hLA
  have hab_le : ab m ≤ ε₁ / 2 := by
    have h0 : Ce * LA * (3 * Cu₀) ≤ K_b := by dsimp only [K_b]; nlinarith [hCeLA, hM0]
    have h1 : Ce * LA * (3 * Cu₀) * ρ ≤ K_b * ρ := mul_le_mul_of_nonneg_right h0 hρ_pos.le
    calc ab m = Ce * LA * (δm + ‖u₀ z₀ - u₀ z_lim‖) + Ce * LA * (3 * Cu₀) * ρ := by
          dsimp only [ab]; ring
      _ ≤ ε₁ / 4 + ε₁ / 4 := add_le_add hab_sm.le (h1.trans hρ_b)
      _ = ε₁ / 2 := by ring
  have hLb_le : Lb ≤ ε₁ / 4 := by
    have h0 : Ce * LA * M ≤ K_b := by dsimp only [K_b]; nlinarith [hCeLA, hCu₀]
    exact (mul_le_mul_of_nonneg_right h0 hρ_pos.le).trans hρ_b
  have habm : ab m ≤ ε₁ := by linarith
  have hrtbm : Real.sqrt (ab m * (ab m + Lb)) ≤ ε₁ := by
    have hsq : ab m * (ab m + Lb) ≤ ε₁ ^ 2 := by
      have hab0 : 0 ≤ ab m := by positivity
      have hsum : ab m + Lb ≤ ε₁ := by linarith
      calc ab m * (ab m + Lb) ≤ ε₁ * ε₁ := mul_le_mul habm hsum (by positivity) hε₁.le
        _ = ε₁ ^ 2 := (sq ε₁).symm
    calc Real.sqrt (ab m * (ab m + Lb)) ≤ Real.sqrt (ε₁ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε₁ := Real.sqrt_sq hε₁.le
  -- Map ball 0 4 into closedBall 0 r₁
  have hmap4 : ∀ ζ ∈ ball (0 : ℂ) 4, z₀ + ρ • ζ ∈ closedBall (0 : ℂ) r₁ := by
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right]
    have hz₀r : ‖z₀‖ < r := by simpa [mem_ball_zero_iff] using hzk k
    have hζ4 : ‖ζ‖ < 4 := by rwa [mem_ball_zero_iff] at hζ
    calc ‖z₀ + ρ • ζ‖ ≤ ‖z₀‖ + ‖ρ • ζ‖ := norm_add_le _ _
      _ = ‖z₀‖ + ρ * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      _ ≤ r + 4 * ρ := by nlinarith [hρ_pos]
      _ ≤ r₁ := by linarith
  have hmap3 : ∀ ζ ∈ closedBall (0 : ℂ) 3, z₀ + ρ • ζ ∈ closedBall (0 : ℂ) r₁ := fun ζ hζ =>
    hmap4 ζ (closedBall_subset_ball (by norm_num) hζ)
  -- Define rescaled difference w, Ae, R
  let w : ℂ → Cn n := fun ζ => e (u k (z₀ + ρ • ζ) - u₀ (z₀ + ρ • ζ))
  let Ae : ℂ → Cn n →L[ℝ] Cn n := fun ζ =>
    (e : E →L[ℝ] Cn n).comp ((A (u k (z₀ + ρ • ζ))).comp (e.symm : Cn n →L[ℝ] E))
  let Rraw : ℂ → E := fun y =>
    (A (u k y) - A (u₀ y)) (fderiv ℝ u₀ y 1) + (F k (y, u k y) - F₀ (y, u₀ y))
  let R : ℂ → Cn n := fun ζ => ρ • e (Rraw (z₀ + ρ • ζ))
  have hw_cd : ContDiffOn ℝ 1 w (ball (0 : ℂ) 4) := by
    have haff : ContDiffOn ℝ 1 (fun ζ : ℂ => z₀ + ρ • ζ) (ball (0 : ℂ) 4) :=
      (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn.of_le one_le_infty
    have h1 : ContDiffOn ℝ 1 (fun y => u k y - u₀ y) (ball (0 : ℂ) 1) :=
      ((hu k).of_le one_le_infty).sub (hu₀.of_le one_le_infty)
    exact (e.contDiff.of_le one_le_infty).comp_contDiffOn (h1.comp haff (fun ζ hζ => hsub1 (hmap4 ζ hζ)))
  have hdw : ∀ ζ ∈ ball (0 : ℂ) 4,
      fderiv ℝ w ζ = ρ • (e : E →L[ℝ] Cn n).comp
        (fderiv ℝ (u k) (z₀ + ρ • ζ) - fderiv ℝ u₀ (z₀ + ρ • ζ)) := by
    intro ζ hζ
    set y := z₀ + ρ • ζ
    have hy1 : y ∈ ball (0 : ℂ) 1 := hsub1 (hmap4 ζ hζ)
    have hdu : DifferentiableAt ℝ (u k) y :=
      ((hu k).contDiffAt (isOpen_ball.mem_nhds hy1)).differentiableAt one_le_infty
    have hdu₀ : DifferentiableAt ℝ u₀ y :=
      (hu₀.contDiffAt (isOpen_ball.mem_nhds hy1)).differentiableAt one_le_infty
    have hfd := hasFDerivAt_rescale (e : E →L[ℝ] Cn n) (fun t => u k t - u₀ t) z₀ ρ 0 ζ
      (hdu.sub hdu₀)
    have heq_w : w = fun ξ => (e : E →L[ℝ] Cn n) ((fun t => u k t - u₀ t) (z₀ + ρ • ξ)) - 0 := by
      funext ξ; simp [w]
    rw [heq_w, hfd.fderiv, fderiv_sub hdu hdu₀]
  have hw_eq : ∀ ζ ∈ closedBall (0 : ℂ) 3, pd I w ζ - Ae ζ (pd 1 w ζ) = R ζ := by
    intro ζ hζ
    set y := z₀ + ρ • ζ
    have hy1 : y ∈ ball (0 : ℂ) 1 := hsub1 (hmap3 ζ hζ)
    simp only [pd, hdw ζ (closedBall_subset_ball (by norm_num) hζ),
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, Ae, R, Rraw,
      ContinuousLinearEquiv.coe_coe, map_smul, e.symm_apply_apply]
    rw [← smul_sub, ← map_sub]
    congr 2
    have h1 := hEq k y hy1
    have h2 := hEq₀ y hy1
    have halg : (fderiv ℝ (u k) y I - fderiv ℝ u₀ y I) -
        A (u k y) (fderiv ℝ (u k) y 1 - fderiv ℝ u₀ y 1) =
        (A (u k y) - A (u₀ y)) (fderiv ℝ u₀ y 1) +
        ((fderiv ℝ (u k) y I - A (u k y) (fderiv ℝ (u k) y 1)) -
          (fderiv ℝ u₀ y I - A (u₀ y) (fderiv ℝ u₀ y 1))) := by
      rw [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [halg, h1, h2]
    simp only [ContinuousLinearMap.sub_apply, y]
  -- Bounds for w, Ae, R on closedBall 0 3
  have hwb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖w ζ‖ ≤ aw m := by
    intro ζ hζ
    have hc := huc k (z₀ + ρ • ζ) (hsub1 (hmap3 ζ hζ))
    exact ((e : E →L[ℝ] Cn n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hc.le (norm_nonneg _))
  have hwl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖w ζ - w ξ‖ ≤ Lw * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hw_cd.contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hz))).differentiableAt le_rfl)
      (fun z hz => ?_) (convex_closedBall _ _) hξ hζ
    rw [hdw z (closedBall_subset_ball (by norm_num) hz), norm_smul,
      Real.norm_of_nonneg hρ_pos.le]
    have hsub_bd : ‖fderiv ℝ (u k) (z₀ + ρ • z) - fderiv ℝ u₀ (z₀ + ρ • z)‖ ≤ M + Cu₀ :=
      (norm_sub_le _ _).trans (add_le_add (hbd k _ (hmap3 z hz)) (hCu₀_bd _ (hmap3 z hz)))
    calc ρ * ‖(e : E →L[ℝ] Cn n).comp
            (fderiv ℝ (u k) (z₀ + ρ • z) - fderiv ℝ u₀ (z₀ + ρ • z))‖
        ≤ ρ * (‖(e : E →L[ℝ] Cn n)‖ * (M + Cu₀)) :=
          mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hsub_bd (norm_nonneg _))) hρ_pos.le
      _ = Lw := by ring
  have hu_near_z_lim : ∀ ζ ∈ closedBall (0 : ℂ) 3,
      ‖u k (z₀ + ρ • ζ) - u₀ z_lim‖ ≤ δm + 3 * Cu₀ * ρ + ‖u₀ z₀ - u₀ z_lim‖ := by
    intro ζ hζ
    have hy1 := hmap3 ζ hζ
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (u k (z₀ + ρ • ζ)) (u₀ z₀) (u₀ z_lim)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (u k (z₀ + ρ • ζ)) (u₀ (z₀ + ρ • ζ)) (u₀ z₀)
    have hc1 : ‖u k (z₀ + ρ • ζ) - u₀ (z₀ + ρ • ζ)‖ < δm := huc k _ (hsub1 hy1)
    have hc2 : ‖u₀ (z₀ + ρ • ζ) - u₀ z₀‖ ≤ Cu₀ * ‖(z₀ + ρ • ζ) - z₀‖ :=
      hu₀_lip _ hy1 z₀ (closedBall_subset_closedBall hrr₁.le (hzk_cb k))
    have hζ3 : ‖ζ‖ ≤ 3 := by simpa [mem_closedBall, dist_zero_right] using hζ
    have hnorm : ‖(z₀ + ρ • ζ) - z₀‖ ≤ 3 * ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      linarith [mul_le_mul_of_nonneg_left hζ3 hρ_pos.le]
    have hc2' : Cu₀ * ‖(z₀ + ρ • ζ) - z₀‖ ≤ 3 * Cu₀ * ρ := by
      have := mul_le_mul_of_nonneg_left hnorm hCu₀; linarith
    linarith
  have hu₀_near_z_lim : ∀ ζ ∈ closedBall (0 : ℂ) 3,
      ‖u₀ (z₀ + ρ • ζ) - u₀ z_lim‖ ≤ η := by
    intro ζ hζ
    have hy1 := hmap3 ζ hζ
    have htri := norm_sub_le_norm_sub_add_norm_sub (u₀ (z₀ + ρ • ζ)) (u₀ z₀) (u₀ z_lim)
    have hc2 : ‖u₀ (z₀ + ρ • ζ) - u₀ z₀‖ ≤ Cu₀ * ‖(z₀ + ρ • ζ) - z₀‖ :=
      hu₀_lip _ hy1 z₀ (closedBall_subset_closedBall hrr₁.le (hzk_cb k))
    have hζ3 : ‖ζ‖ ≤ 3 := by simpa [mem_closedBall, dist_zero_right] using hζ
    have hnorm : ‖(z₀ + ρ • ζ) - z₀‖ ≤ 3 * ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      linarith [mul_le_mul_of_nonneg_left hζ3 hρ_pos.le]
    have hc2' : Cu₀ * ‖(z₀ + ρ • ζ) - z₀‖ ≤ 3 * Cu₀ * ρ := by
      have := mul_le_mul_of_nonneg_left hnorm hCu₀; linarith
    linarith
  have huk_lip : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖u k (z₀ + ρ • ζ) - u k (z₀ + ρ • ξ)‖ ≤ M * ρ * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    have hlip_y : ‖u k (z₀ + ρ • ζ) - u k (z₀ + ρ • ξ)‖ ≤
        M * ‖(z₀ + ρ • ζ) - (z₀ + ρ • ξ)‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => ((hu k).contDiffAt (isOpen_ball.mem_nhds (hsub1 hy))).differentiableAt (by simp))
        (fun y hy => hbd k y hy)
        (convex_closedBall _ _) (hmap3 ξ hξ) (hmap3 ζ hζ)
    have hdiff : ‖(z₀ + ρ • ζ) - (z₀ + ρ • ξ)‖ = ρ * ‖ζ - ξ‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    rw [hdiff] at hlip_y
    linarith
  have hbb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖devI (Ae ζ)‖ ≤ ab m := by
    intro ζ hζ
    have hzero := devI_conj_eq_zero (A (u₀ z_lim)) e he
    rw [← sub_zero (devI (Ae ζ)), ← hzero]
    refine (norm_devI_conj_sub e _ _).trans ?_
    have hdist_z_lim : ‖u k (z₀ + ρ • ζ) - u₀ z_lim‖ ≤ η := by
      have := hu_near_z_lim ζ hζ; linarith
    have hAl := hA_lip z_lim hz_lim1 _ (u₀ z_lim) hdist_z_lim (by simp [hη.le])
    calc Ce * ‖A (u k (z₀ + ρ • ζ)) - A (u₀ z_lim)‖
        ≤ Ce * (LA * (δm + 3 * Cu₀ * ρ + ‖u₀ z₀ - u₀ z_lim‖)) :=
          mul_le_mul_of_nonneg_left
            (hAl.trans (mul_le_mul_of_nonneg_left (hu_near_z_lim ζ hζ) hLA)) (by positivity)
      _ = ab m := by ring
  have hbl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖devI (Ae ζ) - devI (Ae ξ)‖ ≤ Lb * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    refine (norm_devI_conj_sub e _ _).trans ?_
    have hd1 : ‖u k (z₀ + ρ • ζ) - u₀ z_lim‖ ≤ η := by have := hu_near_z_lim ζ hζ; linarith
    have hd2 : ‖u k (z₀ + ρ • ξ) - u₀ z_lim‖ ≤ η := by have := hu_near_z_lim ξ hξ; linarith
    have hAl := hA_lip z_lim hz_lim1 _ _ hd1 hd2
    calc Ce * ‖A (u k (z₀ + ρ • ζ)) - A (u k (z₀ + ρ • ξ))‖
        ≤ Ce * (LA * (M * ρ * ‖ζ - ξ‖)) :=
          mul_le_mul_of_nonneg_left
            (hAl.trans (mul_le_mul_of_nonneg_left (huk_lip ζ hζ ξ hξ) hLA)) (by positivity)
      _ = Lb * ‖ζ - ξ‖ := by ring
  have hRb : ∀ ζ ∈ closedBall (0 : ℂ) 3, ‖R ζ‖ ≤ aR m := by
    intro ζ hζ
    set y := z₀ + ρ • ζ
    have hy1 : y ∈ closedBall (0 : ℂ) r₁ := hmap3 ζ hζ
    have huδ : ‖u k y - u₀ y‖ < δm := huc k y (hsub1 hy1)
    have huη : ‖u k y - u₀ y‖ ≤ η := by linarith [norm_nonneg (u₀ z₀ - u₀ z_lim)]
    have hterm1 : ‖(A (u k y) - A (u₀ y)) (fderiv ℝ u₀ y 1)‖ ≤ LA * Cu₀ * δm := by
      have hAl : ‖A (u k y) - A (u₀ y)‖ ≤ LA * ‖u k y - u₀ y‖ :=
        hA_lip y hy1 (u k y) (u₀ y) huη (by simp [hη.le])
      have hd1 : ‖fderiv ℝ u₀ y 1‖ ≤ Cu₀ := by
        simpa using ((fderiv ℝ u₀ y).le_opNorm (1 : ℂ)).trans
          (by simpa using hCu₀_bd y hy1)
      calc ‖(A (u k y) - A (u₀ y)) (fderiv ℝ u₀ y 1)‖
          ≤ ‖A (u k y) - A (u₀ y)‖ * ‖fderiv ℝ u₀ y 1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (LA * δm) * Cu₀ :=
            mul_le_mul (hAl.trans (mul_le_mul_of_nonneg_left huδ.le hLA)) hd1
              (norm_nonneg _) (by positivity)
        _ = LA * Cu₀ * δm := by ring
    have hterm2 : ‖F k (y, u k y) - F₀ (y, u₀ y)‖ ≤ (1 + LF₀) * δm := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (F k (y, u k y)) (F₀ (y, u k y)) (F₀ (y, u₀ y))
      have h1 := (hFc k y (hsub1 hy1) (u k y) (huV k (hsub1 hy1)) huδ).1
      have h2 := hF₀_lip y hy1 (u k y) huη
      have h3 : LF₀ * ‖u k y - u₀ y‖ ≤ LF₀ * δm := mul_le_mul_of_nonneg_left huδ.le hLF₀
      linarith
    have hraw : ‖Rraw y‖ ≤ (LA * Cu₀ + 1 + LF₀) * δm := by
      calc ‖Rraw y‖ ≤ ‖(A (u k y) - A (u₀ y)) (fderiv ℝ u₀ y 1)‖ +
            ‖F k (y, u k y) - F₀ (y, u₀ y)‖ := norm_add_le _ _
        _ ≤ LA * Cu₀ * δm + (1 + LF₀) * δm := add_le_add hterm1 hterm2
        _ = (LA * Cu₀ + 1 + LF₀) * δm := by ring
    simp only [R, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    calc ρ * ‖e (Rraw y)‖ ≤ ρ * (‖(e : E →L[ℝ] Cn n)‖ * ((LA * Cu₀ + 1 + LF₀) * δm)) :=
          mul_le_mul_of_nonneg_left
            (((e : E →L[ℝ] Cn n).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hraw (norm_nonneg _))) hρ_pos.le
      _ = aR m := by ring
  have hRl : ∀ ζ ∈ closedBall (0 : ℂ) 3, ∀ ξ ∈ closedBall (0 : ℂ) 3,
      ‖R ζ - R ξ‖ ≤ LR * ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    set y₁ := z₀ + ρ • ζ
    set y₂ := z₀ + ρ • ξ
    have hy₁ : y₁ ∈ closedBall (0 : ℂ) r₁ := hmap3 ζ hζ
    have hy₂ : y₂ ∈ closedBall (0 : ℂ) r₁ := hmap3 ξ hξ
    have hdy : ‖y₁ - y₂‖ = ρ * ‖ζ - ξ‖ := by
      show ‖(z₀ + ρ • ζ) - (z₀ + ρ • ξ)‖ = _
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    -- Part 1: (A(u_k) - A(u_0)) (pd 1 u_0)
    have hpart1 : ‖(A (u k y₁) - A (u₀ y₁)) (fderiv ℝ u₀ y₁ 1) -
        (A (u k y₂) - A (u₀ y₂)) (fderiv ℝ u₀ y₂ 1)‖ ≤
        (LA * (M + Cu₀) * Cu₀ + LA * η * Lu₀) * (ρ * ‖ζ - ξ‖) := by
      have heq_sub : (A (u k y₁) - A (u₀ y₁)) (fderiv ℝ u₀ y₁ 1) -
          (A (u k y₂) - A (u₀ y₂)) (fderiv ℝ u₀ y₂ 1) =
          ((A (u k y₁) - A (u k y₂)) - (A (u₀ y₁) - A (u₀ y₂))) (fderiv ℝ u₀ y₁ 1) +
          (A (u k y₂) - A (u₀ y₂)) (fderiv ℝ u₀ y₁ 1 - fderiv ℝ u₀ y₂ 1) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [heq_sub]
      have hAuk : ‖A (u k y₁) - A (u k y₂)‖ ≤ LA * (M * ρ * ‖ζ - ξ‖) := by
        have hd1 : ‖u k y₁ - u₀ z_lim‖ ≤ η := by have := hu_near_z_lim ζ hζ; linarith
        have hd2 : ‖u k y₂ - u₀ z_lim‖ ≤ η := by have := hu_near_z_lim ξ hξ; linarith
        exact (hA_lip z_lim hz_lim1 _ _ hd1 hd2).trans
          (mul_le_mul_of_nonneg_left (huk_lip ζ hζ ξ hξ) hLA)
      have hAu₀ : ‖A (u₀ y₁) - A (u₀ y₂)‖ ≤ LA * (Cu₀ * (ρ * ‖ζ - ξ‖)) := by
        exact (hA_lip z_lim hz_lim1 _ _ (hu₀_near_z_lim ζ hζ) (hu₀_near_z_lim ξ hξ)).trans
          (mul_le_mul_of_nonneg_left ((hu₀_lip y₁ hy₁ y₂ hy₂).trans_eq (by rw [hdy])) hLA)
      have hd1 : ‖fderiv ℝ u₀ y₁ 1‖ ≤ Cu₀ := by
        simpa using ((fderiv ℝ u₀ y₁).le_opNorm (1 : ℂ)).trans (by simpa using hCu₀_bd y₁ hy₁)
      have hA_diff2 : ‖A (u k y₂) - A (u₀ y₂)‖ ≤ LA * η := by
        have huη2 : ‖u k y₂ - u₀ y₂‖ ≤ η := by
          have := huc k y₂ (hsub1 hy₂); linarith [norm_nonneg (u₀ z₀ - u₀ z_lim)]
        exact (hA_lip y₂ hy₂ _ _ huη2 (by simp [hη.le])).trans
          (mul_le_mul_of_nonneg_left huη2 hLA)
      have hdu_lip : ‖fderiv ℝ u₀ y₁ 1 - fderiv ℝ u₀ y₂ 1‖ ≤ Lu₀ * (ρ * ‖ζ - ξ‖) :=
        (hLu₀_lip y₁ hy₁ y₂ hy₂).trans_eq (by rw [hdy])
      have h1 : ‖((A (u k y₁) - A (u k y₂)) - (A (u₀ y₁) - A (u₀ y₂))) (fderiv ℝ u₀ y₁ 1)‖ ≤
          LA * (M + Cu₀) * Cu₀ * (ρ * ‖ζ - ξ‖) := by
        calc _ ≤ ‖(A (u k y₁) - A (u k y₂)) - (A (u₀ y₁) - A (u₀ y₂))‖ * ‖fderiv ℝ u₀ y₁ 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LA * (M * ρ * ‖ζ - ξ‖) + LA * (Cu₀ * (ρ * ‖ζ - ξ‖))) * Cu₀ :=
              mul_le_mul ((norm_sub_le _ _).trans (add_le_add hAuk hAu₀)) hd1
                (norm_nonneg _) (by positivity)
          _ = LA * (M + Cu₀) * Cu₀ * (ρ * ‖ζ - ξ‖) := by ring
      have h2 : ‖(A (u k y₂) - A (u₀ y₂)) (fderiv ℝ u₀ y₁ 1 - fderiv ℝ u₀ y₂ 1)‖ ≤
          LA * η * Lu₀ * (ρ * ‖ζ - ξ‖) := by
        calc _ ≤ ‖A (u k y₂) - A (u₀ y₂)‖ * ‖fderiv ℝ u₀ y₁ 1 - fderiv ℝ u₀ y₂ 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LA * η) * (Lu₀ * (ρ * ‖ζ - ξ‖)) :=
              mul_le_mul hA_diff2 hdu_lip (norm_nonneg _) (by positivity)
          _ = LA * η * Lu₀ * (ρ * ‖ζ - ξ‖) := by ring
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ LA * (M + Cu₀) * Cu₀ * (ρ * ‖ζ - ξ‖) + LA * η * Lu₀ * (ρ * ‖ζ - ξ‖) :=
            add_le_add h1 h2
        _ = (LA * (M + Cu₀) * Cu₀ + LA * η * Lu₀) * (ρ * ‖ζ - ξ‖) := by ring
    -- Part 2: F_k(y, u_k y) - F_0(y, u_0 y)
    have hpart2a : ‖F k (y₁, u k y₁) - F k (y₂, u k y₂)‖ ≤
        (LF₀ + 1) * (1 + M) * (ρ * ‖ζ - ξ‖) := by
      have hfd : ∀ y ∈ closedBall (0 : ℂ) r₁,
          DifferentiableAt ℝ (fun t => F k (t, u k t)) y ∧
          ‖fderiv ℝ (fun t => F k (t, u k t)) y‖ ≤ (LF₀ + 1) * (1 + M) := by
        intro y hy
        have hy1' := hsub1 hy
        have hdu : DifferentiableAt ℝ (u k) y :=
          ((hu k).differentiableOn one_le_infty).differentiableAt (isOpen_ball.mem_nhds hy1')
        have hdF : DifferentiableAt ℝ (F k) (y, u k y) :=
          ((hF k).differentiableOn one_le_infty).differentiableAt
            ((isOpen_ball.prod hV).mem_nhds ⟨hy1', huV k hy1'⟩)
        have huδ : ‖u k y - u₀ y‖ < δm := huc k y hy1'
        have huη : ‖u k y - u₀ y‖ ≤ η := by linarith [norm_nonneg (u₀ z₀ - u₀ z_lim)]
        have hdF_bd : ‖fderiv ℝ (F k) (y, u k y)‖ ≤ LF₀ + 1 := by
          have h1 := (hFc k y hy1' _ (huV k hy1') huδ).2
          have h2 := (hF₀_bd y hy _ huη).2
          have h3 : ‖fderiv ℝ (F k) (y, u k y)‖ ≤
              ‖fderiv ℝ (F k) (y, u k y) - fderiv ℝ F₀ (y, u k y)‖ + ‖fderiv ℝ F₀ (y, u k y)‖ := by
            simpa only [sub_add_cancel] using norm_add_le
              (fderiv ℝ (F k) (y, u k y) - fderiv ℝ F₀ (y, u k y)) (fderiv ℝ F₀ (y, u k y))
          linarith
        exact ⟨hdF.comp y (differentiableAt_id.prod hdu),
          (norm_prod_fderiv_le hdF hdu).trans
            (mul_le_mul hdF_bd (add_le_add_left (hbd k y hy) 1) (by positivity) (by positivity))⟩
      exact (Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hfd y hy).1) (fun y hy => (hfd y hy).2)
        (convex_closedBall _ _) hy₂ hy₁).trans_eq (by rw [hdy])
    have hpart2b : ‖F₀ (y₁, u₀ y₁) - F₀ (y₂, u₀ y₂)‖ ≤ LF₀ * (1 + Cu₀) * (ρ * ‖ζ - ξ‖) := by
      have hfd : ∀ y ∈ closedBall (0 : ℂ) r₁,
          DifferentiableAt ℝ (fun t => F₀ (t, u₀ t)) y ∧
          ‖fderiv ℝ (fun t => F₀ (t, u₀ t)) y‖ ≤ LF₀ * (1 + Cu₀) := by
        intro y hy
        have hy1' := hsub1 hy
        have hdu : DifferentiableAt ℝ u₀ y :=
          (hu₀.differentiableOn one_le_infty).differentiableAt (isOpen_ball.mem_nhds hy1')
        have hdF : DifferentiableAt ℝ F₀ (y, u₀ y) :=
          (hF₀.differentiableOn one_le_infty).differentiableAt
            ((isOpen_ball.prod hV).mem_nhds ⟨hy1', hu₀V hy1'⟩)
        exact ⟨hdF.comp y (differentiableAt_id.prod hdu),
          (norm_prod_fderiv_le hdF hdu).trans
            (mul_le_mul (hF₀_bd y hy (u₀ y) (by simp [hη.le])).2
              (add_le_add_left (hCu₀_bd y hy) 1) (by positivity) hLF₀)⟩
      exact (Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hfd y hy).1) (fun y hy => (hfd y hy).2)
        (convex_closedBall _ _) hy₂ hy₁).trans_eq (by rw [hdy])
    have hraw_lip : ‖Rraw y₁ - Rraw y₂‖ ≤ LR_raw * (ρ * ‖ζ - ξ‖) := by
      have heq : Rraw y₁ - Rraw y₂ =
          ((A (u k y₁) - A (u₀ y₁)) (fderiv ℝ u₀ y₁ 1) -
            (A (u k y₂) - A (u₀ y₂)) (fderiv ℝ u₀ y₂ 1)) +
          ((F k (y₁, u k y₁) - F k (y₂, u k y₂)) - (F₀ (y₁, u₀ y₁) - F₀ (y₂, u₀ y₂))) := by
        dsimp only [Rraw]; abel
      rw [heq]
      calc ‖_ + _‖ ≤ _ + ‖(F k (y₁, u k y₁) - F k (y₂, u k y₂)) - (F₀ (y₁, u₀ y₁) - F₀ (y₂, u₀ y₂))‖ :=
            norm_add_le _ _
        _ ≤ (LA * (M + Cu₀) * Cu₀ + LA * η * Lu₀) * (ρ * ‖ζ - ξ‖) +
            ((LF₀ + 1) * (1 + M) * (ρ * ‖ζ - ξ‖) + LF₀ * (1 + Cu₀) * (ρ * ‖ζ - ξ‖)) :=
            add_le_add hpart1 ((norm_sub_le _ _).trans (add_le_add hpart2a hpart2b))
        _ = LR_raw * (ρ * ‖ζ - ξ‖) := by dsimp only [LR_raw]; ring
    simp only [R]
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    calc ρ * ‖e (Rraw y₁ - Rraw y₂)‖
        ≤ ρ * (‖(e : E →L[ℝ] Cn n)‖ * (LR_raw * (ρ * ‖ζ - ξ‖))) :=
          mul_le_mul_of_nonneg_left
            (((e : E →L[ℝ] Cn n).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hraw_lip (norm_nonneg _))) hρ_pos.le
      _ = LR * ‖ζ - ξ‖ := by dsimp only [LR]; ring
  -- Apply local_dbar_c1_bound
  have hest := hloc_est w R Ae (aw m) Lw (ab m) Lb (aR m) LR
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hw_cd hw_eq hwb hwl hbb hbl hRb hRl habm hrtbm
  -- Lower bound ‖fderiv ℝ w 0‖ via ε ≤ ‖Du_k(z₀) - Du₀(z₀)‖
  have hdw0 : fderiv ℝ w 0 = ρ • (e : E →L[ℝ] Cn n).comp (fderiv ℝ (u k) z₀ - fderiv ℝ u₀ z₀) := by
    simpa using hdw 0 (mem_ball_self (by norm_num))
  have hrecover : fderiv ℝ (u k) z₀ - fderiv ℝ u₀ z₀ =
      ρ⁻¹ • (e.symm : Cn n →L[ℝ] E).comp (fderiv ℝ w 0) := by
    rw [hdw0]; ext v; simp [map_smul, smul_smul, inv_mul_cancel₀ hρ_pos.ne']
  have hlb : ε ≤ ρ⁻¹ * ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖fderiv ℝ w 0‖ := by
    calc ε ≤ ‖fderiv ℝ (u k) z₀ - fderiv ℝ u₀ z₀‖ := hfar k
      _ = ‖ρ⁻¹ • (e.symm : Cn n →L[ℝ] E).comp (fderiv ℝ w 0)‖ := by rw [hrecover]
      _ = ρ⁻¹ * ‖(e.symm : Cn n →L[ℝ] E).comp (fderiv ℝ w 0)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le)]
      _ ≤ ρ⁻¹ * (‖(e.symm : Cn n →L[ℝ] E)‖ * ‖fderiv ℝ w 0‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ = ρ⁻¹ * ‖(e.symm : Cn n →L[ℝ] E)‖ * ‖fderiv ℝ w 0‖ := by ring
  have hcontr : ε < ε :=
    lt_of_le_of_lt (hlb.trans (mul_le_mul_of_nonneg_left hest (by positivity))) hRHSm
  exact lt_irrefl ε hcontr

/-- Local `C¹` elliptic stability for perturbed `J`-holomorphic maps (Pardon B.1.9). -/
theorem proved : ImplicitAtlas.Full.GW.SliceHomeoBwdStages.PerturbedC1Close := by
  intro E _ _ _ A V hV hA hJ u₀ F₀ hu₀V hu₀ hF₀ hEq₀ r hr0 hr1 ε hε
  by_contra h
  push_neg at h
  have hseq : ∀ k : ℕ, ∃ (u : ℂ → E) (F : ℂ × E → E) (z : ℂ),
      MapsTo u (ball 0 1) V ∧ ContDiffOn ℝ ∞ u (ball 0 1) ∧
      ContDiffOn ℝ ∞ F (ball 0 1 ×ˢ V) ∧
      (∀ w ∈ ball (0 : ℂ) 1, fderiv ℝ u w I - A (u w) (fderiv ℝ u w 1) = F (w, u w)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖u w - u₀ w‖ < 1 / ((k : ℝ) + 1)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ∀ p ∈ V, ‖p - u₀ w‖ < 1 / ((k : ℝ) + 1) →
        ‖F (w, p) - F₀ (w, p)‖ < 1 / ((k : ℝ) + 1) ∧
        ‖fderiv ℝ F (w, p) - fderiv ℝ F₀ (w, p)‖ < 1 / ((k : ℝ) + 1)) ∧
      z ∈ ball (0 : ℂ) r ∧ ε ≤ ‖fderiv ℝ u z - fderiv ℝ u₀ z‖ := by
    intro k
    obtain ⟨u, F, huV, hu, hF, hEq, huc, hFc, z, hz, hfar⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨u, F, z, huV, hu, hF, hEq, huc, hFc, hz, hfar⟩
  choose u F zk huV hu hF hEq huc hFc hzk hfar using hseq
  let r₁ : ℝ := (r + 1) / 2
  let r₂ : ℝ := (r₁ + 1) / 2
  have hrr₁ : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp only [r₂, r₁]; linarith
  have hr₁1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₂1 : r₂ < 1 := by dsimp only [r₂, r₁]; linarith
  by_cases hM : ∃ M : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r₁, ‖fderiv ℝ (u k) z‖ ≤ M
  · obtain ⟨M, hM⟩ := hM
    exact case_bounded hV hA hJ hu₀V hu₀ hF₀ hEq₀ hr0 hrr₁ hr₁1 hε (le_max_right M 0)
      huV hu hF hEq huc hFc hzk hfar (fun k z hz => (hM k z hz).trans (le_max_left M 0))
  · push_neg at hM
    exact case_unbounded hV hA hJ hu₀V hu₀ hF₀ (hr0.trans hrr₁) hr₁₂ hr₂1
      huV hu hF hEq huc hFc hM

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic
