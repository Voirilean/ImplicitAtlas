import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.ImplicitHelpers

/-!
# Operator-Valued Derivative Families `B₀, B₁, B₂` for Linear Core Fields

Constructs `B₀, B₁, B₂` and proves their differentiability and continuity on `ball 0 1`
for a linear map `L : X →ₗ[ℝ] (E → F)` with uniform `C³` bounds.
-/

noncomputable section

open scoped Topology ENNReal
open Set Metric Filter ContinuousLinearMap

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

section CoreFieldEvalB

lemma norm_fderiv_eq_norm_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) :
    ‖fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
  let e₁ := continuousMultilinearCurryFin1 ℝ E F
  have h : fderiv ℝ g x = e₁ (iteratedFDeriv ℝ 1 g x) := by
    ext v
    simp [e₁, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc]
  rw [h, e₁.norm_map]

lemma fderiv_fderiv_sub_norm_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {y z : E}
    (hy : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g) y)
    (hz : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g) z) :
    ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z‖ =
      ‖iteratedFDeriv ℝ 2 g y - iteratedFDeriv ℝ 2 g z‖ := by
  let e₁ := continuousMultilinearCurryFin1 ℝ E F
  let e₁L := e₁.toLinearIsometry.toContinuousLinearMap
  have hfeq : fderiv ℝ g = fun x => e₁L (iteratedFDeriv ℝ 1 g x) := by
    ext x v
    simp [e₁L, e₁, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc]
  have hdy : fderiv ℝ (fderiv ℝ g) y = e₁L.comp (fderiv ℝ (iteratedFDeriv ℝ 1 g) y) := by
    rw [hfeq]
    exact (e₁L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hdz : fderiv ℝ (fderiv ℝ g) z = e₁L.comp (fderiv ℝ (iteratedFDeriv ℝ 1 g) z) := by
    rw [hfeq]
    exact (e₁L.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
  rw [hdy, hdz, ← ContinuousLinearMap.comp_sub]
  have h1 : ‖e₁L.comp
      (fderiv ℝ (iteratedFDeriv ℝ 1 g) y - fderiv ℝ (iteratedFDeriv ℝ 1 g) z)‖ =
      ‖fderiv ℝ (iteratedFDeriv ℝ 1 g) y - fderiv ℝ (iteratedFDeriv ℝ 1 g) z‖ := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (opNorm_nonneg _) fun v => ?_
      simp only [comp_apply, e₁L, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
      exact le_opNorm _ v
    · refine opNorm_le_bound _ (opNorm_nonneg _) fun v => ?_
      have hle := le_opNorm (e₁L.comp
        (fderiv ℝ (iteratedFDeriv ℝ 1 g) y - fderiv ℝ (iteratedFDeriv ℝ 1 g) z)) v
      simp only [comp_apply, e₁L, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map] at hle
      exact hle
  rw [h1]
  let e₂ := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F
  have he2y : e₂ (iteratedFDeriv ℝ 2 g y) = fderiv ℝ (iteratedFDeriv ℝ 1 g) y := by
    ext v m
    simp [e₂, iteratedFDeriv_succ_apply_left]
  have he2z : e₂ (iteratedFDeriv ℝ 2 g z) = fderiv ℝ (iteratedFDeriv ℝ 1 g) z := by
    ext v m
    simp [e₂, iteratedFDeriv_succ_apply_left]
  rw [← he2y, ← he2z, ← e₂.map_sub, e₂.norm_map]

lemma linear_core_eval_diff_lip {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (E → F)) {C : ℝ}
    (hc3 : ∀ ξ : X, ContDiffOn ℝ 3 (L ξ) (ball (0 : E) 1))
    (hbd : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ l : ℕ, l ≤ 3 →
      ‖iteratedFDeriv ℝ l (L ξ) z‖ ≤ C * ‖ξ‖) :
    (∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (L ξ) z) ∧
    (∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (fderiv ℝ (L ξ)) z) ∧
    (∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      ‖fderiv ℝ (L ξ) y - fderiv ℝ (L ξ) z‖ ≤ C * ‖ξ‖ * ‖y - z‖) ∧
    (∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      ‖fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖ * ‖y - z‖) := by
  have hdiff0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (L ξ) z := fun ξ z hz =>
    ((hc3 ξ).differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdiff_it1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (L ξ)) z :=
    fun ξ z hz => by
      have hd := (hc3 ξ).differentiableOn_iteratedFDerivWithin (m := 1) (by norm_num)
        isOpen_ball.uniqueDiffOn
      have hda := (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (iteratedFDerivWithin_of_isOpen 1 isOpen_ball hw).symm
  have hdiff_it2 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (L ξ)) z :=
    fun ξ z hz => by
      have hd := (hc3 ξ).differentiableOn_iteratedFDerivWithin (m := 2) (by decide)
        isOpen_ball.uniqueDiffOn
      have hda := (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hw).symm
  have hdiff1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (fderiv ℝ (L ξ)) z :=
    fun ξ z hz => by
      let e₁ := (continuousMultilinearCurryFin1 ℝ E F).toLinearIsometry.toContinuousLinearMap
      have heq : fderiv ℝ (L ξ) = fun w => e₁ (iteratedFDeriv ℝ 1 (L ξ) w) := by
        ext w v
        simp [e₁, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc]
      rw [heq]
      exact e₁.differentiableAt.comp z (hdiff_it1 ξ z hz)
  have hL2 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖ := fun ξ z hz => by
    rw [← norm_iteratedFDeriv_two_eq]; exact hbd ξ z hz 2 (by omega)
  refine ⟨hdiff0, hdiff1, fun ξ z hz y hy => ?_, fun ξ z hz y hy => ?_⟩
  · exact (convex_ball (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hdiff1 ξ w hw) (fun w hw => hL2 ξ w hw) hz hy
  · rw [fderiv_fderiv_sub_norm_eq (hdiff_it1 ξ y hy) (hdiff_it1 ξ z hz)]
    refine (convex_ball (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hdiff_it2 ξ w hw) (fun w hw => ?_) hz hy
    rw [norm_fderiv_iteratedFDeriv]
    exact hbd ξ w hw 3 le_rfl

lemma linear_core_eval_mkB₂ {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ} (hC : 0 ≤ C)
    (g : E → E → Y)
    (hadd₂ : ∀ v₁ v₂ w₂, g v₁ (v₂ + w₂) = g v₁ v₂ + g v₁ w₂)
    (hsmul₂ : ∀ (a : ℝ) v₁ v₂, g v₁ (a • v₂) = a • g v₁ v₂)
    (hadd₁ : ∀ v₁ w₁ v₂, g (v₁ + w₁) v₂ = g v₁ v₂ + g w₁ v₂)
    (hsmul₁ : ∀ (a : ℝ) v₁ v₂, g (a • v₁) v₂ = a • g v₁ v₂)
    (hbd : ∀ v₁ v₂, ‖g v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖) :
    ∃ T : E →L[ℝ] E →L[ℝ] Y, ∀ v₁ v₂, T v₁ v₂ = g v₁ v₂ := by
  refine ⟨LinearMap.mkContinuous
    ({ toFun := fun v₁ =>
        LinearMap.mkContinuous
          ({ toFun := fun v₂ => g v₁ v₂
             map_add' := fun v₂ w₂ => hadd₂ v₁ v₂ w₂
             map_smul' := fun a v₂ => hsmul₂ a v₁ v₂ } : E →ₗ[ℝ] Y)
          (C * ‖v₁‖) (fun v₂ => hbd v₁ v₂)
       map_add' := fun v₁ w₁ => by ext v₂; exact hadd₁ v₁ w₁ v₂
       map_smul' := fun a v₁ => by ext v₂; exact hsmul₁ a v₁ v₂ } : E →ₗ[ℝ] E →L[ℝ] Y)
    C (fun v₁ => by
      refine opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v₁)) fun v₂ => ?_
      exact hbd v₁ v₂), ?_⟩
  intro v₁ v₂
  rfl

lemma linear_core_eval_exists_B₀ {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (E → F)) {C : ℝ} (hC : 0 ≤ C)
    (hL0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖L ξ z‖ ≤ C * ‖ξ‖) :
    ∃ B₀ : E → (X →L[ℝ] F),
      (∀ z ∈ ball (0 : E) 1, ∀ ξ : X, B₀ z ξ = L ξ z) ∧ (∀ z ∈ ball (0 : E) 1, ‖B₀ z‖ ≤ C) := by
  classical
  refine ⟨fun z => if hz : z ∈ ball (0 : E) 1 then
    LinearMap.mkContinuous
      { toFun := fun ξ => L ξ z
        map_add' := fun ξ₁ ξ₂ => by simp
        map_smul' := fun a ξ => by simp }
      C (fun ξ => hL0 ξ z hz) else 0, ?_, ?_⟩
  · intro z hz ξ; simp only [dif_pos hz, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  · intro z hz; simp only [dif_pos hz]; exact LinearMap.mkContinuous_norm_le _ hC _

lemma linear_core_eval_exists_B₁ {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (E → F)) {C : ℝ} (hC : 0 ≤ C)
    (hdiff0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (L ξ) z)
    (hL1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ (L ξ) z‖ ≤ C * ‖ξ‖) :
    ∃ B₁ : E → (E →L[ℝ] (X →L[ℝ] F)),
      (∀ z ∈ ball (0 : E) 1, ∀ v : E, ∀ ξ : X, B₁ z v ξ = fderiv ℝ (L ξ) z v) ∧
      (∀ z ∈ ball (0 : E) 1, ‖B₁ z‖ ≤ C) := by
  classical
  have hfd_add : ∀ ξ₁ ξ₂ : X, ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (L (ξ₁ + ξ₂)) z = fderiv ℝ (L ξ₁) z + fderiv ℝ (L ξ₂) z := fun ξ₁ ξ₂ z hz => by
    have hfun : L (ξ₁ + ξ₂) = fun w => L ξ₁ w + L ξ₂ w := by ext w; simp
    rw [hfun]
    exact ((hdiff0 ξ₁ z hz).hasFDerivAt.add (hdiff0 ξ₂ z hz).hasFDerivAt).fderiv
  have hfd_smul : ∀ (a : ℝ) (ξ : X), ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (L (a • ξ)) z = a • fderiv ℝ (L ξ) z := fun a ξ z hz => by
    have hfun : L (a • ξ) = fun w => a • L ξ w := by ext w; simp
    rw [hfun]
    exact ((hdiff0 ξ z hz).hasFDerivAt.const_smul a).fderiv
  refine ⟨fun z => if hz : z ∈ ball (0 : E) 1 then
    LinearMap.mkContinuous
      ({ toFun := fun v =>
          LinearMap.mkContinuous
            ({ toFun := fun ξ => fderiv ℝ (L ξ) z v
               map_add' := fun ξ₁ ξ₂ => by dsimp only; rw [hfd_add ξ₁ ξ₂ z hz]; rfl
               map_smul' := fun a ξ => by dsimp only; rw [hfd_smul a ξ z hz]; rfl } : X →ₗ[ℝ] F)
            (C * ‖v‖) (fun ξ => by
              calc ‖fderiv ℝ (L ξ) z v‖ ≤ ‖fderiv ℝ (L ξ) z‖ * ‖v‖ := le_opNorm _ v
                _ ≤ (C * ‖ξ‖) * ‖v‖ := by gcongr; exact hL1 ξ z hz
                _ = C * ‖v‖ * ‖ξ‖ := by ring)
         map_add' := fun v₁ v₂ => by ext ξ; simp
         map_smul' := fun a v => by ext ξ; simp } : E →ₗ[ℝ] (X →L[ℝ] F))
      C (fun v => by
        refine opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v)) fun ξ => ?_
        calc ‖fderiv ℝ (L ξ) z v‖ ≤ ‖fderiv ℝ (L ξ) z‖ * ‖v‖ := le_opNorm _ v
          _ ≤ (C * ‖ξ‖) * ‖v‖ := by gcongr; exact hL1 ξ z hz
          _ = C * ‖v‖ * ‖ξ‖ := by ring) else 0, ?_, ?_⟩
  · intro z hz v ξ; simp only [dif_pos hz, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  · intro z hz; simp only [dif_pos hz]; exact LinearMap.mkContinuous_norm_le _ hC _

lemma linear_core_eval_exists_B₂ {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →ₗ[ℝ] (E → F)) {C : ℝ} (hC : 0 ≤ C)
    (hdiff0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (L ξ) z)
    (hdiff1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (fderiv ℝ (L ξ)) z)
    (hL2 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖) :
    ∃ B₂ : E → (E →L[ℝ] E →L[ℝ] (X →L[ℝ] F)),
      (∀ z ∈ ball (0 : E) 1, ∀ v₁ v₂ : E, ∀ ξ : X,
        B₂ z v₁ v₂ ξ = fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂) ∧
      (∀ z ∈ ball (0 : E) 1, ∀ v₁ v₂ : E, ∀ ξ : X,
        ‖B₂ z v₁ v₂ ξ‖ ≤ C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖) := by
  classical
  have hfd_add : ∀ ξ₁ ξ₂ : X, ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (L (ξ₁ + ξ₂)) z = fderiv ℝ (L ξ₁) z + fderiv ℝ (L ξ₂) z := fun ξ₁ ξ₂ z hz => by
    have hfun : L (ξ₁ + ξ₂) = fun w => L ξ₁ w + L ξ₂ w := by ext w; simp
    rw [hfun]
    exact ((hdiff0 ξ₁ z hz).hasFDerivAt.add (hdiff0 ξ₂ z hz).hasFDerivAt).fderiv
  have hfd_smul : ∀ (a : ℝ) (ξ : X), ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (L (a • ξ)) z = a • fderiv ℝ (L ξ) z := fun a ξ z hz => by
    have hfun : L (a • ξ) = fun w => a • L ξ w := by ext w; simp
    rw [hfun]
    exact ((hdiff0 ξ z hz).hasFDerivAt.const_smul a).fderiv
  have hfd2_add : ∀ ξ₁ ξ₂ : X, ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (fderiv ℝ (L (ξ₁ + ξ₂))) z =
        fderiv ℝ (fderiv ℝ (L ξ₁)) z + fderiv ℝ (fderiv ℝ (L ξ₂)) z := fun ξ₁ ξ₂ z hz => by
    have hfeq : fderiv ℝ (L (ξ₁ + ξ₂)) =ᶠ[𝓝 z] fun w => fderiv ℝ (L ξ₁) w + fderiv ℝ (L ξ₂) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hfd_add ξ₁ ξ₂ w hw
    rw [hfeq.fderiv_eq]
    exact ((hdiff1 ξ₁ z hz).hasFDerivAt.add (hdiff1 ξ₂ z hz).hasFDerivAt).fderiv
  have hfd2_smul : ∀ (a : ℝ) (ξ : X), ∀ z ∈ ball (0 : E) 1,
      fderiv ℝ (fderiv ℝ (L (a • ξ))) z = a • fderiv ℝ (fderiv ℝ (L ξ)) z := fun a ξ z hz => by
    have hfeq : fderiv ℝ (L (a • ξ)) =ᶠ[𝓝 z] fun w => a • fderiv ℝ (L ξ) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hfd_smul a ξ w hw
    rw [hfeq.fderiv_eq]
    exact ((hdiff1 ξ z hz).hasFDerivAt.const_smul a).fderiv
  have hpt : ∀ z ∈ ball (0 : E) 1, ∃ T : E →L[ℝ] E →L[ℝ] (X →L[ℝ] F),
      ∀ v₁ v₂ : E, ∀ ξ : X, T v₁ v₂ ξ = fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂ := by
    intro z hz
    let g : E → E → (X →L[ℝ] F) := fun v₁ v₂ =>
      LinearMap.mkContinuous
        ({ toFun := fun ξ => fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂
           map_add' := fun ξ₁ ξ₂ => by dsimp only; rw [hfd2_add ξ₁ ξ₂ z hz]; rfl
           map_smul' := fun a ξ => by dsimp only; rw [hfd2_smul a ξ z hz]; rfl } : X →ₗ[ℝ] F)
        (C * ‖v₁‖ * ‖v₂‖) (fun ξ => by
          calc ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂‖
              ≤ ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁‖ * ‖v₂‖ := le_opNorm _ v₂
            _ ≤ (‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ * ‖v₁‖) * ‖v₂‖ := by gcongr; exact le_opNorm _ v₁
            _ ≤ ((C * ‖ξ‖) * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hL2 ξ z hz
            _ = C * ‖v₁‖ * ‖v₂‖ * ‖ξ‖ := by ring)
    obtain ⟨T, hT⟩ := linear_core_eval_mkB₂ (Y := X →L[ℝ] F) hC g
      (fun v₁ v₂ w₂ => by ext ξ; simp [g])
      (fun a v₁ v₂ => by ext ξ; simp [g])
      (fun v₁ w₁ v₂ => by ext ξ; simp [g])
      (fun a v₁ v₂ => by ext ξ; simp [g])
      (fun v₁ v₂ => by
        refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hC (norm_nonneg v₁)) (norm_nonneg v₂)) fun ξ => ?_
        simp only [g, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂‖
            ≤ ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁‖ * ‖v₂‖ := le_opNorm _ v₂
          _ ≤ (‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ * ‖v₁‖) * ‖v₂‖ := by gcongr; exact le_opNorm _ v₁
          _ ≤ ((C * ‖ξ‖) * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hL2 ξ z hz
          _ = C * ‖v₁‖ * ‖v₂‖ * ‖ξ‖ := by ring)
    exact ⟨T, fun v₁ v₂ ξ => by rw [hT v₁ v₂]; rfl⟩
  refine ⟨fun z => if hz : z ∈ ball (0 : E) 1 then (hpt z hz).choose else 0, ?_, ?_⟩
  · intro z hz v₁ v₂ ξ
    simp only [dif_pos hz]
    exact (hpt z hz).choose_spec v₁ v₂ ξ
  · intro z hz v₁ v₂ ξ
    simp only [dif_pos hz]
    rw [(hpt z hz).choose_spec v₁ v₂ ξ]
    calc ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂‖
        ≤ ‖fderiv ℝ (fderiv ℝ (L ξ)) z v₁‖ * ‖v₂‖ := le_opNorm _ v₂
      _ ≤ (‖fderiv ℝ (fderiv ℝ (L ξ)) z‖ * ‖v₁‖) * ‖v₂‖ := by gcongr; exact le_opNorm _ v₁
      _ ≤ ((C * ‖ξ‖) * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hL2 ξ z hz
      _ = C * ‖ξ‖ * ‖v₁‖ * ‖v₂‖ := by ring

private lemma linear_core_eval_B₂_cont_aux {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ} (hC : 0 ≤ C)
    (B₂ : E → (E →L[ℝ] E →L[ℝ] Y))
    (hB₂_pt : ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, ∀ v₁ v₂ : E,
      ‖(B₂ y - B₂ z) v₁ v₂‖ ≤ C * ‖y - z‖ * ‖v₁‖ * ‖v₂‖) :
    ContinuousOn B₂ (ball (0 : E) 1) := by
  have hB₂_lip : ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, ‖B₂ y - B₂ z‖ ≤ C * ‖y - z‖ :=
    fun z hz y hy => by
      refine opNorm_le_bound _ (mul_nonneg hC (norm_nonneg (y - z))) fun v₁ => ?_
      refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hC (norm_nonneg (y - z))) (norm_nonneg v₁)) fun v₂ => ?_
      exact hB₂_pt z hz y hy v₁ v₂
  have hlip : LipschitzOnWith ⟨C, hC⟩ B₂ (ball (0 : E) 1) := by
    intro y hy z hz
    rw [edist_dist, edist_dist, dist_eq_norm (B₂ y) (B₂ z), dist_eq_norm y z,
      ← ENNReal.ofReal_coe_nnreal]
    dsimp only [NNReal.coe_mk]
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hB₂_lip z hz y hy)
  exact hlip.continuousOn

lemma linear_core_eval_B₂_cont {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : X →ₗ[ℝ] (E → F)} {C : ℝ} (hC : 0 ≤ C)
    (B₂ : E → (E →L[ℝ] E →L[ℝ] (X →L[ℝ] F)))
    (hB₂_apply : ∀ z ∈ ball (0 : E) 1, ∀ v₁ v₂ : E, ∀ ξ : X,
      B₂ z v₁ v₂ ξ = fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂)
    (hfd2_lip : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      ‖fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖ * ‖y - z‖) :
    ContinuousOn B₂ (ball (0 : E) 1) :=
  linear_core_eval_B₂_cont_aux (Y := X →L[ℝ] F) hC B₂ fun z hz y hy v₁ v₂ => by
    refine opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg (y - z))) (norm_nonneg v₁)) (norm_nonneg v₂))
      fun ξ => ?_
    have hev : (B₂ y - B₂ z) v₁ v₂ ξ =
        (fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z) v₁ v₂ := by
      simp only [ContinuousLinearMap.sub_apply, hB₂_apply y hy, hB₂_apply z hz]
    rw [hev]
    calc ‖(fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z) v₁ v₂‖
        ≤ ‖(fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z) v₁‖ * ‖v₂‖ := le_opNorm _ v₂
      _ ≤ (‖fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z‖ * ‖v₁‖) * ‖v₂‖ := by
          gcongr; exact le_opNorm _ v₁
      _ ≤ ((C * ‖ξ‖ * ‖y - z‖) * ‖v₁‖) * ‖v₂‖ := by gcongr; exact hfd2_lip ξ z hz y hy
      _ = C * ‖y - z‖ * ‖v₁‖ * ‖v₂‖ * ‖ξ‖ := by ring

private lemma linear_core_eval_B₁_has_aux {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ} (hC : 0 ≤ C)
    (B₁ : E → (E →L[ℝ] Y))
    (B₂ : E → (E →L[ℝ] E →L[ℝ] Y))
    (hrem_pt : ∀ z ∈ ball (0 : E) 1, ∀ h : E, z + h ∈ ball (0 : E) 1 → ∀ v : E,
      ‖(B₁ (z + h) - B₁ z - B₂ z h) v‖ ≤ C * ‖h‖ ^ 2 * ‖v‖) :
    ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₁ (B₂ z) z := fun z hz => by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have hr : 0 < c / (C + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ hr)] with h hh
  have hhδ : ‖h‖ < δ := (mem_ball_zero_iff.mp hh).trans_le (min_le_left _ _)
  have hhc : ‖h‖ < c / (C + 1) := (mem_ball_zero_iff.mp hh).trans_le (min_le_right _ _)
  have hzh : z + h ∈ ball (0 : E) 1 := hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hhδ)
  have hrem : ‖B₁ (z + h) - B₁ z - B₂ z h‖ ≤ C * ‖h‖ ^ 2 :=
    opNorm_le_bound _ (mul_nonneg hC (sq_nonneg ‖h‖)) (hrem_pt z hz h hzh)
  calc ‖B₁ (z + h) - B₁ z - B₂ z h‖ ≤ C * ‖h‖ ^ 2 := hrem
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ((C + 1) * (c / (C + 1))) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        calc C * ‖h‖ ≤ (C + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
          _ ≤ (C + 1) * (c / (C + 1)) := mul_le_mul_of_nonneg_left hhc.le (by linarith)
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ c (by linarith)]

lemma linear_core_eval_B₁_has {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : X →ₗ[ℝ] (E → F)} {C : ℝ} (hC : 0 ≤ C)
    (B₁ : E → (E →L[ℝ] (X →L[ℝ] F)))
    (B₂ : E → (E →L[ℝ] E →L[ℝ] (X →L[ℝ] F)))
    (hB₁_apply : ∀ z ∈ ball (0 : E) 1, ∀ v : E, ∀ ξ : X, B₁ z v ξ = fderiv ℝ (L ξ) z v)
    (hB₂_apply : ∀ z ∈ ball (0 : E) 1, ∀ v₁ v₂ : E, ∀ ξ : X,
      B₂ z v₁ v₂ ξ = fderiv ℝ (fderiv ℝ (L ξ)) z v₁ v₂)
    (hdiff1 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (fderiv ℝ (L ξ)) z)
    (hfd2_lip : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      ‖fderiv ℝ (fderiv ℝ (L ξ)) y - fderiv ℝ (fderiv ℝ (L ξ)) z‖ ≤ C * ‖ξ‖ * ‖y - z‖) :
    ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₁ (B₂ z) z :=
  linear_core_eval_B₁_has_aux (Y := X →L[ℝ] F) hC B₁ B₂ fun z hz h hzh v => by
    refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hC (sq_nonneg ‖h‖)) (norm_nonneg v)) fun ξ => ?_
    have hev : (B₁ (z + h) - B₁ z - B₂ z h) v ξ =
        (fderiv ℝ (L ξ) (z + h) - fderiv ℝ (L ξ) z - fderiv ℝ (fderiv ℝ (L ξ)) z h) v := by
      simp only [ContinuousLinearMap.sub_apply, hB₁_apply (z + h) hzh, hB₁_apply z hz,
        hB₂_apply z hz]
    rw [hev]
    have hseg_sub : segment ℝ z (z + h) ⊆ ball (0 : E) 1 :=
      (convex_ball (0 : E) 1).segment_subset hz hzh
    have hsub_le : ‖fderiv ℝ (L ξ) (z + h) - fderiv ℝ (L ξ) z - fderiv ℝ (fderiv ℝ (L ξ)) z h‖ ≤
        C * ‖ξ‖ * ‖h‖ ^ 2 := by
      let g : E → (E →L[ℝ] F) :=
        fun w => fderiv ℝ (L ξ) w - fderiv ℝ (fderiv ℝ (L ξ)) z w
      have hg_eq : g (z + h) - g z =
          fderiv ℝ (L ξ) (z + h) - fderiv ℝ (L ξ) z - fderiv ℝ (fderiv ℝ (L ξ)) z h := by
        simp only [g, map_add]; abel
      rw [← hg_eq]
      have hdiff_g : ∀ w ∈ segment ℝ z (z + h), DifferentiableAt ℝ g w := fun w hw =>
        (hdiff1 ξ w (hseg_sub hw)).sub (fderiv ℝ (fderiv ℝ (L ξ)) z).differentiableAt
      have hbd_g : ∀ w ∈ segment ℝ z (z + h), ‖fderiv ℝ g w‖ ≤ C * ‖ξ‖ * ‖h‖ := fun w hw => by
        have hfg : fderiv ℝ g w = fderiv ℝ (fderiv ℝ (L ξ)) w - fderiv ℝ (fderiv ℝ (L ξ)) z :=
          ((hdiff1 ξ w (hseg_sub hw)).hasFDerivAt.sub
            (fderiv ℝ (fderiv ℝ (L ξ)) z).hasFDerivAt).fderiv
        rw [hfg]
        calc ‖fderiv ℝ (fderiv ℝ (L ξ)) w - fderiv ℝ (fderiv ℝ (L ξ)) z‖
            ≤ C * ‖ξ‖ * ‖w - z‖ := hfd2_lip ξ z hz w (hseg_sub hw)
          _ ≤ C * ‖ξ‖ * ‖h‖ := by
              gcongr
              obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
              have : a • z + b • (z + h) - z = b • h := by
                rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
              rw [this, norm_smul, Real.norm_of_nonneg hb]
              exact mul_le_of_le_one_left (norm_nonneg h) (by linarith)
      have hmvt := (convex_segment z (z + h)).norm_image_sub_le_of_norm_fderiv_le
        hdiff_g hbd_g (left_mem_segment ℝ z (z + h)) (right_mem_segment ℝ z (z + h))
      simpa [add_sub_cancel_left, pow_two, mul_assoc] using hmvt
    calc ‖(fderiv ℝ (L ξ) (z + h) - fderiv ℝ (L ξ) z - fderiv ℝ (fderiv ℝ (L ξ)) z h) v‖
        ≤ ‖fderiv ℝ (L ξ) (z + h) - fderiv ℝ (L ξ) z - fderiv ℝ (fderiv ℝ (L ξ)) z h‖ * ‖v‖ :=
          le_opNorm _ v
      _ ≤ (C * ‖ξ‖ * ‖h‖ ^ 2) * ‖v‖ := by gcongr
      _ = C * ‖h‖ ^ 2 * ‖v‖ * ‖ξ‖ := by ring

lemma linear_core_eval_B₀_has {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : X →ₗ[ℝ] (E → F)} {C : ℝ} (hC : 0 ≤ C)
    (B₀ : E → (X →L[ℝ] F))
    (B₁ : E → (E →L[ℝ] (X →L[ℝ] F)))
    (hB₀_apply : ∀ z ∈ ball (0 : E) 1, ∀ ξ : X, B₀ z ξ = L ξ z)
    (hB₁_apply : ∀ z ∈ ball (0 : E) 1, ∀ v : E, ∀ ξ : X, B₁ z v ξ = fderiv ℝ (L ξ) z v)
    (hdiff0 : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (L ξ) z)
    (hfd1_lip : ∀ ξ : X, ∀ z ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      ‖fderiv ℝ (L ξ) y - fderiv ℝ (L ξ) z‖ ≤ C * ‖ξ‖ * ‖y - z‖) :
    ∀ z ∈ ball (0 : E) 1, HasFDerivAt B₀ (B₁ z) z := fun z hz => by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have hr : 0 < c / (C + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ hr)] with h hh
  have hhδ : ‖h‖ < δ := (mem_ball_zero_iff.mp hh).trans_le (min_le_left _ _)
  have hhc : ‖h‖ < c / (C + 1) := (mem_ball_zero_iff.mp hh).trans_le (min_le_right _ _)
  have hzh : z + h ∈ ball (0 : E) 1 := hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hhδ)
  have hrem : ‖B₀ (z + h) - B₀ z - B₁ z h‖ ≤ C * ‖h‖ ^ 2 := by
    refine opNorm_le_bound _ (mul_nonneg hC (sq_nonneg ‖h‖)) fun ξ => ?_
    have hev : (B₀ (z + h) - B₀ z - B₁ z h) ξ =
        L ξ (z + h) - L ξ z - fderiv ℝ (L ξ) z h := by
      simp only [ContinuousLinearMap.sub_apply, hB₀_apply (z + h) hzh, hB₀_apply z hz,
        hB₁_apply z hz]
    rw [hev]
    have hseg_sub : segment ℝ z (z + h) ⊆ ball (0 : E) 1 :=
      (convex_ball (0 : E) 1).segment_subset hz hzh
    let g : E → F := fun w => L ξ w - fderiv ℝ (L ξ) z w
    have hg_eq : g (z + h) - g z = L ξ (z + h) - L ξ z - fderiv ℝ (L ξ) z h := by
      simp only [g, map_add]; abel
    rw [← hg_eq]
    have hdiff_g : ∀ w ∈ segment ℝ z (z + h), DifferentiableAt ℝ g w := fun w hw =>
      (hdiff0 ξ w (hseg_sub hw)).sub (fderiv ℝ (L ξ) z).differentiableAt
    have hbd_g : ∀ w ∈ segment ℝ z (z + h), ‖fderiv ℝ g w‖ ≤ C * ‖ξ‖ * ‖h‖ := fun w hw => by
      have hfg : fderiv ℝ g w = fderiv ℝ (L ξ) w - fderiv ℝ (L ξ) z :=
        ((hdiff0 ξ w (hseg_sub hw)).hasFDerivAt.sub (fderiv ℝ (L ξ) z).hasFDerivAt).fderiv
      rw [hfg]
      calc ‖fderiv ℝ (L ξ) w - fderiv ℝ (L ξ) z‖
          ≤ C * ‖ξ‖ * ‖w - z‖ := hfd1_lip ξ z hz w (hseg_sub hw)
        _ ≤ C * ‖ξ‖ * ‖h‖ := by
            gcongr
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
            have : a • z + b • (z + h) - z = b • h := by
              rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
            rw [this, norm_smul, Real.norm_of_nonneg hb]
            exact mul_le_of_le_one_left (norm_nonneg h) (by linarith)
    have hmvt := (convex_segment z (z + h)).norm_image_sub_le_of_norm_fderiv_le
      hdiff_g hbd_g (left_mem_segment ℝ z (z + h)) (right_mem_segment ℝ z (z + h))
    have hmvt' : ‖g (z + h) - g z‖ ≤ C * ‖ξ‖ * ‖h‖ ^ 2 := by
      simpa [add_sub_cancel_left, pow_two, mul_assoc] using hmvt
    linarith [show C * ‖ξ‖ * ‖h‖ ^ 2 = C * ‖h‖ ^ 2 * ‖ξ‖ by ring]
  calc ‖B₀ (z + h) - B₀ z - B₁ z h‖ ≤ C * ‖h‖ ^ 2 := hrem
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ((C + 1) * (c / (C + 1))) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        calc C * ‖h‖ ≤ (C + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
          _ ≤ (C + 1) * (c / (C + 1)) := mul_le_mul_of_nonneg_left hhc.le (by linarith)
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ c (by linarith)]

end CoreFieldEvalB

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
