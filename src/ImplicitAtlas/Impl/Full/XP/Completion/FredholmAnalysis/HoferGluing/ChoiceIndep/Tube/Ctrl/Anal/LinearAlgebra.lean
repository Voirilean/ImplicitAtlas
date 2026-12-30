import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.Basic

/-!
# Functional-analytic & linear-algebraic core for `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL`

Provides:
1. `exists_right_inverse_of_surjective_finrank_ker`: Banach right inverse for any surjective
   bounded linear map with finite-dimensional kernel.
2. `neumann_right_inv`: Neumann-series exact right inverse from an approximate right inverse
   with error norm `≤ 1 / 2`.
3. `neumann_quarter_pert_inv`: perturbed right inverse and norm bound `‖y‖ ≤ (4/3) * ‖(D₁ - D₀) v.2‖`
   for a `1/4`-contractive perturbation of `(D₀, Λ)`.
4. `ker_proj_norm_bound`: finite-dimensional isomorphism `Z : K ≃ₗ ker A` giving the uniform
   `W`-norm bound on `κ x` and `L²`-closeness of `κ x` to `g x` without elliptic regularity.
5. `renormTubeDeformFamily`: transports a `FloerTubeDeformFamily` across continuous linear
   equivalences `eW : W₀ ≃L W'`, `eY : Y₀ ≃L Y'`.
6. `proved_subsingleton`: direct proof of `FloerTubeAnalyticControl` when `Subsingleton T.E`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

/-! ### 1. Banach right inverses and Neumann series -/

section BanachRightInv

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem exists_fin_basis_clm {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (r : ℕ) (b : Basis (Fin r) ℝ V) (φ : Fin r → (V →L[ℝ] ℝ)),
      ∀ i v, φ i v = b.repr v i := by
  haveI : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  haveI : T2Space V := ⟨fun x y hxy => by
    have hpos : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos,
      Metric.mem_ball_self hpos, Metric.ball_disjoint_ball (by linarith)⟩⟩
  let r : ℕ := Module.finrank ℝ V
  let b : Basis (Fin r) ℝ V := Module.finBasis ℝ V
  let φ : Fin r → (V →L[ℝ] ℝ) := fun i =>
    let f : V →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
    ⟨f, f.continuous_of_finiteDimensional⟩
  exact ⟨r, b, φ, fun _ _ => rfl⟩

omit [CompleteSpace E] in
private theorem exists_closed_complement_of_finiteDimensional
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ K ⊓ M = ⊥ ∧ K ⊔ M = ⊤ := by
  obtain ⟨r, b, φ, hφ⟩ := exists_fin_basis_clm (V := K)
  have hext : ∀ i : Fin r, ∃ ψ : E →L[ℝ] ℝ, ∀ k : K, ψ k.1 = b.repr k i := by
    intro i
    obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq K (φ i)
    exact ⟨ψ, fun k => (hψ k).trans (hφ i k)⟩
  choose ψ hψ using hext
  let M : Submodule ℝ E := ⨅ i : Fin r, LinearMap.ker (ψ i).toLinearMap
  have hM_closed : IsClosed (M : Set E) := by
    have hM_eq : (M : Set E) = ⋂ i : Fin r, (ψ i) ⁻¹' {(0 : ℝ)} := by
      ext x
      simp only [M, SetLike.mem_coe, Submodule.mem_iInf, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [hM_eq]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (ψ i).continuous
  refine ⟨M, hM_closed, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have hrepr : b.repr ⟨x, hx.1⟩ = 0 := by
      ext i
      rw [← hψ i ⟨x, hx.1⟩]
      exact (Submodule.mem_iInf _).1 hx.2 i
    have hzero : (⟨x, hx.1⟩ : K) = 0 := by
      apply b.repr.injective
      rw [map_zero, hrepr]
    exact congrArg Subtype.val hzero
  · rw [eq_top_iff]
    intro x _
    let k : K := ∑ i : Fin r, (ψ i x) • b i
    have hxk : x - k.1 ∈ M := by
      rw [Submodule.mem_iInf]
      intro j
      change ψ j (x - k.1) = 0
      rw [map_sub, hψ j k]
      have hrepr : b.repr k j = ψ j x := by
        simp only [k, map_sum, _root_.map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hrepr, sub_self]
    have hsum : k.1 + (x - k.1) = x := add_sub_cancel k.1 x
    rw [← hsum]
    exact Submodule.add_mem_sup k.2 hxk

/-- Every surjective bounded linear map between Banach spaces with finite-dimensional kernel
admits a bounded linear right inverse. -/
theorem exists_right_inverse_of_surjective_finrank_ker
    (T : E →L[ℝ] F) (hsurj : Function.Surjective T)
    [FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)] :
    ∃ R : F →L[ℝ] E, ∀ y : F, T (R y) = y := by
  obtain ⟨M, hM_closed, hKM_inf, hKM_sup⟩ :=
    exists_closed_complement_of_finiteDimensional (E := E) (LinearMap.ker T.toLinearMap)
  haveI : CompleteSpace M := hM_closed.completeSpace_coe
  let TM : M →L[ℝ] F := T.comp M.subtypeL
  have hTM_inj : Function.Injective TM := by
    intro x₁ x₂ h
    have hker : x₁.1 - x₂.1 ∈ LinearMap.ker T.toLinearMap := by
      change T (x₁.1 - x₂.1) = 0
      rw [map_sub, sub_eq_zero]
      exact h
    have hsubM : x₁.1 - x₂.1 ∈ M := M.sub_mem x₁.2 x₂.2
    have hbot : x₁.1 - x₂.1 ∈ (⊥ : Submodule ℝ E) := by
      rw [← hKM_inf]; exact ⟨hker, hsubM⟩
    exact Subtype.ext (sub_eq_zero.1 hbot)
  have hTM_surj : Function.Surjective TM := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    have hxmem : x ∈ LinearMap.ker T.toLinearMap ⊔ M := by rw [hKM_sup]; trivial
    obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.1 hxmem
    refine ⟨⟨m, hm⟩, ?_⟩
    change T m = y
    have hTk : T k = 0 := hk
    rw [map_add, hTk, zero_add] at hx
    exact hx
  let e : M ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective TM
    (LinearMap.ker_eq_bot.2 hTM_inj) (LinearMap.range_eq_top.2 hTM_surj)
  refine ⟨M.subtypeL.comp e.symm.toContinuousLinearMap, fun y => ?_⟩
  change e (e.symm y) = y
  exact e.apply_symm_apply y

omit [CompleteSpace E] in
/-- Neumann-series exact right inverse from an approximate right inverse `Q` with
`‖A.comp Q - id‖ ≤ 1 / 2`. -/
theorem neumann_right_inv
    (A : E →L[ℝ] F) (Q : F →L[ℝ] E)
    (hsmall : ‖A.comp Q - ContinuousLinearMap.id ℝ F‖ ≤ (1 / 2 : ℝ)) :
    ∃ R : F →L[ℝ] E, (∀ y : F, A (R y) = y) ∧ ‖R‖ ≤ 2 * ‖Q‖ := by
  let S : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - A.comp Q
  have hS : ‖S‖ ≤ (1 / 2 : ℝ) := by
    have hneg : S = -(A.comp Q - ContinuousLinearMap.id ℝ F) := by
      ext y; simp [S]
    rw [hneg, norm_neg]
    exact hsmall
  let u : (F →L[ℝ] F)ˣ := Units.oneSub S (by linarith)
  let U : F →L[ℝ] F := ↑u⁻¹
  have hu_eq : (u : F →L[ℝ] F) = A.comp Q := by
    change (1 : F →L[ℝ] F) - S = A.comp Q
    ext y
    simp [S]
  have hAU : (A.comp Q).comp U = ContinuousLinearMap.id ℝ F := by
    rw [← hu_eq]
    exact u.mul_inv
  have hU_id : U = ContinuousLinearMap.id ℝ F + S.comp U := by
    have h1 : (ContinuousLinearMap.id ℝ F - S).comp U = ContinuousLinearMap.id ℝ F := by
      have : ContinuousLinearMap.id ℝ F - S = A.comp Q := by ext y; simp [S]
      rw [this]
      exact hAU
    ext y
    have hy := congrArg (fun L : F →L[ℝ] F => L y) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply] at hy ⊢
    exact eq_add_of_sub_eq hy
  have hU_norm : ‖U‖ ≤ 2 := by
    have h1 : ‖U‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ + ‖S.comp U‖ := by
      conv_lhs => rw [hU_id]
      exact norm_add_le _ _
    have h2 : ‖ContinuousLinearMap.id ℝ F‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ‖S.comp U‖ ≤ ‖S‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le S U
    have h4 : ‖S‖ * ‖U‖ ≤ (1 / 2 : ℝ) * ‖U‖ :=
      mul_le_mul_of_nonneg_right hS (norm_nonneg U)
    linarith
  refine ⟨Q.comp U, fun y => ?_, ?_⟩
  · have hy := congrArg (fun L : F →L[ℝ] F => L y) hAU
    simpa [ContinuousLinearMap.comp_apply] using hy
  · calc ‖Q.comp U‖ ≤ ‖Q‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le Q U
      _ ≤ ‖Q‖ * 2 := mul_le_mul_of_nonneg_left hU_norm (norm_nonneg Q)
      _ = 2 * ‖Q‖ := mul_comm _ _

/-- Perturbed right inverse and norm bound on `y` for a `1 / 4`-contractive perturbation
`D₁ - D₀` of a stabilized operator `(D₀, Λ)` with right inverse `R₀`. -/
theorem neumann_quarter_pert_inv
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ} (D₀ D₁ : W →L[ℝ] Y) (Λ : Aux n →ₗ[ℝ] Y)
    (R₀ : Y →L[ℝ] Aux n × W)
    (hR₀ : ∀ y : Y, stabilizedValue D₀ Λ (R₀ y) = y)
    (hpert : ‖(D₁ - D₀).comp ((ContinuousLinearMap.snd ℝ (Aux n) W).comp R₀)‖ ≤ (1 / 4 : ℝ)) :
    (∃ R₁ : Y →L[ℝ] Aux n × W,
      (∀ y : Y, stabilizedValue D₁ Λ (R₁ y) = y) ∧ ‖R₁‖ ≤ (4 / 3 : ℝ) * ‖R₀‖) ∧
    (∀ (v : Aux n × W) (y : Y),
      stabilizedValue D₀ Λ v = 0 →
      stabilizedValue D₁ Λ (v - R₀ y) = 0 →
      ‖y‖ ≤ (4 / 3 : ℝ) * ‖(D₁ - D₀) v.2‖) := by
  let Δ : Y →L[ℝ] Y := (D₁ - D₀).comp ((ContinuousLinearMap.snd ℝ (Aux n) W).comp R₀)
  have hΔ : ‖Δ‖ ≤ (1 / 4 : ℝ) := hpert
  let u : (Y →L[ℝ] Y)ˣ := Units.oneSub (-Δ) (by rw [norm_neg]; linarith)
  let U : Y →L[ℝ] Y := ↑u⁻¹
  have hu_apply : ∀ y : Y, (u : Y →L[ℝ] Y) y = stabilizedValue D₁ Λ (R₀ y) := by
    intro y
    have h1 : (u : Y →L[ℝ] Y) y = y + Δ y := by
      change ((1 : Y →L[ℝ] Y) - (-Δ)) y = y + Δ y
      simp
    calc (u : Y →L[ℝ] Y) y = y + Δ y := h1
      _ = stabilizedValue D₀ Λ (R₀ y) + Δ y := by rw [hR₀ y]
      _ = stabilizedValue D₁ Λ (R₀ y) := by
        change (Λ (R₀ y).1 + D₀ (R₀ y).2) + (D₁ (R₀ y).2 - D₀ (R₀ y).2) = Λ (R₀ y).1 + D₁ (R₀ y).2
        abel
  have hU_id : U = ContinuousLinearMap.id ℝ Y - Δ.comp U := by
    have hmul : ((1 : Y →L[ℝ] Y) + Δ).comp U = ContinuousLinearMap.id ℝ Y := by
      have heq : (1 : Y →L[ℝ] Y) + Δ = (u : Y →L[ℝ] Y) := by
        change (1 : Y →L[ℝ] Y) + Δ = (1 : Y →L[ℝ] Y) - (-Δ)
        ext y; simp
      rw [heq]
      exact u.mul_inv
    ext y
    have hy := congrArg (fun L : Y →L[ℝ] Y => L y) hmul
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.one_apply] at hy ⊢
    exact eq_sub_of_add_eq hy
  have hU_norm : ‖U‖ ≤ (4 / 3 : ℝ) := by
    have h1 : ‖U‖ ≤ ‖ContinuousLinearMap.id ℝ Y‖ + ‖Δ.comp U‖ := by
      conv_lhs => rw [hU_id]
      exact norm_sub_le _ _
    have h2 : ‖ContinuousLinearMap.id ℝ Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ‖Δ.comp U‖ ≤ ‖Δ‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le Δ U
    have h4 : ‖Δ‖ * ‖U‖ ≤ (1 / 4 : ℝ) * ‖U‖ := mul_le_mul_of_nonneg_right hΔ (norm_nonneg U)
    linarith
  constructor
  · refine ⟨R₀.comp U, fun y => ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, ← hu_apply]
      exact congrArg (fun L : Y →L[ℝ] Y => L y) u.mul_inv
    · calc ‖R₀.comp U‖ ≤ ‖R₀‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le R₀ U
        _ ≤ ‖R₀‖ * (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hU_norm (norm_nonneg R₀)
        _ = (4 / 3 : ℝ) * ‖R₀‖ := mul_comm _ _
  · intro v y hv0 h1
    have hsub : stabilizedValue D₁ Λ (R₀ y) = stabilizedValue D₁ Λ v := by
      have hlin : stabilizedValue D₁ Λ (v - R₀ y) =
          stabilizedValue D₁ Λ v - stabilizedValue D₁ Λ (R₀ y) := map_sub _ v (R₀ y)
      rw [hlin, sub_eq_zero] at h1
      exact h1.symm
    have hdiff : stabilizedValue D₁ Λ v = (D₁ - D₀) v.2 := by
      have hv0' : Λ v.1 + D₀ v.2 = 0 := hv0
      change Λ v.1 + D₁ v.2 = D₁ v.2 - D₀ v.2
      have h2 : Λ v.1 = -D₀ v.2 := eq_neg_of_add_eq_zero_left hv0'
      rw [h2, neg_add_eq_sub]
    have huy : (u : Y →L[ℝ] Y) y = (D₁ - D₀) v.2 := by
      rw [hu_apply, hsub, hdiff]
    have hy_eq : y = U ((D₁ - D₀) v.2) := by
      rw [← huy]
      exact (congrArg (fun L : Y →L[ℝ] Y => L y) u.inv_mul).symm
    rw [hy_eq]
    calc ‖U ((D₁ - D₀) v.2)‖ ≤ ‖U‖ * ‖(D₁ - D₀) v.2‖ := U.le_opNorm _
      _ ≤ (4 / 3 : ℝ) * ‖(D₁ - D₀) v.2‖ :=
        mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)

end BanachRightInv

/-! ### 2. Abstract kernel-projection `W`-norm and `L²`-closeness theorem -/

section KernelProjBound

/-- Bilinear-form quadratic helper: triangle inequality for the seminorm `√(B u u)` of any
symmetric positive-semidefinite bilinear form `B`. -/
theorem bilin_sqrt_add_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hNonneg : ∀ u, 0 ≤ B u u) (u v : V) :
    Real.sqrt (B (u + v) (u + v)) ≤ Real.sqrt (B u u) + Real.sqrt (B v v) := by
  have hexp_t : ∀ t : ℝ, B (u + t • v) (u + t • v) =
      B u u + 2 * t * B u v + t ^ 2 * B v v := fun t => by
    rw [map_add B, LinearMap.add_apply, map_add, map_add,
      _root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, _root_.map_smul,
      LinearMap.smul_apply, hSymm v u, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hcs : B u v ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
    by_cases hvv : B v v = 0
    · have h0 : B u v = 0 := by
        by_contra hne
        let t : ℝ := -(B u u + 1) / (2 * B u v)
        have hq : 0 ≤ B (u + t • v) (u + t • v) := hNonneg (u + t • v)
        rw [hexp_t t, hvv] at hq
        have ht : 2 * t * B u v = -(B u u + 1) := by
          dsimp only [t]
          field_simp [hne]
          ring
        linarith
      rw [h0]
      positivity
    · have hvp : 0 < B v v := lt_of_le_of_ne (hNonneg v) (Ne.symm hvv)
      let t : ℝ := -(B u v) / B v v
      have hq : 0 ≤ B (u + t • v) (u + t • v) := hNonneg (u + t • v)
      rw [hexp_t t] at hq
      have hsq : (B u v) ^ 2 ≤ B u u * B v v := by
        have hmul : 0 ≤ B v v * (B u u + 2 * t * B u v + t ^ 2 * B v v) :=
          mul_nonneg hvp.le hq
        have halg : B v v * (B u u + 2 * t * B u v + t ^ 2 * B v v) =
            B u u * B v v - (B u v) ^ 2 := by
          dsimp only [t]
          field_simp [hvp.ne']
          ring
        linarith
      have hprod : Real.sqrt (B u u) * Real.sqrt (B v v) = Real.sqrt (B u u * B v v) :=
        (Real.sqrt_mul (hNonneg u) (B v v)).symm
      rw [hprod]
      exact (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq)
  have hexp : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    rw [map_add B, LinearMap.add_apply, map_add, map_add, hSymm v u]
    ring
  have hle : B (u + v) (u + v) ≤ (Real.sqrt (B u u) + Real.sqrt (B v v)) ^ 2 := by
    rw [hexp]
    have h1 : Real.sqrt (B u u) ^ 2 = B u u := Real.sq_sqrt (hNonneg u)
    have h2 : Real.sqrt (B v v) ^ 2 = B v v := Real.sq_sqrt (hNonneg v)
    nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- Orthogonal projection minimizing property for any symmetric positive-semidefinite bilinear form. -/
theorem bilin_ortho_proj_min {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hNonneg : ∀ u, 0 ≤ B u u)
    {S : Submodule ℝ V} {g p z : V} (hp : p ∈ S) (hz : z ∈ S)
    (hortho : ∀ k ∈ S, B (g - p) k = 0) :
    B (g - p) (g - p) ≤ B (g - z) (g - z) := by
  have hdecomp : g - z = (g - p) + (p - z) := by abel
  rw [hdecomp, map_add B, LinearMap.add_apply, map_add, map_add, hSymm (p - z) (g - p),
    hortho (p - z) (S.sub_mem hp hz)]
  linarith [hNonneg (p - z)]

/-- Core finite-dimensional kernel-projection estimate (`Z : K ≃ₗ ker A`):
gives BOTH the `L²`-closeness of `κ x` to `g x` AND the uniform `E`-norm bound on `κ x`
without needing interior elliptic regularity. -/
theorem ker_proj_norm_bound
    {K E F : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (R₀ : F →L[ℝ] E) (hR₀ : ∀ y : F, A (R₀ y) = y)
    (g : K →ₗ[ℝ] E)
    (κ : K ≃ₗ[ℝ] LinearMap.ker A.toLinearMap)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hNonneg : ∀ u, 0 ≤ B u u)
    (hortho : ∀ (x : K) (k : LinearMap.ker A.toLinearMap), B (g x - (κ x).1) k.1 = 0)
    {c₀ C_g C₀ C_L2 η : ℝ}
    (hc₀ : 0 < c₀) (hCg : 0 ≤ C_g) (hC₀ : 0 ≤ C₀) (hCL2 : 0 ≤ C_L2) (hη : 0 ≤ η)
    (hR₀_norm : ‖R₀‖ ≤ C₀)
    (hg_norm : ∀ x : K, ‖g x‖ ≤ C_g * ‖x‖)
    (hB_le : ∀ e : E, B e e ≤ (C_L2 * ‖e‖) ^ 2)
    (hlower : ∀ x : K, (c₀ * ‖x‖) ^ 2 ≤ B (g x) (g x))
    (hdefect : ∀ x : K, ‖A (g x)‖ ≤ η * ‖x‖)
    (hsmall : C_L2 * C₀ * η ≤ c₀ / 4) :
    (∀ x : K, Real.sqrt (B ((κ x).1 - g x) ((κ x).1 - g x)) ≤ C_L2 * C₀ * η * ‖x‖) ∧
    (∀ x : K, ‖(κ x).1‖ ≤ 2 * (C_g + C₀ * η) * ‖x‖) := by
  let Z : K →ₗ[ℝ] LinearMap.ker A.toLinearMap :=
    { toFun := fun x => ⟨g x - R₀ (A (g x)), by
        change A (g x - R₀ (A (g x))) = 0
        rw [map_sub, hR₀, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by
        change g (x + y) - R₀ (A (g (x + y))) = (g x - R₀ (A (g x))) + (g y - R₀ (A (g y)))
        rw [map_add, map_add, map_add]
        abel)
      map_smul' := fun c x => Subtype.ext (by
        change g (c • x) - R₀ (A (g (c • x))) = c • (g x - R₀ (A (g x)))
        rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, smul_sub]) }
  have hZ_diff_norm : ∀ x : K, ‖(Z x).1 - g x‖ ≤ C₀ * η * ‖x‖ := fun x => by
    have heq : (Z x).1 - g x = -(R₀ (A (g x))) := by simp [Z]
    rw [heq, norm_neg]
    calc ‖R₀ (A (g x))‖ ≤ ‖R₀‖ * ‖A (g x)‖ := R₀.le_opNorm _
      _ ≤ C₀ * (η * ‖x‖) := mul_le_mul hR₀_norm (hdefect x) (norm_nonneg _) hC₀
      _ = C₀ * η * ‖x‖ := by ring
  have hZ_diff_B : ∀ x : K, Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1)) ≤ C_L2 * C₀ * η * ‖x‖ := by
    intro x
    have h1 : B (g x - (Z x).1) (g x - (Z x).1) ≤ (C_L2 * ‖g x - (Z x).1‖) ^ 2 := hB_le _
    have h2 : Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1)) ≤ C_L2 * ‖g x - (Z x).1‖ :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (mul_nonneg hCL2 (norm_nonneg _)))
    have h3 : ‖g x - (Z x).1‖ = ‖(Z x).1 - g x‖ := norm_sub_rev _ _
    rw [h3] at h2
    calc Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1))
        ≤ C_L2 * ‖(Z x).1 - g x‖ := h2
      _ ≤ C_L2 * (C₀ * η * ‖x‖) := mul_le_mul_of_nonneg_left (hZ_diff_norm x) hCL2
      _ = C_L2 * C₀ * η * ‖x‖ := by ring
  have hZ_lower : ∀ x : K, (3 / 4 : ℝ) * c₀ * ‖x‖ ≤ Real.sqrt (B (Z x).1 (Z x).1) := by
    intro x
    have htri := bilin_sqrt_add_le B hSymm hNonneg (Z x).1 (g x - (Z x).1)
    have hsum : (Z x).1 + (g x - (Z x).1) = g x := add_sub_cancel _ _
    rw [hsum] at htri
    have hgl : c₀ * ‖x‖ ≤ Real.sqrt (B (g x) (g x)) :=
      (Real.sqrt_sq (mul_nonneg hc₀.le (norm_nonneg x))).symm.trans_le (Real.sqrt_le_sqrt (hlower x))
    have hd := hZ_diff_B x
    have hsm : C_L2 * C₀ * η * ‖x‖ ≤ (c₀ / 4) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
    linarith
  have hproj_B : ∀ x : K,
      Real.sqrt (B ((κ x).1 - g x) ((κ x).1 - g x)) ≤ C_L2 * C₀ * η * ‖x‖ := by
    intro x
    have hneg : B ((κ x).1 - g x) ((κ x).1 - g x) = B (g x - (κ x).1) (g x - (κ x).1) := by
      have : (κ x).1 - g x = -(g x - (κ x).1) := by abel
      rw [this, map_neg B, LinearMap.neg_apply, map_neg, neg_neg]
    rw [hneg]
    have hmin := bilin_ortho_proj_min B hSymm hNonneg (κ x).2 (Z x).2
      (fun k hk => hortho x ⟨k, hk⟩)
    exact (Real.sqrt_le_sqrt hmin).trans (hZ_diff_B x)
  have hZ_inj : Function.Injective Z := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : B (Z x).1 (Z x).1 = 0 := by rw [hx]; simp
    have hl := hZ_lower x
    rw [h0, Real.sqrt_zero] at hl
    have hx0 : ‖x‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.1 hx0
  haveI : FiniteDimensional ℝ (LinearMap.ker A.toLinearMap) := LinearEquiv.finiteDimensional κ
  have hfinrank : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker A.toLinearMap) :=
    LinearEquiv.finrank_eq κ
  have hZ_surj : Function.Surjective Z :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).1 hZ_inj
  refine ⟨hproj_B, fun x => ?_⟩
  obtain ⟨x', hx'⟩ := hZ_surj (κ x)
  have hdiff_B : Real.sqrt (B (Z (x' - x)).1 (Z (x' - x)).1) ≤ 2 * (C_L2 * C₀ * η) * ‖x‖ := by
    have hsub : (Z (x' - x)).1 = ((κ x).1 - g x) + (g x - (Z x).1) := by
      have : (Z (x' - x)).1 = (Z x').1 - (Z x).1 := by
        rw [map_sub]; rfl
      rw [this, hx']; abel
    rw [hsub]
    calc Real.sqrt (B (((κ x).1 - g x) + (g x - (Z x).1)) (((κ x).1 - g x) + (g x - (Z x).1)))
        ≤ Real.sqrt (B ((κ x).1 - g x) ((κ x).1 - g x)) +
            Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1)) :=
          bilin_sqrt_add_le B hSymm hNonneg _ _
      _ ≤ C_L2 * C₀ * η * ‖x‖ + C_L2 * C₀ * η * ‖x‖ := add_le_add (hproj_B x) (hZ_diff_B x)
      _ = 2 * (C_L2 * C₀ * η) * ‖x‖ := by ring
  have hx'_sub : ‖x' - x‖ ≤ ‖x‖ := by
    have hl := hZ_lower (x' - x)
    have h1 : (3 / 4 : ℝ) * c₀ * ‖x' - x‖ ≤ 2 * (C_L2 * C₀ * η) * ‖x‖ := hl.trans hdiff_B
    have h2 : 2 * (C_L2 * C₀ * η) * ‖x‖ ≤ (c₀ / 2) * ‖x‖ := by
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
      linarith
    have h3 : (3 / 4 : ℝ) * c₀ * ‖x' - x‖ ≤ (c₀ / 2) * ‖x‖ := h1.trans h2
    have h4 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hx'_norm : ‖x'‖ ≤ 2 * ‖x‖ := by
    have htri : ‖x'‖ ≤ ‖x' - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (x' - x) x
    linarith
  have hZ_norm : ‖(Z x').1‖ ≤ (C_g + C₀ * η) * ‖x'‖ := by
    have htri : ‖(Z x').1‖ ≤ ‖g x'‖ + ‖(Z x').1 - g x'‖ := by
      simpa [add_sub_cancel] using norm_add_le (g x') ((Z x').1 - g x')
    have h1 := hg_norm x'
    have h2 := hZ_diff_norm x'
    linarith
  rw [← hx']
  calc ‖(Z x').1‖ ≤ (C_g + C₀ * η) * ‖x'‖ := hZ_norm
    _ ≤ (C_g + C₀ * η) * (2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left hx'_norm (by positivity)
    _ = 2 * (C_g + C₀ * η) * ‖x‖ := by ring

end KernelProjBound

/-! ### 3. Transporting a `FloerTubeDeformFamily` across renorming equivalences -/

section Renorm

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Build a `Conjugation` from `e : W₁ ≃L W` and `f : Y₁ ≃L Y`. -/
def mkConjugation' {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (hD : fredholmCondition D) :
    Conjugation D e f :=
  let kerEquiv : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f) :=
    { toFun := fun a => ⟨e a.1, by
        have ha : D a.1 = 0 := a.2
        change f (D (e.symm (e a.1))) = 0
        rw [e.symm_apply_apply, ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.1, by
        have hb : f (D (e.symm b.1)) = 0 := b.2
        exact f.injective (hb.trans (map_zero f).symm)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun c a => Subtype.ext (_root_.map_smul e c a.1) }
  let cokerEquiv : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f) :=
    Submodule.Quotient.equiv (LinearMap.range D.toLinearMap)
      (LinearMap.range (conjugated D e f).toLinearMap) f.toLinearEquiv (by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          refine ⟨e w, ?_⟩
          change f (D (e.symm (e w))) = f (D w)
          rw [e.symm_apply_apply]
        · rintro ⟨w, rfl⟩
          exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩)
  { ker := kerEquiv
    ker_apply := fun _ => rfl
    coker := cokerEquiv
    coker_apply := fun _ => rfl
    fredholm := by
      have hclosed : IsClosed (LinearMap.range (conjugated D e f).toLinearMap : Set Y) := by
        have hrange : (LinearMap.range (conjugated D e f).toLinearMap : Set Y) =
            f '' (LinearMap.range D.toLinearMap : Set Y₁) := by
          ext y
          simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_image]
          constructor
          · rintro ⟨w, rfl⟩
            exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
            refine ⟨e w, ?_⟩
            change f (D (e.symm (e w))) = f (D w)
            rw [e.symm_apply_apply]
        rw [hrange]
        exact f.toHomeomorph.isClosed_image.mpr hD.1
      letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
      letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
      exact ⟨hclosed, LinearEquiv.finiteDimensional kerEquiv, LinearEquiv.finiteDimensional cokerEquiv⟩ }

private theorem conjugated_trans {W₁ Y₁ W₂ Y₂ W₃ Y₃ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    (D : W₁ →L[ℝ] Y₁) (e₁ : W₁ ≃L[ℝ] W₂) (f₁ : Y₁ ≃L[ℝ] Y₂)
    (e₂ : W₂ ≃L[ℝ] W₃) (f₂ : Y₂ ≃L[ℝ] Y₃) :
    conjugated (conjugated D e₁ f₁) e₂ f₂ = conjugated D (e₁.trans e₂) (f₁.trans f₂) := by
  ext w
  rfl

/-- Transport a `FloerTubeDeformFamily` across Banach space equivalences `eW`, `eY` (e.g. an
equivalent renorming of the transport spaces). -/
def renormTubeDeformFamily
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    {W' Y' : Type}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    (eW : F.transport.W ≃L[ℝ] W') (eY : F.transport.Y ≃L[ℝ] Y') :
    FloerTubeDeformFamily m₁ m₂ A₁ A₂ L :=
  letI := F.dataFam.normedWs
  letI := F.dataFam.spaceWs
  letI := F.dataFam.normedYs
  letI := F.dataFam.spaceYs
  let entry := F.transport.entry.trans eW
  let exit := F.transport.exit.trans eY
  let entry' := F.transport.entry'.trans eW
  let exit' := F.transport.exit'.trans eY
  let conj := mkConjugation' F.d₁.glued.op entry exit F.d₁.glued.fredholm
  let conj' := mkConjugation' F.d₂.glued.op entry' exit' F.d₂.glued.fredholm
  let conjMap : (F.transport.W →L[ℝ] F.transport.Y) → (W' →L[ℝ] Y') :=
    fun D => conjugated D eW eY
  have hconj_cont : Continuous conjMap := by
    have h1 : Continuous (fun D : F.transport.W →L[ℝ] F.transport.Y =>
        D.comp eW.symm.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ W' F.transport.W F.transport.Y).flip
        eW.symm.toContinuousLinearMap).continuous
    have h2 : Continuous (fun D : W' →L[ℝ] F.transport.Y =>
        eY.toContinuousLinearMap.comp D) :=
      (ContinuousLinearMap.compL ℝ W' F.transport.Y Y' eY.toContinuousLinearMap).continuous
    exact h2.comp h1
  let path' : Path (⟨conjugated F.d₁.glued.op entry exit, conj.fredholm⟩ : Locus W' Y')
      (⟨conjugated F.d₂.glued.op entry' exit', conj'.fredholm⟩ : Locus W' Y') :=
    { toFun := fun t =>
        ⟨conjMap (F.transport.path t).1,
          (mkConjugation' (F.transport.path t).1 eW eY (F.transport.path t).2).fredholm⟩
      continuous_toFun :=
        (hconj_cont.comp (continuous_subtype_val.comp F.transport.path.continuous)).subtype_mk _
      source' := Subtype.ext (by
        change conjMap (F.transport.path 0).1 = conjugated F.d₁.glued.op entry exit
        rw [F.transport.path.source]
        exact conjugated_trans F.d₁.glued.op F.transport.entry F.transport.exit eW eY)
      target' := Subtype.ext (by
        change conjMap (F.transport.path 1).1 = conjugated F.d₂.glued.op entry' exit'
        rw [F.transport.path.target]
        exact conjugated_trans F.d₂.glued.op F.transport.entry' F.transport.exit' eW eY) }
  let dataFam' : FloerDataFamily F.d₁.glued F.d₂.glued W' Y' entry exit entry' exit'
      (fun t => (path' t).1) :=
    { weight := F.dataFam.weight
      continuous_weight := F.dataFam.continuous_weight
      weight_zero := F.dataFam.weight_zero
      weight_one := F.dataFam.weight_one
      R := F.dataFam.R
      stage := F.dataFam.stage
      path_zero := F.dataFam.path_zero
      map_zero := F.dataFam.map_zero
      path_one := F.dataFam.path_one
      map_one := F.dataFam.map_one
      minWeight := F.dataFam.minWeight
      minWeight_pos := F.dataFam.minWeight_pos
      minWeight_le := F.dataFam.minWeight_le
      continuous_data := F.dataFam.continuous_data
      Ws := F.dataFam.Ws
      normedWs := F.dataFam.normedWs
      spaceWs := F.dataFam.spaceWs
      Ys := F.dataFam.Ys
      normedYs := F.dataFam.normedYs
      spaceYs := F.dataFam.spaceYs
      src := F.dataFam.src
      tgt := F.dataFam.tgt
      op := F.dataFam.op
      models := F.dataFam.models
      Φ := fun t => eW.symm.trans (F.dataFam.Φ t)
      Ψ := fun t => eY.symm.trans (F.dataFam.Ψ t)
      srcTransport := F.dataFam.srcTransport
      tgtTransport := F.dataFam.tgtTransport
      srcTransport_zero := F.dataFam.srcTransport_zero
      tgtTransport_zero := F.dataFam.tgtTransport_zero
      continuous_srcTransport := F.dataFam.continuous_srcTransport
      continuous_tgtTransport := F.dataFam.continuous_tgtTransport
      src_rep := fun t w ξ h => F.dataFam.src_rep t (eW.symm w) ξ h
      tgt_rep := fun t w η h => F.dataFam.tgt_rep t (eY.symm w) η h
      entry_rep := fun w ξ h => by
        have : eW.symm (entry w) = F.transport.entry w := eW.symm_apply_apply _
        change (F.dataFam.src 0).rel (F.dataFam.Φ 0 (eW.symm (entry w))) ξ
        rw [this]
        exact F.dataFam.entry_rep w ξ h
      exit_rep := fun w η h => by
        have : eY.symm (exit w) = F.transport.exit w := eY.symm_apply_apply _
        change (F.dataFam.tgt 0).rel (F.dataFam.Ψ 0 (eY.symm (exit w))) η
        rw [this]
        exact F.dataFam.exit_rep w η h
      entry_rep' := fun w ξ h => by
        have : eW.symm (entry' w) = F.transport.entry' w := eW.symm_apply_apply _
        change (F.dataFam.src 1).rel (F.dataFam.Φ 1 (eW.symm (entry' w))) ξ
        rw [this]
        exact F.dataFam.entry_rep' w ξ h
      exit_rep' := fun w η h => by
        have : eY.symm (exit' w) = F.transport.exit' w := eY.symm_apply_apply _
        change (F.dataFam.tgt 1).rel (F.dataFam.Ψ 1 (eY.symm (exit' w))) η
        rw [this]
        exact F.dataFam.exit_rep' w η h
      path_eq := fun t => by
        change conjugated (F.transport.path t).1 eW eY =
          conjugated (F.dataFam.op t) (eW.symm.trans (F.dataFam.Φ t)).symm
            (eY.symm.trans (F.dataFam.Ψ t)).symm
        rw [F.dataFam.path_eq t]
        ext w
        rfl }
  { d₁ := F.d₁
    d₂ := F.d₂
    preglue₁ := F.preglue₁
    l2Full₁ := F.l2Full₁
    preglue₂ := F.preglue₂
    l2Full₂ := F.l2Full₂
    transport :=
      { W := W'
        Y := Y'
        entry := entry
        exit := exit
        entry' := entry'
        exit' := exit'
        conj := conj
        conj' := conj'
        path := path'
        geometric := ⟨dataFam'⟩ }
    dataFam := dataFam'
    weight_const := F.weight_const
    path_const := F.path_const
    map_agree_outside := F.map_agree_outside
    srcTransport_outside := F.srcTransport_outside
    tgtTransport_outside := F.tgtTransport_outside }

end Renorm

/-! ### 4. Subsingleton target case (`¬ Nontrivial T.E`) -/

section SubsingletonTarget

private theorem sourceModel_subsingleton {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hE : Subsingleton x.raw.target.E) (ms : FloerSourceModel x W) : Subsingleton W := by
  refine ⟨fun w₁ w₂ => ?_⟩
  obtain ⟨ξ₁, hξ₁⟩ := ms.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := ms.isRealization.exists_rep w₂
  have hξ : ξ₁ = ξ₂ := funext fun y => hE.elim (ξ₁ y) (ξ₂ y)
  rw [hξ] at hξ₁
  exact ms.rel_injective hξ₁ hξ₂

private theorem targetModel_subsingleton {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hE : Subsingleton x.raw.target.E) (mt : FloerTargetModel x Y) : Subsingleton Y := by
  refine ⟨fun y₁ y₂ => ?_⟩
  obtain ⟨η₁, hη₁⟩ := mt.isRealization.exists_rep y₁
  obtain ⟨η₂, hη₂⟩ := mt.isRealization.exists_rep y₂
  have hη : η₁ = η₂ := funext fun y => ContinuousLinearMap.ext fun v => hE.elim (η₁ y v) (η₂ y v)
  rw [hη] at hη₁
  exact mt.isRealization.unique y₁ y₂ η₂ hη₁ hη₂

private theorem aux_heq_addCases {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {n₁ n₂ n₁' n₂' : ℕ}
    {L₁ : Aux n₁ →ₗ[ℝ] m₁.Y} {L₂ : Aux n₂ →ₗ[ℝ] m₂.Y}
    {L₁' : Aux n₁' →ₗ[ℝ] m₁.Y} {L₂' : Aux n₂' →ₗ[ℝ] m₂.Y}
    (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂') (hL₁ : HEq L₁ L₁') (hL₂ : HEq L₂ L₂')
    (e₁ : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (e₂ : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂'))
    (he₁ : ∀ a₁ a₂ i, e₁ (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (he₂ : ∀ a₁ a₂ i, e₂ (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (x₁ : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂)
    (x₂ : stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂')
    (hx : HEq x₁ x₂)
    (a₂ : Aux (n₁' + n₂'))
    (ha : HEq (e₁ ((x₁.1 : Aux n₁ × m₁.W).1, (x₁.2 : Aux n₂ × m₂.W).1)) a₂) :
    a₂ = e₂ ((x₂.1 : Aux n₁' × m₁.W).1, (x₂.2 : Aux n₂' × m₂.W).1) := by
  subst hn₁; subst hn₂
  obtain rfl := eq_of_heq hL₁
  obtain rfl := eq_of_heq hL₂
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq ha
  ext i
  rw [he₁, he₂]

private theorem ker_fst_ne_zero_of_heq {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₂ : FloerGluingDiagram m₁ m₂} [Subsingleton d₂.glued.W]
    {n₁ n₂ n₁' n₂' : ℕ}
    {L₁ : Aux n₁ →ₗ[ℝ] m₁.Y} {L₂ : Aux n₂ →ₗ[ℝ] m₂.Y}
    {L₁' : Aux n₁' →ₗ[ℝ] m₁.Y} {L₂' : Aux n₂' →ₗ[ℝ] m₂.Y}
    {L₃' : Aux (n₁' + n₂') →ₗ[ℝ] d₂.glued.Y}
    (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂') (hL₁ : HEq L₁ L₁') (hL₂ : HEq L₂ L₂')
    (κ₂ : (stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂') ≃ₗ[ℝ]
      stabilizedKernel d₂.glued.op L₃')
    (x₁ : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂)
    (x₂ : stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂')
    (hx : HEq x₁ x₂) (hxne : x₁ ≠ 0) :
    (κ₂ x₂ : Aux (n₁' + n₂') × d₂.glued.W).1 ≠ 0 := by
  subst hn₁; subst hn₂
  obtain rfl := eq_of_heq hL₁
  obtain rfl := eq_of_heq hL₂
  obtain rfl := eq_of_heq hx
  intro h0
  apply hxne
  have hκ₂0 : κ₂ x₁ = 0 := Subtype.ext (Prod.ext h0 (Subsingleton.elim _ _))
  exact κ₂.injective (hκ₂0.trans (map_zero κ₂).symm)

/-- Direct proof of `FloerTubeAnalyticControl` when `T.E` is a subsingleton (0-dimensional target). -/
theorem proved_subsingleton {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hE : Subsingleton T.E)
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∃ F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L,
        ∀ (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
          (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
            stabilizedKernel F.d₁.glued.op S₁.L₃)
          (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
            stabilizedKernel F.d₂.glued.op S₂.L₃),
          S₁.Matches C₁ C₂ I → S₁.Glued κ₁ →
          S₂.Matches C₁ C₂ I → S₂.Glued κ₂ →
          Nonempty (FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂) := by
  obtain ⟨L₀, hF⟩ := Tube.Geom.proved m₁ m₂ hm A₁ A₂
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨F⟩ := hF L hL
  refine ⟨F, fun S₁ S₂ κ₁ κ₂ hM₁ hG₁ hM₂ hG₂ => ?_⟩
  haveI hW₁ : Subsingleton m₁.W := sourceModel_subsingleton hE m₁.src
  haveI hW₂ : Subsingleton m₂.W := sourceModel_subsingleton hE m₂.src
  haveI hWg₁ : Subsingleton F.d₁.glued.W := sourceModel_subsingleton hE F.d₁.glued.src
  haveI hWg₂ : Subsingleton F.d₂.glued.W := sourceModel_subsingleton hE F.d₂.glued.src
  haveI hYg₁ : Subsingleton F.d₁.glued.Y := targetModel_subsingleton hE F.d₁.glued.tgt
  haveI hYg₂ : Subsingleton F.d₂.glued.Y := targetModel_subsingleton hE F.d₂.glued.tgt
  haveI hWtr : Subsingleton F.transport.W := F.transport.entry.symm.injective.subsingleton
  haveI hYtr : Subsingleton F.transport.Y := F.transport.exit.symm.injective.subsingleton
  refine ⟨{
    R₀ := 0
    R₀_right_inv := fun _ => Subsingleton.elim _ _
    pert_small := fun t => by
      have h0 : ((F.transport.path t).1 - (F.transport.path 0).1).comp
          ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp
            (0 : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W)) = 0 := by
        ext y; simp
      rw [h0, norm_zero]
      norm_num
    endpoint_l2_close := fun x₁ x₂ hx hxne y a₂ _ ha₂ => by
      have hproj_id : ∀ {d : FloerGluingDiagram m₁ m₂} (S : FloerStabilization d)
          [Subsingleton d.glued.W] [Subsingleton d.glued.Y]
          (x : stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂),
          S.proj (d.preglueKernel S.e S.L₁ S.L₂ x) = d.preglueKernel S.e S.L₁ S.L₂ x := by
        intro d S _ _ x
        let g := d.preglueKernel S.e S.L₁ S.L₂ x
        have hg_ker : g ∈ LinearMap.ker (augmented d.glued.op S.L₃).toLinearMap :=
          Subsingleton.elim _ _
        have hdiff_ker : g - S.proj g ∈ LinearMap.ker (augmented d.glued.op S.L₃).toLinearMap :=
          Submodule.sub_mem _ hg_ker (S.proj_mem x)
        have hortho := S.proj_ortho x ⟨g - S.proj g, hdiff_ker⟩
        have hW0 : (⟨g.2 - (S.proj g).2, d.L2Sub.sub_mem
            (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S.kernel_le _ (S.proj_mem x))⟩ : d.L2Sub) = 0 := Subtype.ext (Subsingleton.elim _ _)
        rw [hW0, map_zero, LinearMap.zero_apply, add_zero] at hortho
        have h1 : g.1 - (S.proj g).1 = 0 := (S.innerF_pos _).1 hortho
        exact Prod.ext (sub_eq_zero.1 h1).symm (Subsingleton.elim _ _)
      have hκ₁ : (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W) =
          F.d₁.preglueKernel S₁.e S₁.L₁ S₁.L₂ x₁ := by
        rw [hG₁ x₁, hproj_id S₁ x₁]
      have hκ₂ : (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W) =
          F.d₂.preglueKernel S₂.e S₂.L₁ S₂.L₂ x₂ := by
        rw [hG₂ x₂, hproj_id S₂ x₂]
      have ha₁_eq : (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1 =
          S₁.e ((x₁.1 : Aux S₁.n₁ × m₁.W).1, (x₁.2 : Aux S₁.n₂ × m₂.W).1) := by
        rw [hκ₁]; rfl
      have ha₂_eq : (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1 =
          S₂.e ((x₂.1 : Aux S₂.n₁ × m₁.W).1, (x₂.2 : Aux S₂.n₂ × m₂.W).1) := by
        rw [hκ₂]; rfl
      have ha2' : HEq (S₁.e ((x₁.1 : Aux S₁.n₁ × m₁.W).1, (x₁.2 : Aux S₁.n₂ × m₂.W).1)) a₂ := by
        have hsub0 : (((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
            F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2) -
            (0 : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W) y).1 =
            S₁.e ((x₁.1 : Aux S₁.n₁ × m₁.W).1, (x₁.2 : Aux S₁.n₂ × m₂.W).1) := by
          simp [ha₁_eq]
        rw [← hsub0]
        exact ha₂
      have ha_eq : a₂ = (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1 := by
        rw [ha₂_eq]
        exact aux_heq_addCases (hM₁.1.trans hM₂.1.symm) (hM₁.2.1.trans hM₂.2.1.symm)
          (hM₁.2.2.1.trans hM₂.2.2.1.symm) (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm)
          S₁.e S₂.e S₁.e_apply S₂.e_apply x₁ x₂ hx a₂ ha2'
      have hu2_ne : (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1 ≠ 0 :=
        ker_fst_ne_zero_of_heq (hM₁.1.trans hM₂.1.symm) (hM₁.2.1.trans hM₂.2.1.symm)
          (hM₁.2.2.1.trans hM₂.2.2.1.symm) (hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm)
          κ₂ x₁ x₂ hx hxne
      dsimp only
      have hterm1 : S₂.innerF (a₂ - (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1)
          (a₂ - (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1) = 0 := by
        rw [ha_eq, sub_self, map_zero]
      have hterm2 : F.d₂.inner ⟨F.transport.entry'.symm
          (((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
            F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2) -
            (0 : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W) y).2 -
          (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2,
          F.l2Full₂.symm ▸ Submodule.mem_top⟩
          ⟨F.transport.entry'.symm
          (((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
            F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2) -
            (0 : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W) y).2 -
          (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2,
          F.l2Full₂.symm ▸ Submodule.mem_top⟩ = 0 := by
        have hw0 : (⟨F.transport.entry'.symm
          (((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
            F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2) -
            (0 : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W) y).2 -
          (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2,
          F.l2Full₂.symm ▸ Submodule.mem_top⟩ : F.d₂.L2Sub) = 0 :=
          Subtype.ext (Subsingleton.elim _ _)
        rw [hw0, map_zero]
      rw [hterm1, hterm2, add_zero]
      have hpos : 0 < S₂.innerF (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1
          (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1 :=
        lt_of_le_of_ne (S₂.innerF_nonneg _) (fun h => hu2_ne ((S₂.innerF_pos _).1 h.symm))
      have hnn := F.d₂.inner_nonneg ⟨(κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2,
        F.l2Full₂.symm ▸ Submodule.mem_top⟩
      linarith }⟩

end SubsingletonTarget

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
