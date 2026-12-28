import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.DirectSumOrient

/-!
# The `SO(2)` rotation argument for unitary gauge sign triviality

Proves the pure Banach-space Fredholm determinant-line theorem `gauge_sign_of_complex_partner`:
if a Fredholm operator `D : W →L[ℝ] Y` and `ℂ`-linear automorphisms `(e, f)` admit a `ℂ`-linear
Fredholm partner `B : W →L[ℝ] Y` such that `conj D e f - D`, `conj B e f - B`, `(f - id) ∘ (B - D)`,
and `(B - D) ∘ (e⁻¹ - id)` are compact, then the straight-line compact perturbation comparison
between `D` and `conj D e f` agrees with the canonical conjugation orientation comparison.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

section CompactHelpers

variable {W Y W₁ Y₁ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

theorem isCompactOperator_comp_clm_left {T : W →L[ℝ] Y} (hT : IsCompactOperator T)
    (L : Y →L[ℝ] Y₁) : IsCompactOperator (L.comp T) := by
  change IsCompactOperator (L.comp T).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (L.comp T).toLinearMap zero_lt_one]
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : W) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hT
  have hLK : IsCompact (L '' closure (T '' Metric.closedBall (0 : W) 1)) :=
    hK.image L.continuous
  refine IsCompact.of_isClosed_subset hLK isClosed_closure (closure_minimal ?_ hLK.isClosed)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨T w, subset_closure ⟨w, hw, rfl⟩, rfl⟩

theorem isCompactOperator_comp_clm_right {T : W →L[ℝ] Y} (hT : IsCompactOperator T)
    (R : W₁ →L[ℝ] W) : IsCompactOperator (T.comp R) := by
  change IsCompactOperator (T.comp R).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T.comp R).toLinearMap zero_lt_one]
  set r : ℝ := max 1 ‖R‖
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : W) r)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap hr).mp hT
  refine IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨w, hw, rfl⟩
  refine subset_closure ⟨R w, ?_, rfl⟩
  rw [mem_closedBall_zero_iff] at hw ⊢
  exact (R.le_opNorm w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg R)).trans (by
    rw [mul_one]; exact le_max_right _ _))

theorem isCompactOperator_block {T₁₁ T₁₂ T₂₁ T₂₂ : W →L[ℝ] Y}
    (h₁₁ : IsCompactOperator T₁₁) (h₁₂ : IsCompactOperator T₁₂)
    (h₂₁ : IsCompactOperator T₂₁) (h₂₂ : IsCompactOperator T₂₂) :
    IsCompactOperator
      (((T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)).prod
        (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W))) :
        (W × W) →L[ℝ] (Y × Y)) := by
  have h1 : IsCompactOperator (T₁₁.comp (ContinuousLinearMap.fst ℝ W W) +
      T₁₂.comp (ContinuousLinearMap.snd ℝ W W)) :=
    (isCompactOperator_comp_clm_right h₁₁ _).add (isCompactOperator_comp_clm_right h₁₂ _)
  have h2 : IsCompactOperator (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) +
      T₂₂.comp (ContinuousLinearMap.snd ℝ W W)) :=
    (isCompactOperator_comp_clm_right h₂₁ _).add (isCompactOperator_comp_clm_right h₂₂ _)
  have heq : (((T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)).prod
        (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W))) :
        (W × W) →L[ℝ] (Y × Y)) =
      (ContinuousLinearMap.inl ℝ Y Y).comp
          (T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)) +
        (ContinuousLinearMap.inr ℝ Y Y).comp
          (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W)) := by
    apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; simp
  rw [heq]
  exact (isCompactOperator_comp_clm_left h1 _).add (isCompactOperator_comp_clm_left h2 _)

end CompactHelpers

section Rotation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `SO(2)` rotation `(x, y) ↦ (cos θ • x - sin θ • y, sin θ • x + cos θ • y)` on `V × V`. -/
def rotCLM (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : ℝ) :
    (V × V) →L[ℝ] (V × V) :=
  (Real.cos θ • ContinuousLinearMap.fst ℝ V V - Real.sin θ • ContinuousLinearMap.snd ℝ V V).prod
    (Real.sin θ • ContinuousLinearMap.fst ℝ V V + Real.cos θ • ContinuousLinearMap.snd ℝ V V)

@[simp] theorem rotCLM_apply (θ : ℝ) (p : V × V) :
    rotCLM V θ p = (Real.cos θ • p.1 - Real.sin θ • p.2, Real.sin θ • p.1 + Real.cos θ • p.2) :=
  rfl

theorem rotCLM_comp_neg (θ : ℝ) :
    (rotCLM V θ).comp (rotCLM V (-θ)) = ContinuousLinearMap.id ℝ (V × V) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, rotCLM_apply, Real.cos_neg, Real.sin_neg,
      neg_smul, sub_neg_eq_add, ContinuousLinearMap.id_apply]
    have h1 := Real.cos_sq_add_sin_sq θ
    calc Real.cos θ • (Real.cos θ • x + Real.sin θ • y) -
          Real.sin θ • (-(Real.sin θ • x) + Real.cos θ • y)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • x := by
          rw [sq, sq, add_smul, smul_add, smul_add, smul_neg, mul_smul, mul_smul,
            smul_comm (Real.sin θ) (Real.cos θ)]
          abel
      _ = x := by rw [h1, one_smul]
  · simp only [ContinuousLinearMap.comp_apply, rotCLM_apply, Real.cos_neg, Real.sin_neg,
      neg_smul, sub_neg_eq_add, ContinuousLinearMap.id_apply]
    have h1 := Real.cos_sq_add_sin_sq θ
    calc Real.sin θ • (Real.cos θ • x + Real.sin θ • y) +
          Real.cos θ • (-(Real.sin θ • x) + Real.cos θ • y)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • y := by
          rw [sq, sq, add_smul, smul_add, smul_add, smul_neg, mul_smul, mul_smul,
            smul_comm (Real.sin θ) (Real.cos θ)]
          abel
      _ = y := by rw [h1, one_smul]

theorem rotCLM_neg_comp (θ : ℝ) :
    (rotCLM V (-θ)).comp (rotCLM V θ) = ContinuousLinearMap.id ℝ (V × V) := by
  simpa using rotCLM_comp_neg (V := V) (-θ)

def rotEquiv (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : ℝ) :
    (V × V) ≃L[ℝ] (V × V) :=
  ContinuousLinearEquiv.equivOfInverse (rotCLM V θ) (rotCLM V (-θ))
    (fun p => DFunLike.congr_fun (rotCLM_neg_comp θ) p)
    (fun p => DFunLike.congr_fun (rotCLM_comp_neg θ) p)

theorem continuous_rotCLM : Continuous (rotCLM V) := by
  unfold rotCLM
  refine continuous_clm_prod ?_ ?_
  · exact (Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const)
  · exact (Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const)

theorem rotEquiv_zero : rotEquiv V 0 = ContinuousLinearEquiv.refl ℝ (V × V) := by
  apply ContinuousLinearEquiv.ext
  funext ⟨x, y⟩
  apply Prod.ext <;> simp [rotEquiv, rotCLM]

theorem rotEquiv_pi_div_two (e : V ≃L[ℝ] V) :
    (rotEquiv V (Real.pi / 2)).symm.trans
      ((e.prod (ContinuousLinearEquiv.refl ℝ V)).trans (rotEquiv V (Real.pi / 2))) =
    (ContinuousLinearEquiv.refl ℝ V).prod e := by
  apply ContinuousLinearEquiv.ext
  funext ⟨x, y⟩
  apply Prod.ext <;> simp [rotEquiv, rotCLM, Real.cos_pi_div_two, Real.sin_pi_div_two]

end Rotation

section MainTheorem

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem orientation_conj_refl {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (c₀ : Conjugation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y))
    (hD_refl : conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) = D) :
    c₀.orientation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) hD =
      orientCast hD_refl.symm := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  have hstep : ∀ (D' : W →L[ℝ] Y) (heq : D = D')
      (u : operatorKernel D ≃ₗ[ℝ] operatorKernel D')
      (v' : operatorCokernel D ≃ₗ[ℝ] operatorCokernel D')
      (hu : ∀ a, (u a).val = a.val)
      (hv' : ∀ y, v' ((LinearMap.range D.toLinearMap).mkQ y) = (LinearMap.range D'.toLinearMap).mkQ y),
      orientationTransport (DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
        (Module.finBasis ℝ (operatorCokernel D)) u v') = orientCast heq := by
    rintro _ rfl u v' hu hv'
    have hu' : u = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun a => Subtype.ext (hu a)
    have hv'' : v' = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun q => by
      obtain ⟨y, rfl⟩ := (LinearMap.range D.toLinearMap).mkQ_surjective q
      exact hv' y
    subst hu'; subst hv''
    simp only [orientCast_refl]
    have hpush_refl : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (b : DetFrame.Frame V),
        DetFrame.push b (LinearEquiv.refl ℝ V) = b := fun b =>
      Basis.eq_of_apply_eq fun _ => by simp [DetFrame.push]
    have htr : DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
        (Module.finBasis ℝ (operatorCokernel D))
        (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) = LinearEquiv.refl ℝ _ := by
      apply LinearEquiv.ext; intro x
      simp [DetFrame.transport, hpush_refl]
    rw [htr, orientationTransport_refl]
  exact hstep _ hD_refl.symm c₀.ker c₀.coker c₀.ker_apply c₀.coker_apply

set_option maxHeartbeats 800000 in
/-- **Banach-space unitary gauge sign triviality**: if `D` and `(e, f)` admit a `ℂ`-linear
Fredholm partner `B` with compact differences `conj D e f - D`, `conj B e f - B`,
`(f - id) ∘ (B - D)`, and `(B - D) ∘ (e⁻¹ - id)`, then the straight-line compact perturbation
comparison equals the conjugation orientation comparison. -/
theorem gauge_sign_of_complex_partner
    (h : PathLifting) (gComp : CompactAnalysis)
    (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (D B : W →L[ℝ] Y) (hD : fredholmCondition D) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y)
    (he : ∀ w, e (cW.J w) = cW.J (e w)) (hf : ∀ y, f (cY.J y) = cY.J (f y))
    (c₀ : Conjugation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y))
    (c₁ : Conjugation D e f)
    (hkD : IsCompactOperator
      (fun w => ((⟨conjugated D e f, c₁.fredholm⟩ : Locus W Y).val -
        (⟨conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y),
          c₀.fredholm⟩ : Locus W Y).val) w))
    (hkB : IsCompactOperator (conjugated B e f - B))
    (hkF : IsCompactOperator ((f.toContinuousLinearMap - ContinuousLinearMap.id ℝ Y).comp (B - D)))
    (hkE : IsCompactOperator ((B - D).comp (e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ W))) :
    (c₀.orientation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) hD).trans
      ((compactComparison h gComp
        ⟨conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y), c₀.fredholm⟩
        ⟨conjugated D e f, c₁.fredholm⟩ hkD).trans
        (c₁.orientation D e f hD).symm) =
      LinearEquiv.refl ℤ (fredholmOrientation D) := by
  obtain ⟨_, _, _, h₀, g₀, hLaws₀⟩ := determinantFamilyAnalysis
  have hD_refl : conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) = D := by
    ext w; rfl
  have hkD' : IsCompactOperator (conjugated D e f - D) := by
    convert hkD using 1
  -- Define the `SO(2)` rotation path `(E t, F t)` on `W × W` and `Y × Y`
  let θ : Interval → ℝ := fun t => t.val * (Real.pi / 2)
  let E : Interval → ((W × W) ≃L[ℝ] (W × W)) := fun t =>
    (rotEquiv W (θ t)).symm.trans ((e.prod (ContinuousLinearEquiv.refl ℝ W)).trans (rotEquiv W (θ t)))
  let F : Interval → ((Y × Y) ≃L[ℝ] (Y × Y)) := fun t =>
    (rotEquiv Y (θ t)).symm.trans ((f.prod (ContinuousLinearEquiv.refl ℝ Y)).trans (rotEquiv Y (θ t)))
  have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
  have hE_cont : Continuous (fun t => (E t : (W × W) →L[ℝ] (W × W))) := by
    have heq : (fun t => (E t : (W × W) →L[ℝ] (W × W))) =
        fun t => (rotCLM W (θ t)).comp
          (((e.prod (ContinuousLinearEquiv.refl ℝ W) : (W × W) →L[ℝ] (W × W))).comp
            (rotCLM W (-(θ t)))) := by
      funext t; apply ContinuousLinearMap.ext; intro p; rfl
    rw [heq]
    exact (continuous_rotCLM.comp hθ).clm_comp
      (continuous_const.clm_comp (continuous_rotCLM.comp hθ.neg))
  have hEs_cont : Continuous (fun t => ((E t).symm : (W × W) →L[ℝ] (W × W))) := by
    have heq : (fun t => ((E t).symm : (W × W) →L[ℝ] (W × W))) =
        fun t => (rotCLM W (θ t)).comp
          ((((e.prod (ContinuousLinearEquiv.refl ℝ W)).symm : (W × W) →L[ℝ] (W × W))).comp
            (rotCLM W (-(θ t)))) := by
      funext t; apply ContinuousLinearMap.ext; intro p; rfl
    rw [heq]
    exact (continuous_rotCLM.comp hθ).clm_comp
      (continuous_const.clm_comp (continuous_rotCLM.comp hθ.neg))
  have hF_cont : Continuous (fun t => (F t : (Y × Y) →L[ℝ] (Y × Y))) := by
    have heq : (fun t => (F t : (Y × Y) →L[ℝ] (Y × Y))) =
        fun t => (rotCLM Y (θ t)).comp
          (((f.prod (ContinuousLinearEquiv.refl ℝ Y) : (Y × Y) →L[ℝ] (Y × Y))).comp
            (rotCLM Y (-(θ t)))) := by
      funext t; apply ContinuousLinearMap.ext; intro p; rfl
    rw [heq]
    exact (continuous_rotCLM.comp hθ).clm_comp
      (continuous_const.clm_comp (continuous_rotCLM.comp hθ.neg))
  have hFs_cont : Continuous (fun t => ((F t).symm : (Y × Y) →L[ℝ] (Y × Y))) := by
    have heq : (fun t => ((F t).symm : (Y × Y) →L[ℝ] (Y × Y))) =
        fun t => (rotCLM Y (θ t)).comp
          ((((f.prod (ContinuousLinearEquiv.refl ℝ Y)).symm : (Y × Y) →L[ℝ] (Y × Y))).comp
            (rotCLM Y (-(θ t)))) := by
      funext t; apply ContinuousLinearMap.ext; intro p; rfl
    rw [heq]
    exact (continuous_rotCLM.comp hθ).clm_comp
      (continuous_const.clm_comp (continuous_rotCLM.comp hθ.neg))
  have hE0 : E 0 = e.prod (ContinuousLinearEquiv.refl ℝ W) := by
    apply ContinuousLinearEquiv.ext; funext p; simp [E, θ, rotEquiv_zero]
  have hF0 : F 0 = f.prod (ContinuousLinearEquiv.refl ℝ Y) := by
    apply ContinuousLinearEquiv.ext; funext p; simp [F, θ, rotEquiv_zero]
  have hE1 : E 1 = (ContinuousLinearEquiv.refl ℝ W).prod e := by
    simpa [E, θ] using rotEquiv_pi_div_two e
  have hF1 : F 1 = (ContinuousLinearEquiv.refl ℝ Y).prod f := by
    simpa [F, θ] using rotEquiv_pi_div_two f
  -- Check compactness of `conjugated (prodOp D B) (E t) (F t) - prodOp D B` for every `t`!
  let DB : (W × W) →L[ℝ] (Y × Y) := prodOp D B
  have hDB : fredholmCondition DB := fredholmCondition_prodOp hD hBf
  have hcomp_rot : ∀ t : Interval, IsCompactOperator (conjugated DB (E t) (F t) - DB) := by
    intro t
    set c := Real.cos (θ t)
    set s := Real.sin (θ t)
    let T₁₁ : W →L[ℝ] Y := (c ^ 2) • (conjugated D e f - D) + (s ^ 2) • (conjugated B e f - B)
    let T₁₂ : W →L[ℝ] Y := (c * s) • ((f.toContinuousLinearMap - ContinuousLinearMap.id ℝ Y).comp (B - D))
    let T₂₁ : W →L[ℝ] Y := (c * s) • ((B - D).comp (e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ W))
    let T₂₂ : W →L[ℝ] Y := 0
    have hΔ : IsCompactOperator
        (((T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)).prod
          (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W))) :
          (W × W) →L[ℝ] (Y × Y)) :=
      isCompactOperator_block
        ((hkD'.smul _).add (hkB.smul _)) (hkF.smul _) (hkE.smul _) isCompactOperator_zero
    have hfactor : conjugated DB (E t) (F t) - DB =
        (rotCLM Y (θ t)).comp
          ((((T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)).prod
            (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W)))).comp
            (rotCLM W (-(θ t)))) := by
      -- Verify by evaluating at `rotCLM W (θ t) (w₁, w₂)` and multiplying on the left by `rotCLM Y (-θ t)`!
      apply ContinuousLinearMap.ext
      intro z
      have hz : z = rotCLM W (θ t) (rotCLM W (-(θ t)) z) :=
        (DFunLike.congr_fun (rotCLM_comp_neg (θ t)) z).symm
      rw [hz]
      set p := rotCLM W (-(θ t)) z with hp
      rcases p with ⟨w₁, w₂⟩
      have hneg : rotCLM W (-(θ t)) (rotCLM W (θ t) (w₁, w₂)) = (w₁, w₂) :=
        DFunLike.congr_fun (rotCLM_neg_comp (θ t)) (w₁, w₂)
      apply (rotEquiv Y (θ t)).symm.injective
      have hL : (rotEquiv Y (θ t)).symm ((conjugated DB (E t) (F t) - DB) (rotCLM W (θ t) (w₁, w₂))) =
          ((f.prod (ContinuousLinearEquiv.refl ℝ Y))
            ((rotEquiv Y (θ t)).symm (DB (rotCLM W (θ t) (e.symm w₁, w₂)))) -
            (rotEquiv Y (θ t)).symm (DB (rotCLM W (θ t) (w₁, w₂)))) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub, conjugated_apply, E, F,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
          ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply]
        have h1 : (rotEquiv W (θ t)).symm (rotCLM W (θ t) (w₁, w₂)) = (w₁, w₂) := hneg
        rw [h1]
        rfl
      have hR : (rotEquiv Y (θ t)).symm ((rotCLM Y (θ t))
          (((T₁₁.comp (ContinuousLinearMap.fst ℝ W W) + T₁₂.comp (ContinuousLinearMap.snd ℝ W W)).prod
            (T₂₁.comp (ContinuousLinearMap.fst ℝ W W) + T₂₂.comp (ContinuousLinearMap.snd ℝ W W)))
            (rotCLM W (-(θ t)) (rotCLM W (θ t) (w₁, w₂))))) =
          (T₁₁ w₁ + T₁₂ w₂, T₂₁ w₁ + T₂₂ w₂) := by
        rw [hneg]
        exact DFunLike.congr_fun (rotCLM_neg_comp (θ t)) (T₁₁ w₁ + T₁₂ w₂, T₂₁ w₁ + T₂₂ w₂)
      simp only [ContinuousLinearMap.comp_apply]
      rw [hL, hR]
      -- Now check both coordinates by pure algebra!
      have hrotDB : ∀ x₁ x₂ : W, (rotEquiv Y (θ t)).symm (DB (rotCLM W (θ t) (x₁, x₂))) =
          ((c ^ 2) • D x₁ + (s ^ 2) • B x₁ + (c * s) • (B x₂ - D x₂),
           (c * s) • (B x₁ - D x₁) + (s ^ 2) • D x₂ + (c ^ 2) • B x₂) := by
        intro x₁ x₂
        refine Prod.ext ?_ ?_
        · change Real.cos (-(θ t)) • D (c • x₁ - s • x₂) - Real.sin (-(θ t)) • B (s • x₁ + c • x₂) = _
          rw [Real.cos_neg, Real.sin_neg]
          change c • D (c • x₁ - s • x₂) - (-s) • B (s • x₁ + c • x₂) = _
          simp only [map_sub, map_add, map_smul, neg_smul, sub_neg_eq_add,
            smul_sub, smul_add, smul_smul, sq]
          module
        · change Real.sin (-(θ t)) • D (c • x₁ - s • x₂) + Real.cos (-(θ t)) • B (s • x₁ + c • x₂) = _
          rw [Real.cos_neg, Real.sin_neg]
          change (-s) • D (c • x₁ - s • x₂) + c • B (s • x₁ + c • x₂) = _
          simp only [map_sub, map_add, map_smul, neg_smul,
            smul_sub, smul_add, smul_smul, sq]
          module
      rw [hrotDB (e.symm w₁) w₂, hrotDB w₁ w₂]
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearEquiv.prod_apply, ContinuousLinearEquiv.refl_apply, Prod.fst_sub,
          T₁₁, T₁₂, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
          map_add, map_sub, map_smul, conjugated_apply]
        module
      · simp only [ContinuousLinearEquiv.prod_apply, ContinuousLinearEquiv.refl_apply, Prod.snd_sub,
          T₂₁, T₂₂, ContinuousLinearMap.zero_apply, add_zero, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sub]
        module
    rw [hfactor]
    exact isCompactOperator_comp_clm_left (isCompactOperator_comp_clm_right hΔ _) _
  -- Construct the endpoints and paths in `Locus (W × W) (Y × Y)`
  let cgD := conjOfEquiv D e f hD
  let cgB := conjOfEquiv B e f hBf
  have hB' : ∀ w, conjugated B e f (cW.J w) = cY.J (conjugated B e f w) := fun w => by
    have hes : e.symm (cW.J w) = cW.J (e.symm w) := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    change f (B (e.symm (cW.J w))) = cY.J (f (B (e.symm w)))
    rw [hes, hB, hf]
  let aDB : Locus (W × W) (Y × Y) := ⟨DB, hDB⟩
  let bLeft : Locus (W × W) (Y × Y) := ⟨prodOp (conjugated D e f) B, fredholmCondition_prodOp cgD.fredholm hBf⟩
  let bRight : Locus (W × W) (Y × Y) := ⟨prodOp D (conjugated B e f), fredholmCondition_prodOp hD cgB.fredholm⟩
  have hkLeft : IsCompactOperator (bLeft.val - aDB.val) := by
    have h0 : bLeft.val = conjugated DB (E 0) (F 0) := by
      rw [hE0, hF0]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl
    rw [h0]; exact hcomp_rot 0
  have hkRight : IsCompactOperator (bRight.val - aDB.val) := by
    have h1 : bRight.val = conjugated DB (E 1) (F 1) := by
      rw [hE1, hF1]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl
    rw [h1]; exact hcomp_rot 1
  let pRot : Path bLeft bRight :=
    { toFun := fun t => ⟨conjugated DB (E t) (F t), (conjOfEquiv DB (E t) (F t) hDB).fredholm⟩
      continuous_toFun := Continuous.subtype_mk
        (hF_cont.clm_comp (continuous_const.clm_comp hEs_cont)) _
      source' := Subtype.ext (by dsimp only; rw [hE0, hF0]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl)
      target' := Subtype.ext (by dsimp only; rw [hE1, hF1]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl) }
  let pLeft := straightPath gComp aDB bLeft hkLeft
  let pRight := straightPath gComp aDB bRight hkRight
  -- By `TransportLaws` part 4, `pLeft.trans pRot` has the same transport as `pRight`!
  have htri : pathTransport h (pLeft.trans pRot) = pathTransport h pRight := by
    have htr1 : pathTransport h (pLeft.trans pRot) = pathTransport h₀ (pLeft.trans pRot) :=
      carries_unique (pathTransport_spec h _) (pathTransport_spec h₀ _)
    have htr2 : pathTransport h pRight = pathTransport h₀ (straightPath g₀ aDB bRight hkRight) := by
      have hp_eq : pRight = straightPath g₀ aDB bRight hkRight :=
        Path.ext (funext fun _ => Subtype.ext rfl)
      rw [hp_eq]
    rw [htr1, htr2]
    refine (hLaws₀ aDB bRight (pLeft.trans pRot)).2.2.2 hkRight fun t => ?_
    change IsCompactOperator (((pLeft.trans pRot) t).val - aDB.val)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [Path.trans_apply, dif_pos ht]
      show IsCompactOperator (straight aDB.val bLeft.val _ - aDB.val)
      have hs : straight aDB.val bLeft.val ⟨2 * t.val, by constructor <;> linarith [t.2.1, ht]⟩ - aDB.val =
          (2 * t.val) • (bLeft.val - aDB.val) := by
        unfold straight; abel
      rw [hs]
      change IsCompactOperator ((2 * t.val) • ⇑(bLeft.val - aDB.val))
      exact hkLeft.smul _
    · rw [Path.trans_apply, dif_neg ht]
      exact hcomp_rot _
  rw [pathTransport_trans] at htri
  -- Evaluate all three pieces of `htri`!
  -- Piece 1: `pathTransport h pLeft` via `pathTransport_prodOp_left`
  let pD : Path (⟨D, hD⟩ : Locus W Y) (⟨conjugated D e f, cgD.fredholm⟩ : Locus W Y) :=
    straightPath gComp ⟨D, hD⟩ ⟨conjugated D e f, cgD.fredholm⟩ hkD'
  have hpLeft_eq : ∀ t, (pLeft t).val = prodOp (pD t).val B := fun t => by
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    refine Prod.ext ?_ ?_
    · rfl
    · change B w₂ + t.val • (B w₂ - B w₂) = B w₂
      rw [sub_self, smul_zero, add_zero]
  have h1 := pathTransport_prodOp_left cW cY h B hBf hB pD aDB bLeft pLeft hpLeft_eq
  -- Piece 2: `pathTransport h pRight` via `pathTransport_prodOp_right_complex`
  let pB : Path (⟨B, hBf⟩ : Locus W Y) (⟨conjugated B e f, cgB.fredholm⟩ : Locus W Y) :=
    straightPath gComp ⟨B, hBf⟩ ⟨conjugated B e f, cgB.fredholm⟩ hkB
  have hpB_J : ∀ t w, (pB t).val (cW.J w) = cY.J ((pB t).val w) := fun t w => by
    show straight B (conjugated B e f) t (cW.J w) = cY.J (straight B (conjugated B e f) t w)
    simp only [straight, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, hB, hB', map_add, map_smul, map_sub]
  have hpRight_eq : ∀ t, (pRight t).val = prodOp D (pB t).val := fun t => by
    apply ContinuousLinearMap.ext
    rintro ⟨w₁, w₂⟩
    refine Prod.ext ?_ ?_
    · change D w₁ + t.val • (D w₁ - D w₁) = D w₁
      rw [sub_self, smul_zero, add_zero]
    · rfl
  have h2 := pathTransport_prodOp_right_complex cW cY h D hD pB hpB_J aDB bRight pRight hpRight_eq
  -- Piece 3: `pathTransport h pRot` via `pathTransport_conj_continuous`
  have h3 := pathTransport_conj_continuous h DB hDB E F hE_cont hEs_cont hF_cont hFs_cont
    bLeft bRight pRot (fun _ => rfl)
  -- Compare `(addComplexOrient D B) ∘ (pathTransport h pD) ∘ (cgD.orientation).symm` with `refl`!
  -- From `htri`, `h1`, `h2`, `h3`, `addComplexOrient_conj_left`, `addComplexOrient_conj_right_complex`:
  have hconjL := addComplexOrient_conj_left cW cY D B hD hBf hB e f
  have hconjR := addComplexOrient_conj_right_complex cW cY D B hD hBf hB e f he hf
  have hmain : pathTransport h pD = cgD.orientation D e f hD := by
    apply LinearEquiv.ext
    intro v
    -- Evaluate `htri` at `addComplexOrient cW cY D B hD hBf hB v`
    have heval := LinearEquiv.congr_fun htri (addComplexOrient cW cY D B hD hBf hB v)
    rw [LinearEquiv.trans_apply] at heval
    -- Simplify LHS using `h1`
    have hlhs1 : pathTransport h pLeft (addComplexOrient cW cY D B hD hBf hB v) =
        addComplexOrient cW cY (conjugated D e f) B cgD.fredholm hBf hB (pathTransport h pD v) := by
      rw [h1]
      simp only [LinearEquiv.trans_apply, orientCast_refl]
      exact congrArg (addComplexOrient cW cY (conjugated D e f) B cgD.fredholm hBf hB)
        (congrArg (pathTransport h pD) (LinearEquiv.symm_apply_apply _ _))
    -- Simplify RHS using `h2`
    have hrhs1 : pathTransport h pRight (addComplexOrient cW cY D B hD hBf hB v) =
        addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB' v := by
      rw [h2]
      simp only [LinearEquiv.trans_apply, orientCast_refl]
      exact congrArg (addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB')
        (LinearEquiv.symm_apply_apply _ _)
    -- Simplify `pathTransport h pRot` applied to `addComplexOrient (conj D) B w` using `h3`, `hconjL`, `hconjR`!
    have hb0 : bLeft.val = conjugated DB (E 0) (F 0) := by
      rw [hE0, hF0]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl
    have hb1 : conjugated DB (E 1) (F 1) = bRight.val := by
      rw [hE1, hF1]; apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩; rfl
    have hrot_eval : ∀ w : fredholmOrientation (conjugated D e f),
        pathTransport h pRot (addComplexOrient cW cY (conjugated D e f) B cgD.fredholm hBf hB w) =
          addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB'
            ((cgD.orientation D e f hD).symm w) := by
      intro w
      rw [h3]
      simp only [LinearEquiv.trans_apply]
      -- Simplify `E 0, F 0` and `E 1, F 1` via `hE0, hF0, hE1, hF1`
      have h0_eq : ((conjOfEquiv DB (E 0) (F 0) hDB).orientation DB (E 0) (F 0) hDB).symm
          (orientCast hb0
            (addComplexOrient cW cY (conjugated D e f) B cgD.fredholm hBf hB w)) =
          addComplexOrient cW cY D B hD hBf hB ((cgD.orientation D e f hD).symm w) := by
        have hstep : ∀ (e0 : (W × W) ≃L[ℝ] (W × W)) (f0 : (Y × Y) ≃L[ℝ] (Y × Y))
            (he0 : e0 = e.prod (ContinuousLinearEquiv.refl ℝ W))
            (hf0 : f0 = f.prod (ContinuousLinearEquiv.refl ℝ Y))
            (hbe : bLeft.val = conjugated DB e0 f0),
            ((conjOfEquiv DB e0 f0 hDB).orientation DB e0 f0 hDB).symm
              (orientCast hbe (addComplexOrient cW cY (conjugated D e f) B cgD.fredholm hBf hB w)) =
            addComplexOrient cW cY D B hD hBf hB ((cgD.orientation D e f hD).symm w) := by
          rintro _ _ rfl rfl hbe
          have hcl := LinearEquiv.congr_fun hconjL ((cgD.orientation D e f hD).symm w)
          simp only [LinearEquiv.trans_apply, cgD, LinearEquiv.apply_symm_apply] at hcl
          rw [hcl]
          have hcc : orientCast hbe (orientCast hbe.symm
              ((conjOfEquiv DB (e.prod (ContinuousLinearEquiv.refl ℝ W))
                (f.prod (ContinuousLinearEquiv.refl ℝ Y)) hDB).orientation DB _ _ hDB
                (addComplexOrient cW cY D B hD hBf hB ((cgD.orientation D e f hD).symm w)))) =
              (conjOfEquiv DB (e.prod (ContinuousLinearEquiv.refl ℝ W))
                (f.prod (ContinuousLinearEquiv.refl ℝ Y)) hDB).orientation DB _ _ hDB
                (addComplexOrient cW cY D B hD hBf hB ((cgD.orientation D e f hD).symm w)) := by
            cases hbe; rfl
          rw [hcc, LinearEquiv.symm_apply_apply]
        exact hstep (E 0) (F 0) hE0 hF0 hb0
      have h1_eq : ∀ u : fredholmOrientation D,
          orientCast hb1
            ((conjOfEquiv DB (E 1) (F 1) hDB).orientation DB (E 1) (F 1) hDB
              (addComplexOrient cW cY D B hD hBf hB u)) =
          addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB' u := by
        intro u
        have hstep : ∀ (e1 : (W × W) ≃L[ℝ] (W × W)) (f1 : (Y × Y) ≃L[ℝ] (Y × Y))
            (he1 : e1 = (ContinuousLinearEquiv.refl ℝ W).prod e)
            (hf1 : f1 = (ContinuousLinearEquiv.refl ℝ Y).prod f)
            (hbe : conjugated DB e1 f1 = bRight.val),
            orientCast hbe ((conjOfEquiv DB e1 f1 hDB).orientation DB e1 f1 hDB
              (addComplexOrient cW cY D B hD hBf hB u)) =
            addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB' u := by
          rintro _ _ rfl rfl hbe
          have hcr := LinearEquiv.congr_fun hconjR u
          simp only [LinearEquiv.trans_apply] at hcr
          exact hcr
        exact hstep (E 1) (F 1) hE1 hF1 hb1
      rw [h0_eq, h1_eq]
    rw [hlhs1, hrot_eval, hrhs1] at heval
    have hinj := (addComplexOrient cW cY D (conjugated B e f) hD cgB.fredholm hB').injective heval
    exact (cgD.orientation D e f hD).symm.injective (hinj.trans (LinearEquiv.symm_apply_apply _ _).symm)
  -- Finally connect `hmain` to the exact target statement with `c₀` and `c₁`!
  apply LinearEquiv.ext
  intro v
  have hc0_eq : c₀.orientation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) hD =
      orientCast hD_refl.symm :=
    orientation_conj_refl D hD c₀ hD_refl
  have hc1_eq : c₁.orientation D e f hD = cgD.orientation D e f hD :=
    conjugation_orientation_eq c₁ cgD hD
  have hcomp_eq : compactComparison h gComp
        ⟨conjugated D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y), c₀.fredholm⟩
        ⟨conjugated D e f, c₁.fredholm⟩ hkD =
      (orientCast hD_refl).trans (pathTransport h pD) := by
    have hstep : ∀ (D₀ : W →L[ℝ] Y) (hD₀ : fredholmCondition D₀) (heq : D₀ = D)
        (hk : IsCompactOperator (conjugated D e f - D₀)),
        compactComparison h gComp ⟨D₀, hD₀⟩ ⟨conjugated D e f, c₁.fredholm⟩ hk =
          (orientCast heq).trans (pathTransport h pD) := by
      rintro _ hD₀ rfl hk
      simp only [orientCast_refl, LinearEquiv.refl_trans]
      rfl
    exact hstep _ c₀.fredholm hD_refl hkD
  simp only [LinearEquiv.trans_apply, hc0_eq, hc1_eq, hcomp_eq, hmain, LinearEquiv.refl_apply]
  have hcc : orientCast hD_refl (orientCast hD_refl.symm v) = v := by
    generalize hD_refl = hr; cases hr; rfl
  rw [hcc, LinearEquiv.symm_apply_apply]

end MainTheorem

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
