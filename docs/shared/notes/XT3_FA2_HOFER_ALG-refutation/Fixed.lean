import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic

/-! Scratch: proof of the card's statement with the comparison criterion (C.13.22–24)
restated on determinant lines. -/

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

theorem frameIndependent : FloerConjugationFrameIndependent := by
  intro W₁ Y₁ _ _ _ _ W Y _ _ _ _ D e f c hD a b
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  letI : FiniteDimensional ℝ (operatorKernel (conjugated D e f)) := c.fredholm.2.1
  letI : FiniteDimensional ℝ (operatorCokernel (conjugated D e f)) := c.fredholm.2.2
  exact congrArg orientationTransport (LinearEquiv.ext fun x =>
    transport_frameIndependent _ _ _ _ c.ker c.coker x)

/-- Positive rescaling of a comparison does not change the induced orientation map. -/
theorem orientationTransport_eq_of_pos_smul {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (e₁ e₂ : U ≃ₗ[ℝ] V) (s : ℝ) (hs : 0 < s)
    (h : ∀ x, e₂ x = s • e₁ x) : orientationTransport e₁ = orientationTransport e₂ := by
  refine LinearEquiv.ext fun φ => Subtype.ext (funext fun y => ?_)
  rw [orientationTransport_apply, orientationTransport_apply]
  have hy : e₂.symm y = s⁻¹ • e₁.symm y := by
    rw [LinearEquiv.symm_apply_eq, map_smul, h, e₁.apply_symm_apply, inv_smul_smul₀ hs.ne']
  rw [hy, φ.property.1 _ _ (inv_pos.mpr hs)]

/-- The determinant sign is constant along a path of bijections. -/
theorem det_pos_of_path {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] (f g : A ≃L[ℝ] B)
    (γ : Interval → (A →L[ℝ] B)) (hγ : Continuous γ) (hb : ∀ t, Function.Bijective (γ t))
    (h0 : γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap)
    (h1 : γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap) :
    0 < LinearMap.det (f.symm.toLinearEquiv.toLinearMap ∘ₗ g.toLinearEquiv.toLinearMap) := by
  have : PreconnectedSpace Interval := Subtype.preconnectedSpace isPreconnected_Icc
  let d : Interval → ℝ := fun t => (f.symm.toContinuousLinearMap.comp (γ t)).det
  have hd : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp hγ)
  have hne : ∀ t, d t ≠ 0 := by
    intro t
    have hbij : Function.Bijective
        ((f.symm.toContinuousLinearMap.comp (γ t) : A →L[ℝ] A) : A →ₗ[ℝ] A) :=
      f.symm.bijective.comp (hb t)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ hbij)).ne_zero
  have hd0 : d ⟨0, by norm_num⟩ = 1 := by
    have h : (f.symm.toContinuousLinearMap.comp f.toContinuousLinearMap : A →L[ℝ] A)
        = ContinuousLinearMap.id ℝ A :=
      ContinuousLinearMap.ext fun x => f.symm_apply_apply x
    change (f.symm.toContinuousLinearMap.comp (γ ⟨0, by norm_num⟩)).det = 1
    rw [h0, h]
    exact LinearMap.det_id
  have hd1 : d ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩
      = LinearMap.det (f.symm.toLinearEquiv.toLinearMap ∘ₗ g.toLinearEquiv.toLinearMap) := by
    change (f.symm.toContinuousLinearMap.comp (γ _)).det = _
    rw [h1]
    rfl
  rw [← hd1]
  by_contra hcon
  have hmem : (0 : ℝ) ∈ Set.Icc (d ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩)
      (d ⟨0, by norm_num⟩) := ⟨not_lt.mp hcon, by rw [hd0]; norm_num⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ _ _ hd hmem
  exact hne t ht

/-- The determinant of the change between two pushed frames. -/
theorem det_push_push {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (a : DetFrame.Frame A) (u v : A ≃ₗ[ℝ] B) :
    (push a u).det (push a v) = LinearMap.det (u.symm.toLinearMap ∘ₗ v.toLinearMap) := by
  change ((a.map u).reindex (finCongr u.finrank_eq)).det (fun i => push a v i) = _
  rw [Basis.det_reindex, Basis.det_map]
  have h : (⇑u.symm ∘ ((fun i => push a v i) ∘ ⇑(finCongr u.finrank_eq)))
      = ⇑(u.symm.toLinearMap ∘ₗ v.toLinearMap) ∘ ⇑a := by
    funext j
    change u.symm (push a v (finCongr v.finrank_eq j)) = u.symm (v (a j))
    rw [push_apply]
  rw [h, Basis.det_comp, Basis.det_self, mul_one]

theorem det_symm_comp_pos {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [FiniteDimensional ℝ A] (u v : A ≃ₗ[ℝ] B)
    (h : 0 < LinearMap.det (u.symm.toLinearMap ∘ₗ v.toLinearMap)) :
    0 < LinearMap.det (v.symm.toLinearMap ∘ₗ u.toLinearMap) := by
  have h1 : (v.symm.toLinearMap ∘ₗ u.toLinearMap) ∘ₗ (u.symm.toLinearMap ∘ₗ v.toLinearMap)
      = LinearMap.id := LinearMap.ext fun x => by simp
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_id] at h2
  exact pos_of_mul_pos_left (h2 ▸ zero_lt_one) h.le

/-- (C.13.22–24), homotopy invariance, on determinant lines. -/
theorem comparison_homotopy {A B C E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ C] [FiniteDimensional ℝ E]
    (f g : A ≃L[ℝ] B) (f' g' : C ≃L[ℝ] E)
    (γ : Interval → (A →L[ℝ] B)) (γ' : Interval → (C →L[ℝ] E))
    (hγ : Continuous γ) (hb : ∀ t, Function.Bijective (γ t))
    (h0 : γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap)
    (h1 : γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap)
    (hγ' : Continuous γ') (hb' : ∀ t, Function.Bijective (γ' t))
    (h0' : γ' ⟨0, by norm_num⟩ = f'.toContinuousLinearMap)
    (h1' : γ' ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g'.toContinuousLinearMap)
    (a : DetFrame.Frame A) (c : DetFrame.Frame C) :
    orientationTransport (DetFrame.transport a c f.toLinearEquiv f'.toLinearEquiv)
      = orientationTransport (DetFrame.transport a c g.toLinearEquiv g'.toLinearEquiv) := by
  set u := f.toLinearEquiv
  set v := g.toLinearEquiv
  set u' := f'.toLinearEquiv
  set v' := g'.toLinearEquiv
  haveI : FiniteDimensional ℝ B := inferInstance
  have hA : 0 < (push a v).det (push a u) := by
    rw [det_push_push]
    exact det_symm_comp_pos u v (det_pos_of_path f g γ hγ hb h0 h1)
  have hC : 0 < (push c u').det (push c v') := by
    rw [det_push_push]
    exact det_pos_of_path f' g' γ' hγ' hb' h0' h1'
  have hr := mul_pos hA hC
  refine orientationTransport_eq_of_pos_smul _ _ _ (inv_pos.mpr hr) fun x => ?_
  apply (coord (push a v) (push c v')).injective
  have hv : coord (push a v) (push c v') (DetFrame.transport a c v v' x) = coord a c x :=
    (coord (push a v) (push c v')).apply_symm_apply _
  have hu : coord (push a u) (push c u') (DetFrame.transport a c u u' x) = coord a c x :=
    (coord (push a u) (push c u')).apply_symm_apply _
  rw [hv, map_smul, coord_frameChange (push a u) (push a v) (push c u') (push c v'), hu,
    inv_smul_smul₀ hr.ne']

/-- A perturbation of relative norm `< 1` is joined to the original by bijections. -/
theorem comparison_small {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] (f g : A ≃L[ℝ] B)
    (hn : ‖(g.symm.toContinuousLinearMap).comp
      (f.toContinuousLinearMap - g.toContinuousLinearMap)‖ < 1) :
    ∃ γ : Interval → (A →L[ℝ] B), Continuous γ ∧ (∀ t, Function.Bijective (γ t)) ∧
      γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap ∧
      γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap := by
  set h : A →L[ℝ] A := (g.symm.toContinuousLinearMap).comp
    (f.toContinuousLinearMap - g.toContinuousLinearMap) with hh
  let k : Interval → (A →L[ℝ] A) := fun t => ContinuousLinearMap.id ℝ A + (1 - t.val) • h
  have hk : Continuous k :=
    continuous_const.add ((continuous_const.sub continuous_subtype_val).smul continuous_const)
  have hkb : ∀ t, Function.Bijective (k t) := by
    intro t
    have hinj : Function.Injective ((k t : A →L[ℝ] A) : A →ₗ[ℝ] A) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      change x + (1 - t.val) • h x = 0 at hx
      have hxe : x = -((1 - t.val) • h x) := eq_neg_of_add_eq_zero_left hx
      have ht0 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
      have ht1 : 1 - t.val ≤ 1 := sub_le_self _ t.property.1
      have hle : ‖x‖ ≤ ‖h‖ * ‖x‖ := by
        calc ‖x‖ = (1 - t.val) * ‖h x‖ := by
              conv_lhs => rw [hxe]
              rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          _ ≤ 1 * ‖h x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          _ ≤ ‖h‖ * ‖x‖ := by rw [one_mul]; exact h.le_opNorm x
      have : ‖x‖ ≤ 0 := by
        by_contra hc
        exact absurd (lt_of_le_of_lt hle (mul_lt_of_lt_one_left (not_le.mp hc) hn))
          (lt_irrefl _)
      exact norm_le_zero_iff.mp this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨fun t => g.toContinuousLinearMap.comp (k t), continuous_const.clm_comp hk,
    fun t => g.bijective.comp (hkb t), ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [k, hh]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [k]

/-- Verbatim replacement proposed for `FloerComparisonCriteria`. -/
def FixedComparisonCriteria : Prop :=
  (∀ {A B C E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
      [FiniteDimensional ℝ E] (f g : A ≃L[ℝ] B) (f' g' : C ≃L[ℝ] E)
      (γ : Interval → (A →L[ℝ] B)) (γ' : Interval → (C →L[ℝ] E)),
      Continuous γ → (∀ t, Function.Bijective (γ t)) →
      γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap →
      γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap →
      Continuous γ' → (∀ t, Function.Bijective (γ' t)) →
      γ' ⟨0, by norm_num⟩ = f'.toContinuousLinearMap →
      γ' ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g'.toContinuousLinearMap →
      ∀ (a : DetFrame.Frame A) (c : DetFrame.Frame C),
        orientationTransport (DetFrame.transport a c f.toLinearEquiv f'.toLinearEquiv)
          = orientationTransport (DetFrame.transport a c g.toLinearEquiv g'.toLinearEquiv))
  ∧ (∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (f g : A ≃L[ℝ] B),
      ‖(g.symm.toContinuousLinearMap).comp (f.toContinuousLinearMap - g.toContinuousLinearMap)‖ < 1 →
      ∃ γ : Interval → (A →L[ℝ] B), Continuous γ ∧ (∀ t, Function.Bijective (γ t)) ∧
        γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap ∧
        γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap)

theorem proved_fixed : FloerConjugationFrameIndependent ∧ FixedComparisonCriteria :=
  ⟨frameIndependent,
    fun f g f' g' γ γ' hγ hb h0 h1 hγ' hb' h0' h1' a c =>
      comparison_homotopy f g f' g' γ γ' hγ hb h0 h1 hγ' hb' h0' h1' a c,
    fun f g hn => comparison_small f g hn⟩
