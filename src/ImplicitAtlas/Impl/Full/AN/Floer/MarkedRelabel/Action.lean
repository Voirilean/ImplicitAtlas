import ImplicitAtlas.Specs.Full.AN.Floer.MarkedRelabel

/-! Fibrewise consequences of relabeling, Pardon Def. 10.3.1(iv), 10.3.2(v). -/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AN.MarkedRelabelAction

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]
  {F : MarkedNodalFamily r Mbar C} {G : NodalGeometry F.family IM IC}
  (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r))

@[simp] theorem base_inv_apply (s : Mbar) : A.base σ⁻¹ (A.base σ s) = s := by
  change (A.base σ⁻¹ ∘ A.base σ) s = s
  rw [← A.mul_base, inv_mul_cancel, A.one_base]
  rfl

@[simp] theorem total_inv_apply (c : C) : A.total σ⁻¹ (A.total σ c) = c := by
  change (A.total σ⁻¹ ∘ A.total σ) c = c
  rw [← A.mul_total, inv_mul_cancel, A.one_total]
  rfl

/-- Relabeling restricts to a homeomorphism even on singular fibres. -/
def fibreHomeomorph (s : Mbar) : F.family.fibre s ≃ₜ F.family.fibre (A.base σ s) := by
  refine {
    toFun := fun c => ⟨A.total σ c.val, ?_⟩
    invFun := fun c => ⟨A.total σ⁻¹ c.val, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · change F.proj (A.total σ c.val) = A.base σ s
    rw [A.proj, show F.proj c.val = s from c.property]
  · change F.proj (A.total σ⁻¹ c.val) = s
    rw [A.proj, show F.proj c.val = A.base σ s from c.property, A.base_inv_apply]
  · intro c
    exact Subtype.ext (A.total_inv_apply σ c.val)
  · intro c
    apply Subtype.ext
    change A.total σ (A.total σ⁻¹ c.val) = c.val
    simpa only [inv_inv] using A.total_inv_apply σ⁻¹ c.val
  · exact ((A.total_smooth σ).continuous.comp continuous_subtype_val).subtype_mk _
  · exact ((A.total_smooth σ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- Identify the preimage of a specified extra label in the new fibre. -/
theorem total_eq_extra_iff (s : Mbar) (i : Fin r) (c : C) :
    A.total σ c = F.extra i (A.base σ s) ↔ c = F.extra (σ⁻¹ i) s := by
  constructor
  · intro h
    have e := congrArg (A.total σ⁻¹) h
    rwa [A.total_inv_apply, A.extra, A.base_inv_apply] at e
  · rintro rfl
    rw [A.extra]
    simp

/-- Restriction of the actual manifold derivative to the vertical submodule. -/
def verticalMap (c : C) :
    F.family.vertical IM IC c →ₗ[ℝ] F.family.vertical IM IC (A.total σ c) :=
  ((mfderiv IC IC (A.total σ) c).toLinearMap.comp
    (F.family.vertical IM IC c).subtype).codRestrict _ (A.vertical σ c)

theorem verticalMap_j (c : C) (h : c ∈ F.family.smoothLocus IM IC) :
    (A.verticalMap σ c).comp (G.j c h) =
      (G.j (A.total σ c) ((A.smoothLocus σ c).mp h)).comp (A.verticalMap σ c) := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (A.complex σ c h v)

end ImplicitAtlas.Full.AN.MarkedRelabelAction
