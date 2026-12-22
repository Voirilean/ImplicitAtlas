import ImplicitAtlas.Specs.Full.EL.EllipticFredholm

/-! Real determinant fibres and the stabilization sequence.
Pardon, B.13 and (C.13.4–5), (C.13.19–22).  We put the auxiliary space
first, as in (C.13.21).  None of these constructions chooses a trivialization.
The top-form formula represents a line when the two spaces are finite dimensional.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

abbrev topRealForms (V : Type) [AddCommGroup V] [Module ℝ V] :=
  AlternatingMap ℝ V ℝ (Fin (Module.finrank ℝ V))

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev operatorKernel (D : W →L[ℝ] Y) := ↥(LinearMap.ker D.toLinearMap)
abbrev operatorCokernel (D : W →L[ℝ] Y) := Y ⧸ LinearMap.range D.toLinearMap

/-- Hom(det(ker D)*, det(coker D)*) in the real category. -/
abbrev determinantModel (D : W →L[ℝ] Y) :=
  topRealForms (operatorKernel D) →ₗ[ℝ] topRealForms (operatorCokernel D)

/-- Parity is computed from the signed Fredholm index, including negative indices. -/
def determinantParity (D : W →L[ℝ] Y) : ZMod 2 := (operatorIndex D : ZMod 2)

variable {F : Type} [AddCommGroup F] [Module ℝ F]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y)

def stabilizedValue : F × W →ₗ[ℝ] Y :=
  L.comp (LinearMap.fst ℝ F W) + D.toLinearMap.comp (LinearMap.snd ℝ F W)

abbrev stabilizedKernel := ↥(LinearMap.ker (stabilizedValue D L))

/-- The chart model det K ⊗ (det F)*, K = ker (Λ ⊕ D). -/
abbrev stabilizedModel :=
  topRealForms (stabilizedKernel D L) →ₗ[ℝ] topRealForms F

def stabilizationInclusion : operatorKernel D →ₗ[ℝ] stabilizedKernel D L :=
  ((LinearMap.inr ℝ F W).comp (LinearMap.ker D.toLinearMap).subtype).codRestrict
    (LinearMap.ker (stabilizedValue D L)) (fun x => by
      change L 0 + D x.val = 0
      rw [map_zero, zero_add]
      exact x.property)

def stabilizationProjection : stabilizedKernel D L →ₗ[ℝ] F :=
  (LinearMap.fst ℝ F W).comp (LinearMap.ker (stabilizedValue D L)).subtype

def stabilizationBoundary : F →ₗ[ℝ] operatorCokernel D :=
  (LinearMap.range D.toLinearMap).mkQ.comp L

theorem stabilizationInclusion_injective :
    Function.Injective (stabilizationInclusion D L) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : stabilizedKernel D L => z.val.2) h)

theorem stabilization_exact_kernel :
    LinearMap.range (stabilizationInclusion D L) =
      LinearMap.ker (stabilizationProjection D L) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    change z.val.1 = 0 at hz
    have h := z.property
    change L z.val.1 + D z.val.2 = 0 at h
    rw [hz, map_zero, zero_add] at h
    exact ⟨⟨z.val.2, h⟩, Subtype.ext (Prod.ext hz.symm rfl)⟩

theorem stabilization_exact_aux :
    LinearMap.range (stabilizationProjection D L) =
      LinearMap.ker (stabilizationBoundary D L) := by
  ext a
  rw [LinearMap.mem_ker]
  change _ ↔ (LinearMap.range D.toLinearMap).mkQ (L a) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z, rfl⟩
    have h := z.property
    change L z.val.1 + D z.val.2 = 0 at h
    refine ⟨-z.val.2, ?_⟩
    change D (-z.val.2) = L z.val.1
    rw [map_neg, eq_neg_of_add_eq_zero_left h]
  · rintro ⟨w, hw⟩
    change D w = L a at hw
    refine ⟨⟨(a, -w), ?_⟩, rfl⟩
    change L a + D (-w) = 0
    rw [map_neg, hw, add_neg_cancel]

theorem stabilization_surjective_iff :
    Function.Surjective (stabilizedValue D L) ↔
      Function.Surjective (stabilizationBoundary D L) := by
  constructor
  · intro h z
    obtain ⟨y, rfl⟩ := (LinearMap.range D.toLinearMap).mkQ_surjective z
    obtain ⟨⟨a, w⟩, rfl⟩ := h y
    refine ⟨a, ?_⟩
    change (LinearMap.range D.toLinearMap).mkQ (L a) =
      (LinearMap.range D.toLinearMap).mkQ (L a + D w)
    rw [map_add]
    have hz : (LinearMap.range D.toLinearMap).mkQ (D w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
    rw [hz, add_zero]
  · intro h y
    obtain ⟨a, ha⟩ := h ((LinearMap.range D.toLinearMap).mkQ y)
    have hz : (LinearMap.range D.toLinearMap).mkQ (y - L a) = 0 := by
      rw [map_sub, ← ha]; exact sub_self _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨w, hw⟩ := hz
    change D w = y - L a at hw
    refine ⟨(a,w), ?_⟩
    change L a + D w = y
    rw [hw, add_comm, sub_add_cancel]

/-- Algebraic stabilization exists already by lifting the finite-dimensional cokernel.
Support conditions for the geometric families are separate. -/
theorem exists_stabilization (hD : fredholmCondition D) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F) (_ : FiniteDimensional ℝ F)
      (L : F →ₗ[ℝ] Y), Function.Surjective (stabilizedValue D L) := by
  let q := (LinearMap.range D.toLinearMap).mkQ
  obtain ⟨L, hL⟩ := LinearMap.exists_rightInverse_of_surjective q
    (LinearMap.range_eq_top.mpr (LinearMap.range D.toLinearMap).mkQ_surjective)
  refine ⟨operatorCokernel D, inferInstance, inferInstance, hD.2.2, L, ?_⟩
  apply (stabilization_surjective_iff D L).mpr
  intro z
  exact ⟨z, LinearMap.congr_fun hL z⟩

/-- Integer orientation line in the odd-function realization. On a real line a
chosen nonzero vector determines evaluation, but no such choice is part of the module.
Its value at zero vanishes by oddness. -/
def orientationLattice (V : Type) [AddCommGroup V] [Module ℝ V] :
    Submodule ℤ (V → ℤ) where
  carrier := { f | (∀ v : V, ∀ r : ℝ, 0 < r → f (r • v) = f v) ∧
                   (∀ v : V, f (-v) = -f v) }
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact ⟨fun v r hr => by simp [hf.1 v r hr, hg.1 v r hr],
      fun v => by simp [hf.2 v, hg.2 v, add_comm]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨fun v r hr => by simp [hf.1 v r hr],
      fun v => by simp [hf.2 v]⟩

abbrev fredholmOrientation := ↥(orientationLattice (determinantModel D))

def orientationInterchangeSign (p q : ZMod 2) : ℤ :=
  if p = 1 ∧ q = 1 then -1 else 1

end ImplicitAtlas.Full.EL
end
