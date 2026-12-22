import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-! Pardon, Appendix C.1.3, pp. 166–167. The first factor in the local deformation
parameters is an ordered configuration on each stable bubble. -/

open scoped Manifold ContDiff
noncomputable section

namespace ImplicitAtlas.Full.AN

/-- Coordinate differential of a complex-valued map on the standard sphere. -/
def cderiv (f : RiemannSphere → ℂ) (x : RiemannSphere) : ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x

/-- Coordinate differential of a map between standard spheres. -/
def cderivSphere (f : RiemannSphere → RiemannSphere) (x : RiemannSphere) : ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x

/-- Real differential in the fixed smooth atlas, also available for maps varying
the complex structure of the source. -/
def realSphereDifferential (f : RiemannSphere → RiemannSphere) (x : RiemannSphere) :
    ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x

/-- The open configuration model of M₀,ₘ₊₃, with the first three marks at 0, 1, ∞. -/
abbrev M0 (m : ℕ) : Type :=
  {x : Fin m → ℂ // (∀ i, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x}

theorem isOpen_M0 (m : ℕ) :
    IsOpen {x : Fin m → ℂ | (∀ i, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x} := by
  have eq : {x : Fin m → ℂ | (∀ i, x i ≠ 0 ∧ x i ≠ 1) ∧ Function.Injective x} =
      (⋂ i : Fin m, {x : Fin m → ℂ | x i ≠ 0} ∩ {x | x i ≠ 1}) ∩
      (⋂ i : Fin m, ⋂ k : Fin m, ⋂ _ : i ≠ k, {x : Fin m → ℂ | x i ≠ x k}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun _ => ⟨fun h i k hne => h.ne hne, ?_⟩
    intro h i k hik
    exact by_contra fun hne => h i k hne hik
  rw [eq]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_ne_fun (continuous_apply i) continuous_const).inter
        (isOpen_ne_fun (continuous_apply i) continuous_const)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply k)

/-- Complex differentiability with the two atlases supplied separately, even though
the underlying topological space is the same on both sides. -/
def SphereHolomorphicAt (a b : ChartedSpace ℂ RiemannSphere)
    (f : RiemannSphere → RiemannSphere) (x : RiemannSphere) : Prop :=
  @MDifferentiableAt _ _ _ _ _ _ _ 𝓘(ℂ, ℂ) RiemannSphere _ a
    _ _ _ _ _ 𝓘(ℂ, ℂ) RiemannSphere _ b f x

/-- A normalization witness for the marked source sphere with variable complex structure.
Real derivatives use the fixed smooth charts of the underlying sphere. Requiring complex
differentiability for the *standard* source charts would freeze the varying structure. -/
structure NormalizedMarkedSphere (m : ℕ) where
  j : RiemannSphere → ℂ →L[ℝ] ℂ
  sq : ∀ x v, j x (j x v) = -v
  marks : Fin (m + 3) → RiemannSphere
  marks_injective : Function.Injective marks
  sourceCharts : ChartedSpace ℂ RiemannSphere
  source_complex : @IsManifold _ _ _ _ _ _ _ 𝓘(ℂ, ℂ) ∞ RiemannSphere _ sourceCharts
  φ : RiemannSphere → RiemannSphere
  φ_bijective : Function.Bijective φ
  φ_smooth : ∀ x, SphereHolomorphicAt sourceCharts inferInstance φ x
  φ_inv_smooth : ∀ x, SphereHolomorphicAt inferInstance sourceCharts (Function.invFun φ) x
  φ_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ
  φ_inv_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Function.invFun φ)
  φ_holomorphic : ∀ x v, realSphereDifferential φ x (j x v) =
    Complex.I * realSphereDifferential φ x v
  φ_marks : φ (marks ⟨0, by omega⟩) = OnePoint.some 0 ∧
    φ (marks ⟨1, by omega⟩) = OnePoint.some 1 ∧
    φ (marks ⟨2, by omega⟩) = OnePoint.infty

namespace NormalizedMarkedSphere

variable {m : ℕ} (s : NormalizedMarkedSphere m)

/-- The remaining normalized points before reading the affine coordinate. -/
def remaining (i : Fin m) : RiemannSphere := s.φ (s.marks (i.addNat 3))

theorem remaining_injective : Function.Injective s.remaining := by
  intro i k h
  have eq := s.marks_injective (s.φ_bijective.injective h)
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Fin.val eq : i.val + 3 = k.val + 3)

theorem remaining_ne (i : Fin m) :
    s.remaining i ≠ OnePoint.some 0 ∧ s.remaining i ≠ OnePoint.some 1 ∧
      s.remaining i ≠ OnePoint.infty := by
  have aux : ∀ k : Fin (m+3), k.val < 3 → s.remaining i ≠ s.φ (s.marks k) := by
    intro k hk eq
    have h := s.marks_injective (s.φ_bijective.injective eq)
    have heq : i.val + 3 = k.val := congrArg Fin.val h
    omega
  rw [← s.φ_marks.1, ← s.φ_marks.2.1, ← s.φ_marks.2.2]
  exact ⟨aux _ (by simp), aux _ (by simp), aux _ (by simp)⟩

/-- Read the affine coordinates of the last m points. In particular the junk value
of the finite chart at infinity is never used. -/
def toM0 : M0 m := by
  refine ⟨fun i => RiemannSphere.toC (s.remaining i), ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1, hinf⟩ := s.remaining_ne i
    exact ⟨RiemannSphere.toC_ne_zero h0 hinf,
      fun h => h1 (RiemannSphere.eq_of_toC_eq hinf (OnePoint.coe_ne_infty 1) h)⟩
  · intro i k h
    exact s.remaining_injective (RiemannSphere.eq_of_toC_eq
      (s.remaining_ne i).2.2 (s.remaining_ne k).2.2 h)

@[simp] theorem toM0_apply (i : Fin m) :
    s.toM0.val i = RiemannSphere.toC (s.φ (s.marks (i.addNat 3))) := rfl

end NormalizedMarkedSphere

/-- Three-point rigidity for standard sphere automorphisms. This is a separate
mathematical statement, not a prerequisite for forming the configuration. -/
def SphereAutomorphismUnique : Prop :=
  ∀ f : RiemannSphere → RiemannSphere, Function.Bijective f →
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f →
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Function.invFun f) →
    f (OnePoint.some 0) = OnePoint.some 0 → f (OnePoint.some 1) = OnePoint.some 1 →
    f OnePoint.infty = OnePoint.infty → f = id

end ImplicitAtlas.Full.AN
