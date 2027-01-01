import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-! `normalizedDbar` is natural along holomorphic maps of normalizing surfaces. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.DbarTransfer

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- The real derivative of a complex differentiable map commutes with `j`. -/
lemma mfderiv_holo_j (S T : AN.NormalizingSurface) (ψ : S.carrier → T.carrier) (z : S.carrier)
    (hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z ∧
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z (S.j z v) =
          T.j (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) :=
    hψ.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z ψ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    have hfR := hf.restrictScalars ℝ
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr hfR
  refine ⟨hhasR.mdifferentiableAt, fun v => ?_⟩
  have hEq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z =
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z).restrictScalars ℝ := hhasR.mfderiv
  rw [hEq]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) vC
  exact map_smul _ Complex.I vC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- Naturality of `normalizedDbar`: if `u₁ ∘ ν₁ = (u₂ ∘ ν₂) ∘ ψ` with `ψ` holomorphic, then the
antilinear derivative of `u₁` is that of `u₂` precomposed with `dψ`. -/
theorem normalizedDbar_holo (J : TameJ M) {C₁ C₂ : Type} (S T : AN.NormalizingSurface)
    (ν₁ : S.carrier → C₁) (ν₂ : T.carrier → C₂) (u₁ : C₁ → X) (u₂ : C₂ → X)
    (ψ : S.carrier → T.carrier) (heq : u₁ ∘ ν₁ = (u₂ ∘ ν₂) ∘ ψ) (z : S.carrier)
    (hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₂ ∘ ν₂) (ψ z))
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (normalizedDbar J S ν₁ u₁ z v : E) =
      normalizedDbar J T ν₂ u₂ (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  obtain ⟨hψR, hj⟩ := mfderiv_holo_j S T ψ z hψ
  have hpt : u₁ (ν₁ z) = u₂ (ν₂ (ψ z)) := congrFun heq z
  have hd : ∀ w : TangentSpace 𝓘(ℝ, ℂ) z,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₁ ∘ ν₁) z w : E) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₂ ∘ ν₂) (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z w) := by
    intro w
    rw [heq]
    exact congrArg (fun L => L w) (mfderiv_comp z hu hψR)
  unfold normalizedDbar curveDbar AN.antilinearPart
  rw [hd, hd, hj, hpt]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.DbarTransfer
