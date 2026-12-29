import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit

/-!
# Endpoint comparison split for `TripleEndpointCompareStep`

Flat two-way decomposition of `TripleEndpointCompareStep`
(`XT3_FA2_HOFER_GLUE_ASSOC_COMP`; Pardon arXiv:1309.2370v6, §C.13.5, pp. 197–199;
Floer–Hofer [FH93], Theorem 10):

1. `TripleEndpointClosenessLeftStep`: the `L² ⊕ ℓ²` distance between the iterated two-fold
   kernel isomorphism `leftIteratedEquiv` and the triple orthogonal projection `Ψ₀` of the
   triple pregluing `G 0` is at most `1/4` of `tripleL2Norm` at the left endpoint `τ = 0`.
2. `TripleEndpointClosenessRightStep`: the same estimate at the right endpoint `τ = 1`
   against `rightIteratedEquiv`.

Both estimates compare the iterated two-fold projected pregluing with the simultaneous
three-fold pregluing in the `L²` norm of the fundamental strip.  Combined with the uniform
`1/2` lower bound of `TripleGluingLinearStep` they force the linear homotopy
`(1 - t) · id + t · (Ψ⁻¹ ∘ iteratedEquiv)` to stay injective, hence the relative
determinant to be strictly positive.
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

noncomputable section

namespace ImplicitAtlas.Full.EL.FloerGluingAssoc


set_option linter.unusedVariables false in
/-- Pillar 4a (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L`, Pardon arXiv:1309.2370v6 (C.13.22)–(C.13.24),
pp. 197–199): at the left endpoint `τ = 0`, for all neck lengths above a threshold `M₁ ≥ R₀ + 4`
depending only on `D`, the `L² ⊕ ℓ²` distance between the iterated two-fold kernel
isomorphism `F.leftIteratedEquiv` and the triple orthogonal projection `Ψ₀` of the triple
pregluing `F.G 0` is at most `1/4` of the triple norm `tripleL2Norm D`.  The two cut-off
pregluing formulas agree outside the bounded transition strips, so the difference of the two
projected kernel elements is supported on the neck and its norm is absorbed by `M₁`. -/
noncomputable def TripleEndpointClosenessLeftStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ (Ψ₀ : D.K →L[ℝ] Aux D.n × F.W)
          (hP0 : TripleOrthogonalProj F 0 Ψ₀),
          (∀ x : D.K, (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner 0) (Ψ₀ x)) →
          ∀ x : D.K,
            gluedL2Norm (F.inner 0)
                (((F.leftIteratedEquiv x :
                    stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :
                      Aux D.n × F.W) - Ψ₀ x) ≤
              (1 / 4 : ℝ) * tripleL2Norm D x

set_option linter.unusedVariables false in
/-- Pillar 4b (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_R`, Pardon arXiv:1309.2370v6 (C.13.22)–(C.13.24),
pp. 197–199): at the right endpoint `τ = 1`, for all neck lengths above a threshold `M₁ ≥ R₀ + 4`
depending only on `D`, the `L² ⊕ ℓ²` distance between the iterated two-fold kernel
isomorphism `F.rightIteratedEquiv` and the triple orthogonal projection `Ψ₁` of the triple
pregluing `F.G 1` is at most `1/4` of the triple norm `tripleL2Norm D`. -/
noncomputable def TripleEndpointClosenessRightStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ (Ψ₁ : D.K →L[ℝ] Aux D.n × F.W)
          (hP1 : TripleOrthogonalProj F 1 Ψ₁),
          (∀ x : D.K, (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner 1) (Ψ₁ x)) →
          ∀ x : D.K,
            gluedL2Norm (F.inner 1)
                (((F.rightIteratedEquiv x :
                    stabilizedKernel (F.path 1).val (F.M 1).toLinearMap) :
                      Aux D.n × F.W) - Ψ₁ x) ≤
              (1 / 4 : ℝ) * tripleL2Norm D x


end ImplicitAtlas.Full.EL.FloerGluingAssoc

end
