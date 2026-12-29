import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointSplit

/-!
# Left endpoint closeness split (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L`)

Flat two-way decomposition of `TripleEndpointClosenessLeftStep`
(Pardon arXiv:1309.2370v6, §C.13.5, pp. 197–199, (C.13.22)–(C.13.24);
Floer–Hofer [FH93], Theorem 10 and Proposition 9):

1. `EndpointLeftProjectionGapStep`: pure orthogonal-projection geometry.  The iterated
   two-fold kernel element `F.leftIteratedEquiv x` lies in the stabilized kernel of
   `(F.M 0, (F.path 0).val)`, while `F.G 0 x - Ψ₀ x` is orthogonal to that kernel by
   `TripleOrthogonalProj.ortho`.  Pythagoras in the inner product
   `stdAuxInnerProduct D.n ⊕ F.inner 0` therefore gives
   `‖leftIteratedEquiv x - Ψ₀ x‖ ≤ ‖G 0 x - leftIteratedEquiv x‖`.
2. `EndpointLeftIteratedTripleGapStep`: the analytic `L²` estimate comparing the iterated
   two-fold projected pregluing with the simultaneous three-fold pregluing
   `F.G 0 x` in the glued norm; it is the exact content of the endpoint estimate
   (C.13.22)–(C.13.24) (cutoff comparison of `triplePreglueRep` at `c 0 = tripleCentersL`
   with the iterated pregluing, weighted-tail decay and the pregluing residual of
   [FH93, Prop. 9]).

Combining the two at the common threshold `max M₁ M₂` yields `TripleEndpointClosenessLeftStep`.
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

noncomputable section

namespace ImplicitAtlas.Full.EL.FloerGluingAssoc

set_option linter.unusedVariables false in
/-- Orthogonal-projection gap at the left endpoint `τ = 0`: the distance from the iterated
two-fold kernel element `F.leftIteratedEquiv x` to any `(stdAuxInnerProduct D.n + F.inner 0)`-
orthogonal projection `Ψ₀` of `F.G 0` onto the stabilized kernel is dominated by the distance
from `F.G 0 x` to `F.leftIteratedEquiv x`.  Pure Pythagoras: `F.leftIteratedEquiv x - Ψ₀ x`
lies in the stabilized kernel and `F.G 0 x - Ψ₀ x` is orthogonal to it. -/
noncomputable def EndpointLeftProjectionGapStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ (Ψ₀ : D.K →L[ℝ] Aux D.n × F.W)
          (hP0 : TripleOrthogonalProj F 0 Ψ₀),
          ∀ x : D.K,
            gluedL2Norm (F.inner 0)
                (((F.leftIteratedEquiv x :
                    stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :
                      Aux D.n × F.W) - Ψ₀ x) ≤
              gluedL2Norm (F.inner 0)
                ((F.G 0 x) -
                  ((F.leftIteratedEquiv x :
                    stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :
                      Aux D.n × F.W))

set_option linter.unusedVariables false in
/-- Iterated two-fold versus simultaneous three-fold pregluing gap at the left endpoint
`τ = 0` (Pardon (C.13.22)–(C.13.24); [FH93, Prop. 9 and Thm. 10]): above a threshold
`M₁ ≥ R₀ + 4` depending only on `D`, the glued `L² ⊕ ℓ²` distance between the triple
pregluing `F.G 0 x` and the iterated two-fold projected kernel element
`F.leftIteratedEquiv x` is at most `1/4` of `tripleL2Norm D x`. -/
noncomputable def EndpointLeftIteratedTripleGapStep : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ),
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ → M₁ ≤ L'₂ → M₁ + L'₂ ≤ L'₁ →
        ∀ x : D.K,
          gluedL2Norm (F.inner 0)
              ((F.G 0 x) -
                ((F.leftIteratedEquiv x :
                  stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :
                    Aux D.n × F.W)) ≤
            (1 / 4 : ℝ) * tripleL2Norm D x

end ImplicitAtlas.Full.EL.FloerGluingAssoc

end
