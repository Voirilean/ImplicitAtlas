import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_RETRACT :
    ∀ {g m : ℕ} (P : DM.CurvePatch g m), CurvePatchHolomorphic P →
    ∀ (b₀ : P.B) (Q : Set (P.obj b₀).val.curve.N), Q.Finite →
      Disjoint Q (P.obj b₀).val.curve.branchPoints →
    ∀ (U : Set (P.T × P.T)), IsOpen U → Set.diagonal P.T ⊆ U →
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, ∃ φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C),
        (∀ z : (P.obj b).val.curve.C, ((P.realise b z).val, (P.realise b₀ (φ z)).val) ∈ U) ∧
        ∀ q ∈ Q, ∃ h : PartialHomeomorph (P.obj b).val.curve.N (P.obj b₀).val.curve.N,
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target ∧
          q ∈ h.target ∧
          (∀ y ∈ h.source, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν (h y)) ∧
          (∀ y, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν q → y ∈ h.source) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Basic.proved
