import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowParts
import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegPoly.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFund.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_RegularFundamental
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Basic

/-!
# Prop. 5.3.4 window-shadow agreement on metrizable bases for regular sections

Assembles `CanonicalWindowShadowMetrizableRegular` from two flat parallel subgoals:
1. `RegularZeroPolyhedral` (`ShadowRegPoly.proved`): `FinitePolyhedron ↥(VFC.zeros s)`.
2. `RegularZeroFundamentalMatch` (`ShadowRegFund.proved`): `polyhedralImage` carries
   `((sign n r : ℤ)) • D.z d hdr` to the singular fundamental class `c` of `s`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowReg

private theorem fundamental_of_eq
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    {d : ℕ} {s t : VFC.Sec n r E} (h : s = t)
    (hsub : VFC.zeros s ⊆ VFC.zeros t)
    (c : VFC.HQ d ↥(VFC.zeros s)) (hc : VFC.fundamental oB oE s c) :
    VFC.fundamental oB oE t (VFC.push d (VFC.incl hsub) c) := by
  subst h
  have hincl : VFC.incl hsub = ContinuousMap.id ↥(VFC.zeros s) := by
    ext x
    rfl
  rw [hincl, VFC.push_id]
  exact hc

theorem proved :
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts.CanonicalWindowShadowMetrizableRegular := by
  obtain ⟨sign, hfund⟩ := ShadowRegFund.proved
  refine ⟨sign, ?_⟩
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert hreg d hdr D v hv
  have hZ : FinitePolyhedron ↥(VFC.zeros s) :=
    ShadowRegPoly.proved B n r E s hcompact hreg d hdr
  obtain ⟨-, c, hc, -⟩ :=
    XT3PertGen.regular_fundamental oB oE hor s d hdr hcompact hreg
  have himg : polyhedralImage ↥(VFC.zeros s) hZ d (((sign n r : ℤ)) • D.z d hdr) = c :=
    hfund B n r E oB oE ι s A hor hcompact hpert hreg d hdr D c hc hZ
  intro W K hK hi hj
  have hloc0 : VFC.localized s 0 W.val := (VFC.localized_zero s W.val).mpr hreg
  have hc0 : VFC.fundamental oB oE (s + 0)
      (VFC.push d (VFC.incl (VFC.zeros_subset_zeros_add_zero s)) c) :=
    fundamental_of_eq oB oE (add_zero s).symm (VFC.zeros_subset_zeros_add_zero s) c hc
  have hvW : v.val W = VFC.push d (VFC.incl W.property.2) c :=
    (hv W 0 hloc0 _ hc0).trans (VFC.rep_zero_eq_fromZero d s W hloc0 c)
  have hnat :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.polyhedralComparison_proved.2.1
      ↥(VFC.zeros s) ↥K hZ hK d (VFC.incl hi) (((sign n r : ℤ)) • D.z d hdr)
  rw [hvW]
  unfold throughPolyhedron
  rw [hnat, himg, ← VFC.push_comp]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowReg
end
