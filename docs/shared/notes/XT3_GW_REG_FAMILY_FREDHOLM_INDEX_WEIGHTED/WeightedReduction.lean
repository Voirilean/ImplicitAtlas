import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model

/-!
# `INDEX_WEIGHTED` from the five statements about the cylindrical model

`ChartsStatement`, `OperatorStatement`, `SpacesXStatement`, `SpacesHStatement` and
`IdentityStatement` give the geometric model `ModelAt` at all nearby parameters, hence the nearby
Fredholm property.
-/

noncomputable section
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Weighted
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

/-- The operator of a realization is determined by the weak equations: if `η` is a weak image of
`s`, then the classes of `s` and `η` correspond under the operator. -/
theorem op_eq_of_realizes {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (R : CylindricalFredholmRealization E k δb δm) (hE : E.Admissible k δb δm)
    {x : R.Xs} {y : R.Xt} {s : SrcTuple E} {η : TgtTuple E}
    (hx : R.relS x s) (hy : R.relT y η) (h : IsWeakImage E δb δm s η) : R.op x = y := by
  obtain ⟨η', hη'⟩ := R.isRealizationT.exists_rep (R.op x)
  have h' := R.realizes x s η' hx hη'
  have h0 : tgtNorm E k δb δm (η' - η) = 0 := weakImage_null hE h' h
  have hsub := R.isRealizationT.rel_add _ _ _ _ hη' (R.isRealizationT.rel_smul (-1) y η hy)
  have hnorm := R.isRealizationT.norm_rep _ _ hsub
  have hη : η' + (-1 : ℝ) • η = η' - η := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hη, h0, norm_eq_zero, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hnorm
  exact hnorm

/-- The nearby Fredholm property from the five statements about the cylindrical model. -/
theorem nearbyFredholm_of_parts (hA : ChartsStatement) (hB : OperatorStatement)
    (hX : SpacesXStatement) (hH : SpacesHStatement) (hD : IdentityStatement) :
    ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D := by
  refine nearbyFredholm_of_model fun I g w hg hw => ?_
  filter_upwards [hA I g hg, hB I g w hg hw, hX I g w hg hw, hH I g w hg hw, hD I g w hg hw]
    with p hAp hBp hXp hHp hDp
  obtain ⟨A⟩ := hAp
  obtain ⟨O, hlin, hadm⟩ := hBp A
  refine ⟨Module.finrank ℝ I.V, A.toData O, g.D.k, g.D.δ, g.D.δ, hadm, fun R => ?_⟩
  obtain ⟨S, hS, hrelS⟩ := hXp A O hadm R
  obtain ⟨T, hT, hrelT⟩ := hHp A O hadm R
  exact ⟨S, T, hS, hT, fun ξ =>
    op_eq_of_realizes R hadm (hrelS ξ) (hrelT _) (hDp A O hlin hadm ξ.1 ξ.2)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted
