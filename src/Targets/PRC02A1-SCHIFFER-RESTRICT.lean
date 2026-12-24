import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_SCHIFFER_RESTRICT (g n : ℕ) (P : CurveFamilyData g n) (b : P.B) (U : Set P.B)
    (hU : IsOpen U) (hb : b ∈ U) (hKS : ∀ x ∈ U, KSInjective P x) :
    ∃ (P' : CurveFamilyData g n) (b' : P'.B),
      Nonempty (MarkedCurve.Iso (P'.obj b').val (P.obj b).val) ∧ ∀ x : P'.B, KSInjective P' x :=
  ImplicitAtlas.Full.DM.Impl.Deformation.exists_restriction g n P b U hU hb hKS

end
