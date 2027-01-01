import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexFormulaParts
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Proof
import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Proof
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Basic

/-! Assembly of `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA` from the four parallel
subcards (`Bundle`, `Inclusions`, `Compare`, `Lift`) together with the already-proved
compact normalization elliptic theory (`CompactFredholm.proved`), real Riemann-Roch on
the normalization (`NodalIndex.normalization_real_index`), nodal/incidence index transfer
(`NodalIndex.nodal_index_transfer`), and the Fredholm square comparison criterion
(`EL.squareMaps_bijective_of_lift`, `EL.operatorIndex_eq_of_squareMaps_bijective`). -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Basic
open AN EL DM NodalIndex

theorem proved : PregluingClass → NearbyIndexFormula := by
  intro hPre I g w hg hw
  have hB := Bundle.Basic.proved hPre I g hg
  have hInc := Inclusions.Basic.proved I g w hg hw
  have hCmp := Compare.Basic.proved I g w hg hw
  have hLift := Lift.Basic.proved I g w hg hw
  have hk : IsStandingOrder g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  filter_upwards [hB, hInc, hCmp, hLift] with p ⟨B⟩ hInc_p hCmp_p hLift_p hFred_w
  have hAna :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.proved.1
      (fibCurve g p).N B.A (Fin (Module.finrank ℝ I.V)) B.bundle g.D.k hk
  obtain ⟨_, hBanach, hPtEv, hExt, _, _⟩ := hAna
  obtain ⟨⟨Wsp, _, _, _, ⟨RW⟩⟩, ⟨Ysp, _, _, _, ⟨RY⟩⟩⟩ := hBanach hk
  obtain ⟨D, hActs, _⟩ := hExt hk Wsp Ysp RW RY
  have hEvP : ∀ i, ∃ ev : Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ),
      IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus ev.toLinearMap :=
    fun i => hPtEv hk Wsp RW (B.pNode i).plusChart (B.pNode i).plus (B.pNode i).mem_plus
  have hEvM : ∀ i, ∃ ev : Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ),
      IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus ev.toLinearMap :=
    fun i => hPtEv hk Wsp RW (B.pNode i).minusChart (B.pNode i).minus (B.pNode i).mem_minus
  have hEvQ : ∀ j, ∃ ev : Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ),
      IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt ev.toLinearMap :=
    fun j => hPtEv hk Wsp RW (B.qMark j).chart (B.qMark j).pt (B.qMark j).mem
  choose evP hevP using hEvP
  choose evM hevM using hEvM
  choose evQ hevQ using hEvQ
  have hRR :=
    NodalIndex.normalization_real_index I.J (fibCurve g p) (fibMap g p) I.β I.c
      B.smooth_u B.pushes_class I.chern B.bundle B.pullbackGeometry g.D.k hk
      Wsp Ysp RW RY D hActs
  obtain ⟨inc⟩ := hInc_p B Wsp Ysp RW RY evP evM evQ hevP hevM hevQ
  obtain ⟨b, K, hK, hcomm⟩ := hCmp_p B Wsp Ysp RW RY D evP evM evQ inc hActs hevP hevM hevQ
  have hlift := hLift_p B Wsp Ysp RW RY evP evM evQ inc hevP hevM hevQ
  have hTrans :=
    NodalIndex.nodal_index_transfer B.bundle g.D.k hk Wsp Ysp RW D
      (((1 - (fibCurve g p).arithmeticGenus) * (Module.finrank ℝ I.V : ℤ) + 2 * I.c) +
        ((fibCurve g p).numNodes : ℤ) * (Module.finrank ℝ I.V : ℤ))
      hRR B.pNode B.qMark B.TSub B.distinct evP evM evQ hevP hevM hevQ
  obtain ⟨_, _, _, _, _, hExtTransfer⟩ := hTrans
  obtain ⟨_, hIdxD₁, _⟩ := hExtTransfer g.D.S.E b K hK
  have hFred' : fredholmCondition (w.f p).D :=
    (fredholmCondition_iff_isFredholmOperator (w.f p).D).2 hFred_w
  let L := continuousNodalSubspace B.pNode evP evM evQ B.TSub
  let D₁ : (↥L × g.D.S.E) →L[ℝ] Ysp := (restrictedOperator D L).coprod b + K
  have hbij := squareMaps_bijective_of_lift D₁ (w.f p).D inc.i inc.j hcomm
    inc.i_inj inc.j_inj inc.j_dense hFred' hlift
  have hEq : operatorIndex D₁ = operatorIndex (w.f p).D :=
    operatorIndex_eq_of_squareMaps_bijective D₁ (w.f p).D inc.i inc.j hcomm hbij.1 hbij.2
  have hGenus : (fibCurve g p).arithmeticGenus = (I.g : ℤ) :=
    (g.D.S.P.obj (g.D.base p)).val.genus_eq
  have hRank : (Module.finrank ℝ (Fin (Module.finrank ℝ I.V) → ℝ) : ℤ) =
      (Module.finrank ℝ I.V : ℤ) := by
    simp
  rw [← hEq, hIdxD₁]
  simp only [hGenus, hRank]
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Basic
end
