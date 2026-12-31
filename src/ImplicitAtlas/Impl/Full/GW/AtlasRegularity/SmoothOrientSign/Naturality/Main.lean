import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation

/-!
# Pardon B.13 — Naturality of Integral Orientation under Strict Complex Conjugation

Proves `ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.Naturality`: if two `ModelAt m d`
realisations `a, b` are linked by complex-linear Banach isomorphisms `P : a.W ≃L[ℝ] b.W`,
`R : a.Y ≃L[ℝ] b.Y` conjugating `D` to `D'`, `C` to `C'`, and sending the real kernel frame of
`a.M.D` vector-by-vector to that of `b.M.D`, then `a.value = b.value`.
-/

noncomputable section

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Naturality.Main

private lemma orientationTransport_trans {U V W : Type}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e₁ : U ≃ₗ[ℝ] V) (e₂ : V ≃ₗ[ℝ] W) :
    orientationTransport (e₁.trans e₂) =
      (orientationTransport e₁).trans (orientationTransport e₂) := by
  refine LinearEquiv.ext fun φ => Subtype.ext (funext fun y => ?_)
  rfl

private lemma det_push_left {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (ca : DetFrame.Frame A) (cb : DetFrame.Frame B) (e : A ≃ₗ[ℝ] B) :
    (DetFrame.push ca e).det cb = ca.det (DetFrame.push cb e.symm) := by
  change ((ca.map e).reindex (finCongr e.finrank_eq)).det cb = _
  rw [Basis.det_reindex, Basis.det_map]
  congr 1
  funext i
  simp only [Function.comp_apply, DetFrame.push, Basis.reindex_apply, Basis.map_apply]
  congr 2

private lemma conjPath_straightPath {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (g : CompactAnalysis) (P : W₁ ≃L[ℝ] W₂) (R : Y₁ ≃L[ℝ] Y₂)
    (aD aC : Locus W₁ Y₁) (hcomp₁ : IsCompactOperator (aC.val - aD.val))
    (hcomp₂ : IsCompactOperator ((conjLocus P R aC).val - (conjLocus P R aD).val)) :
    conjPath P R (straightPath g aD aC hcomp₁) =
      straightPath g (conjLocus P R aD) (conjLocus P R aC) hcomp₂ := by
  ext t w
  change R ((aD.val + t.val • (aC.val - aD.val)) (P.symm w)) =
    R (aD.val (P.symm w)) + t.val • (R (aC.val (P.symm w)) - R (aD.val (P.symm w)))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, map_add, map_smul, map_sub]

private lemma complex_endpoint_eq {m d : ℕ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (J₁ : ContinuousComplexStruct W₁) (K₁ : ContinuousComplexStruct Y₁)
    (J₂ : ContinuousComplexStruct W₂) (K₂ : ContinuousComplexStruct Y₂)
    (M₁ : Fibre m d W₁ Y₁ J₁ K₁)
    (P : W₁ ≃L[ℝ] W₂) (R : Y₁ ≃L[ℝ] Y₂)
    (hPJ : ∀ w, P (J₁.J w) = J₂.J (P w))
    (hRK : ∀ y, R (K₁.J y) = K₂.J (R y))
    (hD₂ : fredholmCondition (conjugated M₁.D P R))
    (onto₂ : Function.Surjective (conjugated M₁.D P R))
    (hC₂ : fredholmCondition (conjugated M₁.C P R))
    (lin₂ : ∀ w, conjugated M₁.C P R (J₂.J w) = K₂.J (conjugated M₁.C P R w))
    (comp₂ : IsCompactOperator (conjugated M₁.C P R - conjugated M₁.D P R))
    (frame₂ : Q m d ≃ₗ[ℝ] operatorKernel (conjugated M₁.D P R)) :
    let a : ModelAt m d := ⟨W₁, Y₁, J₁, K₁, M₁⟩
    let b : ModelAt m d := ⟨W₂, Y₂, J₂, K₂, ⟨conjugated M₁.D P R, conjugated M₁.C P R,
      hD₂, onto₂, hC₂, lin₂, comp₂, frame₂⟩⟩
    ((conjOfEquiv M₁.C P R M₁.hC).orientation M₁.C P R M₁.hC).trans
      (orientationTransport b.complexAxis) = orientationTransport a.complexAxis := by
  intro a b
  letI : FiniteDimensional ℝ (operatorKernel M₁.C) := M₁.hC.2.1
  letI : FiniteDimensional ℝ (operatorCokernel M₁.C) := M₁.hC.2.2
  letI : FiniteDimensional ℝ (operatorKernel (conjugated M₁.C P R)) := hC₂.2.1
  letI : FiniteDimensional ℝ (operatorCokernel (conjugated M₁.C P R)) := hC₂.2.2
  let cC := conjOfEquiv M₁.C P R M₁.hC
  let cKa := J₁.kernel K₁ M₁.C M₁.linear
  let cCa := J₁.cokernel K₁ M₁.C M₁.linear
  let cKb := J₂.kernel K₂ (conjugated M₁.C P R) lin₂
  let cCb := J₂.cokernel K₂ (conjugated M₁.C P R) lin₂
  have hkerJ : ∀ x, cC.ker (cKa.J x) = cKb.J (cC.ker x) := by
    intro x
    apply Subtype.ext
    rw [cC.ker_apply]
    exact (hPJ x.val).trans (congrArg J₂.J (cC.ker_apply x).symm)
  have hcokerJ : ∀ q, cC.coker (cCa.J q) = cCb.J (cC.coker q) := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (cC.coker_apply (K₁.J y)).trans <|
      (congrArg (LinearMap.range (conjugated M₁.C P R).toLinearMap).mkQ (hRK y)).trans <|
      congrArg cCb.J (cC.coker_apply y).symm
  have hcokerJ_symm : ∀ q, cC.coker.symm (cCb.J q) = cCa.J (cC.coker.symm q) := by
    intro q
    apply cC.coker.injective
    rw [cC.coker.apply_symm_apply, hcokerJ, cC.coker.apply_symm_apply]
  have hdetK : 0 < cKb.canonicalFrame.det (DetFrame.push cKa.canonicalFrame cC.ker) :=
    ComplexStruct.canonicalFrame_push_det_pos cKa cKb cC.ker hkerJ
  have hdetC : 0 < (DetFrame.push cCa.canonicalFrame cC.coker).det cCb.canonicalFrame := by
    rw [det_push_left]
    exact ComplexStruct.canonicalFrame_push_det_pos cCb cCa cC.coker.symm hcokerJ_symm
  have hoC_fr : cC.orientation M₁.C P R M₁.hC = orientationTransport
      (DetFrame.transport cKa.canonicalFrame cCa.canonicalFrame cC.ker cC.coker) :=
    frameIndependent M₁.C P R cC M₁.hC cKa.canonicalFrame cCa.canonicalFrame
  rw [hoC_fr, ← orientationTransport_trans]
  refine (orientationTransport_eq_of_pos_smul a.complexAxis
    ((DetFrame.transport cKa.canonicalFrame cCa.canonicalFrame cC.ker cC.coker).trans
      b.complexAxis)
    (cKb.canonicalFrame.det (DetFrame.push cKa.canonicalFrame cC.ker) *
      (DetFrame.push cCa.canonicalFrame cC.coker).det cCb.canonicalFrame)
    (mul_pos hdetK hdetC) fun x => ?_).symm
  change DetFrame.coord cKb.canonicalFrame cCb.canonicalFrame
      ((DetFrame.transport cKa.canonicalFrame cCa.canonicalFrame cC.ker cC.coker) x) = _
  rw [coord_frameChange (DetFrame.push cKa.canonicalFrame cC.ker) cKb.canonicalFrame
    (DetFrame.push cCa.canonicalFrame cC.coker) cCb.canonicalFrame]
  congr 1
  simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

private lemma real_endpoint_eq {m d : ℕ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (J₁ : ContinuousComplexStruct W₁) (K₁ : ContinuousComplexStruct Y₁)
    (J₂ : ContinuousComplexStruct W₂) (K₂ : ContinuousComplexStruct Y₂)
    (M₁ : Fibre m d W₁ Y₁ J₁ K₁)
    (P : W₁ ≃L[ℝ] W₂) (R : Y₁ ≃L[ℝ] Y₂)
    (hD₂ : fredholmCondition (conjugated M₁.D P R))
    (onto₂ : Function.Surjective (conjugated M₁.D P R))
    (hC₂ : fredholmCondition (conjugated M₁.C P R))
    (lin₂ : ∀ w, conjugated M₁.C P R (J₂.J w) = K₂.J (conjugated M₁.C P R w))
    (comp₂ : IsCompactOperator (conjugated M₁.C P R - conjugated M₁.D P R))
    (frame₂ : Q m d ≃ₗ[ℝ] operatorKernel (conjugated M₁.D P R))
    (hfr : ∀ q, P (M₁.frame q).val = (frame₂ q).val) :
    let a : ModelAt m d := ⟨W₁, Y₁, J₁, K₁, M₁⟩
    let b : ModelAt m d := ⟨W₂, Y₂, J₂, K₂, ⟨conjugated M₁.D P R, conjugated M₁.C P R,
      hD₂, onto₂, hC₂, lin₂, comp₂, frame₂⟩⟩
    ((conjOfEquiv M₁.D P R M₁.hD).orientation M₁.D P R M₁.hD).trans
      (orientationTransport b.axis) = orientationTransport a.axis := by
  intro a b
  letI : FiniteDimensional ℝ (operatorKernel M₁.D) := M₁.hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel M₁.D) := M₁.hD.2.2
  letI : FiniteDimensional ℝ (operatorKernel (conjugated M₁.D P R)) := hD₂.2.1
  letI : FiniteDimensional ℝ (operatorCokernel (conjugated M₁.D P R)) := hD₂.2.2
  let cD := conjOfEquiv M₁.D P R M₁.hD
  have hkerD : M₁.frame.trans cD.ker = frame₂ := by
    refine LinearEquiv.ext fun q => Subtype.ext ?_
    exact (cD.ker_apply (M₁.frame q)).trans (hfr q)
  have hpushKerD : DetFrame.push (DetFrame.push (orderedFrame m d) M₁.frame) cD.ker =
      DetFrame.push (orderedFrame m d) frame₂ := by
    rw [push_push, hkerD]
  have hsubCoker : Subsingleton (operatorCokernel (conjugated M₁.D P R)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hzero : ∀ w : Y₂,
        (Submodule.Quotient.mk w : operatorCokernel (conjugated M₁.D P R)) = 0 := by
      intro w
      rw [Submodule.Quotient.mk_eq_zero]
      exact onto₂ w
    rw [hzero u, hzero v]
  have hpushCokerD : DetFrame.push (Module.finBasis ℝ (operatorCokernel M₁.D)) cD.coker =
      Module.finBasis ℝ (operatorCokernel (conjugated M₁.D P R)) :=
    Basis.eq_of_apply_eq fun _ => Subsingleton.elim _ _
  have hoD_fr : cD.orientation M₁.D P R M₁.hD = orientationTransport
      (DetFrame.transport (DetFrame.push (orderedFrame m d) M₁.frame)
        (Module.finBasis ℝ (operatorCokernel M₁.D)) cD.ker cD.coker) :=
    frameIndependent M₁.D P R cD M₁.hD (DetFrame.push (orderedFrame m d) M₁.frame)
      (Module.finBasis ℝ (operatorCokernel M₁.D))
  rw [hoD_fr, ← orientationTransport_trans]
  congr 1
  refine LinearEquiv.ext fun x => ?_
  change DetFrame.coord (DetFrame.push (orderedFrame m d) frame₂)
      (Module.finBasis ℝ (operatorCokernel (conjugated M₁.D P R)))
      ((DetFrame.transport (DetFrame.push (orderedFrame m d) M₁.frame)
        (Module.finBasis ℝ (operatorCokernel M₁.D)) cD.ker cD.coker) x) =
    DetFrame.coord (DetFrame.push (orderedFrame m d) M₁.frame)
      (Module.finBasis ℝ (operatorCokernel M₁.D)) x
  rw [← hpushKerD, ← hpushCokerD]
  simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private lemma naturality_of_eq {m d : ℕ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (J₁ : ContinuousComplexStruct W₁) (K₁ : ContinuousComplexStruct Y₁)
    (J₂ : ContinuousComplexStruct W₂) (K₂ : ContinuousComplexStruct Y₂)
    (M₁ : Fibre m d W₁ Y₁ J₁ K₁)
    (P : W₁ ≃L[ℝ] W₂) (R : Y₁ ≃L[ℝ] Y₂)
    (hPJ : ∀ w, P (J₁.J w) = J₂.J (P w))
    (hRK : ∀ y, R (K₁.J y) = K₂.J (R y))
    (hD₂ : fredholmCondition (conjugated M₁.D P R))
    (onto₂ : Function.Surjective (conjugated M₁.D P R))
    (hC₂ : fredholmCondition (conjugated M₁.C P R))
    (lin₂ : ∀ w, conjugated M₁.C P R (J₂.J w) = K₂.J (conjugated M₁.C P R w))
    (comp₂ : IsCompactOperator (conjugated M₁.C P R - conjugated M₁.D P R))
    (frame₂ : Q m d ≃ₗ[ℝ] operatorKernel (conjugated M₁.D P R))
    (hfr : ∀ q, P (M₁.frame q).val = (frame₂ q).val) :
    let a : ModelAt m d := ⟨W₁, Y₁, J₁, K₁, M₁⟩
    let b : ModelAt m d := ⟨W₂, Y₂, J₂, K₂, ⟨conjugated M₁.D P R, conjugated M₁.C P R,
      hD₂, onto₂, hC₂, lin₂, comp₂, frame₂⟩⟩
    a.value = b.value := by
  intro a b
  let h := determinantFamilyAnalysis.2.2.2
  let aD : Locus W₁ Y₁ := ⟨M₁.D, M₁.hD⟩
  let aC : Locus W₁ Y₁ := ⟨M₁.C, M₁.hC⟩
  let oD := (conjOfEquiv M₁.D P R M₁.hD).orientation M₁.D P R M₁.hD
  let oC := (conjOfEquiv M₁.C P R M₁.hC).orientation M₁.C P R M₁.hC
  let t_a := compactComparison h.1 h.2.1 aD aC M₁.compact
  let t_b := compactComparison h.1 h.2.1 (conjLocus P R aD) (conjLocus P R aC) comp₂
  have hsq : t_b = oD.symm.trans (t_a.trans oC) := by
    have hpath := conjPath_straightPath h.2.1 P R aD aC M₁.compact comp₂
    have htr := pathTransport_conjPath h.1 P R (straightPath h.2.1 aD aC M₁.compact)
    change pathTransport h.1 (straightPath h.2.1 (conjLocus P R aD) (conjLocus P R aC) comp₂) = _
    rw [← hpath]
    exact htr
  have hsq_symm : ∀ x, t_b.symm (oC x) = oD (t_a.symm x) := by
    intro x
    rw [hsq]
    simp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
    exact congrArg (fun v => oD (t_a.symm v)) (oC.symm_apply_apply x)
  have hoC : oC.trans (orientationTransport b.complexAxis) = orientationTransport a.complexAxis :=
    complex_endpoint_eq J₁ K₁ J₂ K₂ M₁ P R hPJ hRK hD₂ onto₂ hC₂ lin₂ comp₂ frame₂
  have hoD : oD.trans (orientationTransport b.axis) = orientationTransport a.axis :=
    real_endpoint_eq J₁ K₁ J₂ K₂ M₁ P R hD₂ onto₂ hC₂ lin₂ comp₂ frame₂ hfr
  let e1 : integralOrientation ℝ :=
    (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1
  have hgenC : oC ((orientationTransport a.complexAxis).symm e1) =
      (orientationTransport b.complexAxis).symm e1 := by
    apply (orientationTransport b.complexAxis).injective
    have h1 := congrArg (fun f => f ((orientationTransport a.complexAxis).symm e1)) hoC
    simp only [LinearEquiv.trans_apply] at h1
    rw [(orientationTransport b.complexAxis).apply_symm_apply]
    exact h1.trans ((orientationTransport a.complexAxis).apply_symm_apply e1)
  have hgen : b.generator 1 = oD (a.generator 1) := by
    change t_b.symm ((orientationTransport b.complexAxis).symm e1) =
      oD (t_a.symm ((orientationTransport a.complexAxis).symm e1))
    rw [← hgenC, hsq_symm]
  have hval := congrArg (fun f => (f (a.generator 1)).val 1) hoD
  simp only [LinearEquiv.trans_apply] at hval
  change (oD (a.generator 1)).val (b.axis.symm 1) = (a.generator 1).val (a.axis.symm 1) at hval
  rw [← hgen] at hval
  exact hval.symm

theorem proved : Naturality := by
  intro m d a b hab
  rcases a with ⟨W₁, Y₁, J₁, K₁, M₁⟩
  rcases b with ⟨W₂, Y₂, J₂, K₂, ⟨D₂, C₂, hD₂, onto₂, hC₂, lin₂, comp₂, frame₂⟩⟩
  obtain ⟨P, R, hPJ, hRK, hD, hC, hfr⟩ := hab
  dsimp only at P R hPJ hRK hD hC hfr
  have hD_eq : conjugated M₁.D P R = D₂ := by
    ext w
    rw [conjugated_apply, hD, P.apply_symm_apply]
  have hC_eq : conjugated M₁.C P R = C₂ := by
    ext w
    rw [conjugated_apply, hC, P.apply_symm_apply]
  subst hD_eq
  subst hC_eq
  exact naturality_of_eq J₁ K₁ J₂ K₂ M₁ P R hPJ hRK hD₂ onto₂ hC₂ lin₂ comp₂ frame₂ hfr

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Naturality.Main
