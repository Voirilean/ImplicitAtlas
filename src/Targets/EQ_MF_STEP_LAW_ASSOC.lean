import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic

open CategoryTheory Set
open scoped TensorProduct
open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_EQ_MF_STEP_LAW_ASSOC_assocData :
    ∀ (R : Type) [CommRing R] {K K' : Type} {A1 A2 A3 X1 X2 X3 : Type} [LinearOrder A1]
      [LinearOrder A2] [LinearOrder A3] [TopologicalSpace X1] [TopologicalSpace X2]
      [TopologicalSpace X3] (T1 : Set X1) (T2 : Set X2) (T3 : Set X3) (F1 F2 F3 : ObsSpace)
      (Z : MFSet K) (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid),
      (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Z Z' ψ hψ).φ = ψ ∧
      (∀ a, (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Z Z' ψ hψ).e a =
        OrderIso.sumLexAssoc A1 A2 A3 a) ∧
      (∀ x1 x2 x3 v,
        (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Z Z' ψ hψ).g
          (((x1, x2), x3), v) = (x1, (x2, x3))) ∧
      (∀ a b c v,
        (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Z Z' ψ hψ).obsEquiv
          (((a, b), c), v) = (a, (b, c))) := by
  intros
  exact ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem verify_EQ_MF_STEP_LAW_ASSOC_prodAssocPre :
  ∀ (R : Type) [CommRing R] {I1 I2 I3 K12 K23 Ka Kb : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
    {Y3 : MFSet I3} {Z12 : MFSet K12} {Z23 : MFSet K23} {Za : MFSet Ka} {Zb : MFSet Kb}
    {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3]
    [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] (T1 : Set X1) (T2 : Set X2) (T3 : Set X3)
    (F1 F2 F3 : ObsSpace)
    (μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex) (h12 : μ12.Valid)
    (ν : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Za.toFaceIndex) (hν : ν.Valid)
    (μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex) (h23 : μ23.Valid)
    (ν' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Zb.toFaceIndex) (hν' : ν'.Valid)
    (α : Za.toFaceIndex.Hom Zb.toFaceIndex) (hα : α.Valid),
    α.comp (ν.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex) →
    ∀ (p q r : ℕ) (en : Fin 0 ≃ Empty) (h : p + (q + r) = p + q + r +
        (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).degree),
      (assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).canonical en
            (p + q + r) ∘ₗ
          prodPre R ν hν (prodSub T1 T2) T3 (p + q) r (F1.prod F2) F3 ∘ₗ
            TensorProduct.map (prodPre R μ12 h12 T1 T2 p q F1 F2) LinearMap.id =
        TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
          prodPre R ν' hν' T1 (prodSub T2 T3) p (q + r) F1 (F2.prod F3) ∘ₗ
            TensorProduct.map LinearMap.id (prodPre R μ23 h23 T2 T3 q r F2 F3) ∘ₗ
              (TensorProduct.assoc R _ _ _).toLinearMap :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.prodAssocPre

theorem verify_EQ_MF_STEP_LAW_ASSOC_prodAssocLaw :
  ∀ (R : Type) [CommRing R]
    {I1 I2 I3 K12 K23 Ka Kb J12 J23 K' K'' J : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
    {Y3 : MFSet I3} {Z12 : MFSet K12} {Z23 : MFSet K23} {Za : MFSet Ka} {Zb : MFSet Kb}
    {W12 : MFSet J12} {W23 : MFSet J23} {Z' : MFSet K'} {Z'' : MFSet K''} {W : MFSet J}
    {A1 A2 A3 B12 B23 B X1 X2 X3 V12 V23 V : Type} [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X3] [TopologicalSpace V12] [TopologicalSpace V23] [TopologicalSpace V]
    [LinearOrder A1] [LinearOrder A2] [LinearOrder A3] [LinearOrder B12] [LinearOrder B23]
    [LinearOrder B] (T1 : Set X1) (T2 : Set X2) (T3 : Set X3) {U12 : Set V12} {U23 : Set V23}
    {U : Set V} (F1 F2 F3 : ObsSpace) {G12 G23 G : ObsSpace} {N12 N23 N3 N1 : Type}
    [Fintype N12] [Fintype N23] [Fintype N3] [Fintype N1]
    (μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex) (h12 : μ12.Valid)
    (κ12 : StepData R Z12 W12 (A1 ⊕ₗ A2) B12 (X1 × X2) V12 (prodSub T1 T2) U12 (F1.prod F2)
      G12 N12)
    (ν : (W12.toFaceIndex.prod Y3.toFaceIndex).Hom Z'.toFaceIndex) (hν : ν.Valid)
    (κ3 : StepData R Z' W (B12 ⊕ₗ A3) B (V12 × X3) V (prodSub U12 T3) U (G12.prod F3) G N3)
    (μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex) (h23 : μ23.Valid)
    (κ23 : StepData R Z23 W23 (A2 ⊕ₗ A3) B23 (X2 × X3) V23 (prodSub T2 T3) U23 (F2.prod F3)
      G23 N23)
    (ν' : (Y1.toFaceIndex.prod W23.toFaceIndex).Hom Z''.toFaceIndex) (hν' : ν'.Valid)
    (κ1 : StepData R Z'' W (A1 ⊕ₗ B23) B (X1 × V23) V (prodSub T1 U23) U (F1.prod G23) G N1)
    (ρ : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Za.toFaceIndex) (hρ : ρ.Valid)
    (ρ' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Zb.toFaceIndex) (hρ' : ρ'.Valid)
    (ψ : Za.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (ψ' : Zb.toFaceIndex.Hom Z''.toFaceIndex) (hψ' : ψ'.Valid)
    (α : Za.toFaceIndex.Hom Zb.toFaceIndex) (hα : α.Valid)
    (σ : N12 ⊕ N3 ≃ Empty ⊕ (N23 ⊕ N1)),
    ψ.comp ρ = ν.comp (prodHom κ12.φ (FaceIndex.Hom.id Y3.toFaceIndex)) →
    ψ'.comp ρ' = ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ23.φ) →
    α.comp (ρ.comp (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex))) =
      (ρ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
        (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex) →
    Matching R ((timesRight κ12 T3 F3 Za Z' ψ hψ).comp κ3)
      ((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Za Zb α hα).comp
        ((timesLeft κ23 T1 F1 Zb Z'' ψ' hψ').comp κ1)) σ →
    ∀ {a b c d : ℕ} (e12 : Fin a ≃ N12) (e3 : Fin b ≃ N3) (e23 : Fin c ≃ N23)
      (e1 : Fin d ≃ N1) (p q r : ℕ)
      (h : p + (q + r + κ23.degree) + κ1.degree = p + q + κ12.degree + r + κ3.degree),
      canonicalProd R ν hν κ3 e3 (p + q + κ12.degree) r ∘ₗ
          TensorProduct.map (canonicalProd R μ12 h12 κ12 e12 p q) LinearMap.id =
        (-1 : R) ^ (κ12.degree * (r + F3.dim)) •
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            canonicalProd R ν' hν' κ1 e1 p (q + r + κ23.degree) ∘ₗ
              TensorProduct.map LinearMap.id (canonicalProd R μ23 h23 κ23 e23 q r) ∘ₗ
                (TensorProduct.assoc R _ _ _).toLinearMap) :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.prodAssocLaw
