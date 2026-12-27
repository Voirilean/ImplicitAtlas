import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.Basic

open Set
open scoped TensorProduct
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3 · 外积（叉乘之前）的自然性与 Leibniz 公式 -/
theorem verify_EQ_CANONICAL_LAW_EXTERNAL :
    (∀ (R : Type) [CommRing R] {I1 I2 K : Type} (Y1 : MFSet I1) (Y2 : MFSet I2) (Z : MFSet K)
    (A1 A2 X1 X2 X1' X2' : Type) [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X1'] [TopologicalSpace X2'] [LinearOrder A1] [LinearOrder A2]
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (T1 : Set X1) (T2 : Set X2) (T1' : Set X1') (T2' : Set X2') (F1 F2 F1' F2' : ObsSpace)
    (f1 : C(X1, X1')) (h1 : MapsTo f1 T1 T1') (f2 : C(X2, X2')) (h2 : MapsTo f2 T2 T2')
    (h : MapsTo (f1.prodMap f2) (prodSub T1 T2) (prodSub T1' T2'))
    (ρ1 : F1.V ≃L[ℝ] F1'.V) (ρ2 : F2.V ≃L[ℝ] F2'.V) (p q : ℕ),
    (prodPre R μ hμ (A1 := A1) (A2 := A2) T1' T2' p q F1' F2') ∘ₗ
        TensorProduct.map
          (TensorProduct.map (pushSpace R (Y := Y1) (A := A1) f1 h1 p) (lineCast R F1 F1' ρ1))
          (TensorProduct.map (pushSpace R (Y := Y2) (A := A2) f2 h2 q) (lineCast R F2 F2' ρ2)) =
      TensorProduct.map (pushSpace R (Y := Z) (A := A1 ⊕ₗ A2) (f1.prodMap f2) h (p + q))
          (lineCast R (F1.prod F2) (F1'.prod F2') (ρ1.prod ρ2)) ∘ₗ
        prodPre R μ hμ (A1 := A1) (A2 := A2) T1 T2 p q F1 F2) ∧
    (FaceOrientationWellPosed → ProductOrientationWellPosed → ProductFaceWellPosed →
  ∀ (R : Type) [CommRing R] {I1 I2 K : Type} (Y1 : MFSet I1) (Y2 : MFSet I2) (Z : MFSet K)
    (A1 A2 X1 X2 : Type) [TopologicalSpace X1] [TopologicalSpace X2] [LinearOrder A1]
    [LinearOrder A2]
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (T1 : Set X1) (T2 : Set X2) (F1 F2 : ObsSpace),
    -- both factors of positive degree
    (∀ (p q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1)) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 (q + 1)) (l2 : Line R F2)
      (h : p + 1 + (q + 1) = p + q + 1 + 1) (h1 : p + (q + 1) = p + q + 1)
      (h2 : p + 1 + q = p + q + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (p + q + 1)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) (q + 1) F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 p (q + 1) F1 F2
              ((pairDiff R T1 p c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2))) +
          (-1 : R) ^ (p + 1) • TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) q F1 F2
              ((c1 ⊗ₜ l1) ⊗ₜ (pairDiff R T2 q c2 ⊗ₜ l2)))) ∧
    -- first factor of degree zero
    (∀ (q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 0) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 (q + 1)) (l2 : Line R F2) (h : 0 + (q + 1) = 0 + q + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (0 + q)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 0 (q + 1) F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        prodPre R μ hμ T1 T2 0 q F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (pairDiff R T2 q c2 ⊗ₜ l2))) ∧
    -- second factor of degree zero
    (∀ (p : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1)) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 0) (l2 : Line R F2) (h : p + 1 + 0 = p + 0 + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (p + 0)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) 0 F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        prodPre R μ hμ T1 T2 p 0 F1 F2 ((pairDiff R T1 p c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) :=
  @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.proved
