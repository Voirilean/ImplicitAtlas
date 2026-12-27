import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Core

/-! # The Koszul Leibniz rule of the components of the product step formula -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.StepExistenceSpec
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

section Diff

variable (R : Type) [CommRing R] {I1 I2 I3 : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
  {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3]
  [LinearOrder A1] [LinearOrder A2] [LinearOrder A3]
  {T1 : Set X1} {T2 : Set X2} {T3 : Set X3}
  {ι1 ι2 ι3 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
  [DecidableEq ι3] [Fintype ι3]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex) (hμ : μ.Valid)
  (L1 : GA.Labels.{0,0} ι1) (L2 : GA.Labels.{0,0} ι2) (L3 : GA.Labels.{0,0} ι3)
  {New : Type} [Fintype New]
  (step : StepData R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3 (prodSub T1 T2) T3
    ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3) New)
  (M1 : MFPairModel Y1 A1 T1 R) (M2 : MFPairModel Y2 A2 T2 R) (N : MFPairModel Y3 A3 T3 R)
  (act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C))
  (act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C))
  (act3 : GA.Gamma L3 Finset.univ → (N.C ⟶ N.C))
  (en : Fin (Fintype.card New) ≃ New)
  (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1))
  (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2)) (σ3 : GA.Gamma L3 Finset.univ → C(X3, X3))
  (hS : StepSymmProd L1 L2 L3 σ1 σ2 σ3 step)
  (hM1 : ∀ g, M1.Induced M1 (σ1 g) (act1 g)) (hM2 : ∀ g, M2.Induced M2 (σ2 g) (act2 g))
  (hN : ∀ g, N.Induced N (σ3 g) (act3 g)) (ε : ℕ → R)

/-- The signed component in chain degrees `(p, q)`. -/
def prodF (p q m : ℕ) (h : p + q + step.degree = m) :
    (VA.fixedChains R L1 Finset.univ M1.C act1).X p ⊗[R]
        (VA.fixedChains R L2 Finset.univ M2.C act2).X q →ₗ[R]
      (VA.fixedChains R L3 Finset.univ N.C act3).X m :=
  ε q • prodCore R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN p q m h

theorem readFixed_prodF (p q m : ℕ) (h : p + q + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X p)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X q) :
    readFixed L3 N act3 m (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε p q m h (x ⊗ₜ[R] y)) =
      ε q • TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (step.canonical en (p + q) (prodPre R μ hμ T1 T2 p q (CellSteps.obsSpace L1)
          (CellSteps.obsSpace L2)
          (readFixed L1 M1 act1 p x ⊗ₜ[R] readFixed L2 M2 act2 q y))) := by
  unfold prodF
  rw [LinearMap.smul_apply, map_smul, readFixed_prodCore]

variable
  (hD1 : ∀ (n : ℕ) (z : (VA.fixedChains R L1 Finset.univ M1.C act1).X (n + 1)),
    readFixed L1 M1 act1 n (((VA.fixedChains R L1 Finset.univ M1.C act1).d (n + 1) n).hom z) =
      TensorProduct.map (pairDiff R T1 n) LinearMap.id (readFixed L1 M1 act1 (n + 1) z))
  (hD2 : ∀ (n : ℕ) (z : (VA.fixedChains R L2 Finset.univ M2.C act2).X (n + 1)),
    readFixed L2 M2 act2 n (((VA.fixedChains R L2 Finset.univ M2.C act2).d (n + 1) n).hom z) =
      TensorProduct.map (pairDiff R T2 n) LinearMap.id (readFixed L2 M2 act2 (n + 1) z))
  (hD3 : ∀ (n : ℕ) (z : (VA.fixedChains R L3 Finset.univ N.C act3).X (n + 1)),
    readFixed L3 N act3 n (((VA.fixedChains R L3 Finset.univ N.C act3).d (n + 1) n).hom z) =
      TensorProduct.map (pairDiff R T3 n) LinearMap.id (readFixed L3 N act3 (n + 1) z))

include hD3 in
/-- The differential of a component is the canonical formula of the differential. -/
theorem d_prodF (n1 n2 s m : ℕ) (hs : n1 + n2 = s + 1) (hm : n1 + n2 + step.degree = m + 1)
    (hm' : s + step.degree = m) (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X n1)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X n2) :
    readFixed L3 N act3 m (((VA.fixedChains R L3 Finset.univ N.C act3).d (m + 1) m).hom
        (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε n1 n2 (m + 1) hm (x ⊗ₜ[R] y))) =
      ε n2 • TensorProduct.map (pairCast R hm').toLinearMap LinearMap.id
        (step.canonical en s (TensorProduct.map (pairDiff R (prodSub T1 T2) s) LinearMap.id
          (TensorProduct.map (pairCast R hs).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2)
              (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y))))) := by
  subst hm'
  obtain ⟨hstep, -⟩ := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved.2
    ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3
    (prodSub T1 T2) T3 ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2))
    (CellSteps.obsSpace L3) New step hS.2.2.2.1 (Fintype.card New) en
  rw [hD3, readFixed_prodF]
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply, map_smul]
  refine congrArg (ε n2 • ·) ?_
  have e1 : s + 1 + step.degree = s + step.degree + 1 := by omega
  have c := canonical_cast step en (n1 + n2) (s + 1) hs (by omega)
    (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2)
      (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y))
  have h1 := LinearMap.congr_fun (hstep s e1)
    (TensorProduct.map (pairCast R hs).toLinearMap LinearMap.id
      (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2)
        (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)))
  simp only [LinearMap.comp_apply] at h1
  rw [← c] at h1
  refine Eq.trans (congrArg _ ?_) h1
  exact (pairCast_trans_apply _ _ _ _ e1 hm _).symm

variable (col1 : ℤ) (hε : ∀ n, ε (n + 1) = HA.shiftSign R col1 * ε n)

include hD1 hD2 hD3 hε in
theorem prodF_pp (p q m : ℕ) (hm : p + 1 + (q + 1) + step.degree = m + 1)
    (h1 : p + (q + 1) + step.degree = m) (h2 : p + 1 + q + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X (p + 1))
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X (q + 1)) :
    ((VA.fixedChains R L3 Finset.univ N.C act3).d (m + 1) m).hom
        (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε (p + 1) (q + 1) (m + 1) hm (x ⊗ₜ[R] y)) =
      prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε p (q + 1) m h1
          (((VA.fixedChains R L1 Finset.univ M1.C act1).d (p + 1) p).hom x ⊗ₜ[R] y) +
        HA.shiftSign R (col1 - ((p + 1 : ℕ) : ℤ)) • prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε (p + 1) q m h2
          (x ⊗ₜ[R] ((VA.fixedChains R L2 Finset.univ M2.C act2).d (q + 1) q).hom y) := by
  apply readFixed_injective L3 N act3 m
  have hm' : p + q + 1 + step.degree = m := by omega
  rw [d_prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD3 (p + 1) (q + 1) (p + q + 1) m (by omega) hm hm',
    leib_pp μ hμ T1 T2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2) p q _ _
      (by omega) (by omega) (by omega), map_add, map_smul, map_add, map_smul,
    canonical_cast_comm step en _ _ _ _ h1, canonical_cast_comm step en _ _ _ _ h2, smul_add,
    smul_smul, map_add, map_smul, readFixed_prodF, readFixed_prodF, hD1, hD2, smul_smul,
    ← prod_sign col1 ε hε (p + 1) q, mul_comm (ε (q + 1))]

include hD2 hD3 hε in
theorem prodF_zp (q m : ℕ) (hm : 0 + (q + 1) + step.degree = m + 1)
    (h2 : 0 + q + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X 0)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X (q + 1)) :
    ((VA.fixedChains R L3 Finset.univ N.C act3).d (m + 1) m).hom
        (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε 0 (q + 1) (m + 1) hm (x ⊗ₜ[R] y)) =
      HA.shiftSign R (col1 - ((0 : ℕ) : ℤ)) • prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε 0 q m h2
        (x ⊗ₜ[R] ((VA.fixedChains R L2 Finset.univ M2.C act2).d (q + 1) q).hom y) := by
  apply readFixed_injective L3 N act3 m
  rw [d_prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD3 0 (q + 1) (0 + q) m (by omega) hm h2,
    leib_zp μ hμ T1 T2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2) q _ _ (by omega),
    map_smul, readFixed_prodF, hD2, smul_smul, ← prod_sign col1 ε hε 0 q, pow_zero, one_mul]

include hD1 hD3 in
theorem prodF_pz (p m : ℕ) (hm : p + 1 + 0 + step.degree = m + 1) (h1 : p + 0 + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X (p + 1))
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X 0) :
    ((VA.fixedChains R L3 Finset.univ N.C act3).d (m + 1) m).hom
        (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε (p + 1) 0 (m + 1) hm (x ⊗ₜ[R] y)) =
      prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε p 0 m h1
        (((VA.fixedChains R L1 Finset.univ M1.C act1).d (p + 1) p).hom x ⊗ₜ[R] y) := by
  apply readFixed_injective L3 N act3 m
  rw [d_prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD3 (p + 1) 0 (p + 0) m (by omega) hm h1,
    leib_pz μ hμ T1 T2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2) p _ _ (by omega),
    readFixed_prodF, hD1]

include hD3 in
theorem prodF_00 (m : ℕ) (hm : 0 + 0 + step.degree = m + 1)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X 0)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X 0) :
    ((VA.fixedChains R L3 Finset.univ N.C act3).d (m + 1) m).hom
        (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε 0 0 (m + 1) hm (x ⊗ₜ[R] y)) = 0 := by
  apply readFixed_injective L3 N act3 m
  obtain ⟨-, hzero⟩ := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved.2
    ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3
    (prodSub T1 T2) T3 ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2))
    (CellSteps.obsSpace L3) New step hS.2.2.2.1 (Fintype.card New) en
  rw [hD3, readFixed_prodF, map_zero]
  simp only [map_smul]
  have h := LinearMap.congr_fun (hzero m (by omega))
    (prodPre R μ hμ T1 T2 0 0 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2)
      (readFixed L1 M1 act1 0 x ⊗ₜ[R] readFixed L2 M2 act2 0 y))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact (congrArg (ε 0 • ·) h).trans (smul_zero _)

end Diff

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

end
