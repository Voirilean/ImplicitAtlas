import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Leibniz

/-! # The components of the product step formula

The canonical product formula read through the models of the three pairs takes invariant chains to
invariant chains. -/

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

/-! ## Differentials read through a model -/

theorem readFixed_d_succ {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A X : Type}
    [TopologicalSpace X] {T : Set X} {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (M : MFPairModel Y A T R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)) (n : ℕ)
    (z : (VA.fixedChains R L Finset.univ M.C act).X (n + 1)) :
    letI := M.horiz.indexOrder
    readFixed L M act n (((VA.fixedChains R L Finset.univ M.C act).d (n + 1) n).hom z) =
      TensorProduct.map (pairDiff R T n) LinearMap.id (readFixed L M act (n + 1) z) := by
  letI := M.horiz.indexOrder
  rw [readFixed_d M L act (n + 1) n rfl]
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]

theorem readFixed_codRestrict {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A X : Type}
    [TopologicalSpace X] {T : Set X} {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (M : MFPairModel Y A T R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)) (n : ℕ) {P : Type} [AddCommGroup P] [Module R P]
    (g : P →ₗ[R] M.C.X n ⊗[R] Module.Dual R (GA.ObsLine L Finset.univ R))
    (hg : ∀ z, g z ∈ VA.fixedPart R L Finset.univ M.C act n) (z : P) :
    readFixed L M act n
        (LinearMap.codRestrict (VA.fixedPart R L Finset.univ M.C act n) g hg z) =
      rd M L n (g z) :=
  rfl

section Core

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

/-- The canonical formula on pairs of invariant chains. -/
def prodW (n1 n2 m : ℕ) (h : n1 + n2 + step.degree = m) :
    (VA.fixedChains R L1 Finset.univ M1.C act1).X n1 ⊗[R]
        (VA.fixedChains R L2 Finset.univ M2.C act2).X n2 →ₗ[R]
      N.C.X m ⊗[R] Module.Dual R (GA.ObsLine L3 Finset.univ R) :=
  (rd N L3 m).symm.toLinearMap ∘ₗ
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
    canonicalProd R μ hμ step en n1 n2 ∘ₗ
    TensorProduct.map (readFixed L1 M1 act1 n1) (readFixed L2 M2 act2 n2)

theorem rd_prodW (n1 n2 m : ℕ) (h : n1 + n2 + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X n1)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X n2) :
    rd N L3 m (prodW R μ hμ L1 L2 L3 step M1 M2 N act1 act2 en n1 n2 m h (x ⊗ₜ[R] y)) =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (step.canonical en (n1 + n2) (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1)
          (CellSteps.obsSpace L2)
          (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y))) := by
  unfold prodW
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul]
  try rfl

/-- The formula takes invariant values. -/
theorem prodW_mem (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1))
    (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2)) (σ3 : GA.Gamma L3 Finset.univ → C(X3, X3))
    (hS : StepSymmProd L1 L2 L3 σ1 σ2 σ3 step)
    (hM1 : ∀ g, M1.Induced M1 (σ1 g) (act1 g)) (hM2 : ∀ g, M2.Induced M2 (σ2 g) (act2 g))
    (hN : ∀ g, N.Induced N (σ3 g) (act3 g))
    (n1 n2 m : ℕ) (h : n1 + n2 + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X n1)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X n2) :
    prodW R μ hμ L1 L2 L3 step M1 M2 N act1 act2 en n1 n2 m h (x ⊗ₜ[R] y) ∈
      VA.fixedPart R L3 Finset.univ N.C act3 m := by
  intro g'
  subst h
  obtain ⟨hσ1, hσ2, hσ3, -, hcov⟩ := hS
  obtain ⟨g1, g2, ρ, htop, hg, hobs⟩ := hcov g'
  have hmaps : MapsTo ((σ1 g1).prodMap (σ2 g2)) (prodSub T1 T2) (prodSub T1 T2) := by
    rintro z (hz | hz)
    · exact Or.inl ⟨hσ1 g1 hz.1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, hσ2 g2 hz.2⟩
  change VA.diagonal R L3 Finset.univ N.C act3 (n1 + n2 + step.degree) g' _ = _
  apply (rd N L3 (n1 + n2 + step.degree)).injective
  rw [rd_diagonal N L3 act3 σ3 hσ3 hN]
  have hw : rd N L3 (n1 + n2 + step.degree)
        (prodW R μ hμ L1 L2 L3 step M1 M2 N act1 act2 en n1 n2 _ rfl (x ⊗ₜ[R] y)) =
      canonicalProd R μ hμ step en n1 n2
        (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y) := by
    rw [rd_prodW]
    simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply]
    try rfl
  rw [hw]
  have nat := (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved.1 R Y3 Y3 (A1 ⊕ₗ A2) A3
    (X1 × X2) X3 (X1 × X2) X3 (prodSub T1 T2) T3 (prodSub T1 T2) T3
    ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3)
    ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3)
    New step step rfl rfl (fun _ => rfl) ρ htop ((σ1 g1).prodMap (σ2 g2)) hmaps (σ3 g')
    (hσ3 g') ((rhoCLE L1 g1).prod (rhoCLE L2 g2)) (rhoCLE L3 g') (fun z v => hg z v)
    (fun u v => hobs u v) (Fintype.card New) en (n1 + n2) rfl)
  have h2 := LinearMap.congr_fun nat (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1)
    (CellSteps.obsSpace L2) (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y))
  simp only [LinearMap.comp_apply, pairCast_rfl, LinearEquiv.refl_toLinearMap,
    TensorProduct.map_id, LinearMap.id_apply] at h2
  refine h2.trans (congrArg (step.canonical en (n1 + n2)) ?_)
  have natp := (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.proved.1 R Y1 Y2 Y3
    A1 A2 X1 X2 X1 X2 μ hμ T1 T2 T1 T2 (CellSteps.obsSpace L1) (CellSteps.obsSpace L2)
    (CellSteps.obsSpace L1) (CellSteps.obsSpace L2) (σ1 g1) (hσ1 g1) (σ2 g2) (hσ2 g2) hmaps
    (rhoCLE L1 g1) (rhoCLE L2 g2) n1 n2)
  have h3 := LinearMap.congr_fun natp
    (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h3
  refine h3.symm.trans (congrArg _ ?_)
  have hx := rd_diagonal M1 L1 act1 σ1 hσ1 hM1 n1 g1 (VA.fixedVal R L1 Finset.univ M1.C act1 n1 x)
  have hy := rd_diagonal M2 L2 act2 σ2 hσ2 hM2 n2 g2 (VA.fixedVal R L2 Finset.univ M2.C act2 n2 y)
  rw [VA.fixedVal_invariant] at hx hy
  exact congrArg₂ (· ⊗ₜ[R] ·) hx.symm hy.symm

variable (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1))
  (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2)) (σ3 : GA.Gamma L3 Finset.univ → C(X3, X3))
  (hS : StepSymmProd L1 L2 L3 σ1 σ2 σ3 step)
  (hM1 : ∀ g, M1.Induced M1 (σ1 g) (act1 g)) (hM2 : ∀ g, M2.Induced M2 (σ2 g) (act2 g))
  (hN : ∀ g, N.Induced N (σ3 g) (act3 g))

/-- The component of the product map in chain degrees `(n1, n2)`, before the sign. -/
def prodCore (n1 n2 m : ℕ) (h : n1 + n2 + step.degree = m) :
    (VA.fixedChains R L1 Finset.univ M1.C act1).X n1 ⊗[R]
        (VA.fixedChains R L2 Finset.univ M2.C act2).X n2 →ₗ[R]
      (VA.fixedChains R L3 Finset.univ N.C act3).X m :=
  LinearMap.codRestrict (VA.fixedPart R L3 Finset.univ N.C act3 m)
    (prodW R μ hμ L1 L2 L3 step M1 M2 N act1 act2 en n1 n2 m h) (fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | tmul x y =>
        exact prodW_mem R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN
          n1 n2 m h x y
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb)

theorem readFixed_prodCore (n1 n2 m : ℕ) (h : n1 + n2 + step.degree = m)
    (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X n1)
    (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X n2) :
    readFixed L3 N act3 m (prodCore R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS
        hM1 hM2 hN n1 n2 m h (x ⊗ₜ[R] y)) =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (step.canonical en (n1 + n2) (prodPre R μ hμ T1 T2 n1 n2 (CellSteps.obsSpace L1)
          (CellSteps.obsSpace L2)
          (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y))) := by
  exact (readFixed_codRestrict L3 N act3 m _ _ _).trans
    (rd_prodW R μ hμ L1 L2 L3 step M1 M2 N act1 act2 en n1 n2 m h x y)

end Core

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

end
