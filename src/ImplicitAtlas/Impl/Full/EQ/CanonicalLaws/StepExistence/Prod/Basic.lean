import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Diff
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Regrade
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic

/-! # Existence of the product step formula

The canonical product formula of a step, scaled by `ε n₂` on the chain degrees `(n₁, n₂)`, sends
pairs of invariant chains to invariant chains and satisfies the Koszul Leibniz rule.  It therefore
defines the map out of the tensor product of the two regraded fixed-chain complexes pinned by
`ProdStepFormula`. -/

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

theorem proved : Stmt_PROD := by
  intro R _ I1 I2 I3 Y1 Y2 Y3 A1 A2 A3 X1 X2 X3 _ _ _ T1 T2 T3 ι1 ι2 ι3 _ _ _ _ _ _ μ hμ
    L1 L2 L3 New _ step M1 M2 N act1 act2 act3 σ1 σ2 σ3 hS hM1 hM2 hN col1 col2 col3 ε hcol hε
  letI oA1 : LinearOrder A1 := M1.horiz.indexOrder
  letI oA2 : LinearOrder A2 := M2.horiz.indexOrder
  letI oA3 : LinearOrder A3 := N.horiz.indexOrder
  let en : Fin (Fintype.card New) ≃ New := (Fintype.equivFin New).symm
  have hD1 := fun n z => readFixed_d_succ L1 M1 act1 n z
  have hD2 := fun n z => readFixed_d_succ L2 M2 act2 n z
  have hD3 := fun n z => readFixed_d_succ L3 N act3 n z
  have hβ := regradeBi_leibniz (VA.fixedChains R L1 Finset.univ M1.C act1)
    (VA.fixedChains R L2 Finset.univ M2.C act2) (VA.fixedChains R L3 Finset.univ N.C act3)
    col1 col2 col3 step.degree hcol
    (prodF R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε)
    (prodF_pp R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD1 hD2 hD3 col1 hε)
    (prodF_zp R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD2 hD3 col1 hε)
    (prodF_pz R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD1 hD3)
    (prodF_00 R μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 en σ1 σ2 σ3 hS hM1 hM2 hN ε hD3)
  refine ⟨⟨hcol, tensorDesc _ hβ, ?_⟩⟩
  intro k en' n1 n2 x y
  obtain rfl : Fintype.card New = k := by simpa using (Fintype.card_congr en').symm
  have hen : step.canonical en (n1 + n2) = step.canonical en' (n1 + n2) :=
    ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.proved R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3
      (prodSub T1 T2) T3 ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2))
      (CellSteps.obsSpace L3) New step _ en en' (n1 + n2)
  change readFixed L3 N act3 (n1 + n2 + step.degree) _ =
    ε n2 • canonicalProd R μ hμ step en' n1 n2
      (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)
  rw [regradeBi_pinned (VA.fixedChains R L1 Finset.univ M1.C act1)
    (VA.fixedChains R L2 Finset.univ M2.C act2) (VA.fixedChains R L3 Finset.univ N.C act3)
    col1 col2 col3 step.degree hcol _ hβ n1 n2 x y, readFixed_prodF]
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply, hen]
  try rfl

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

end
