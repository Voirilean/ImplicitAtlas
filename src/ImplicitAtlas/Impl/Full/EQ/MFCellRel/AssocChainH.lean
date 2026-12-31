import ImplicitAtlas.Impl.Full.EQ.MFCellRel.AssocChain
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.CompStep

/-! Pardon, arXiv:1309.2370v6, §7.3: associativity of the product steps when the two composites
have their targets in one family, indexed by equal indices. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
  (Matching timesRight timesLeft)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc (assocData prodAssocLaw)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

section AssocH
variable {I1 I2 I3 J12 J23 J : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
  {Z12 : MFSet J12} {Z23 : MFSet J23} {Z : MFSet J}
  {A1 A2 A3 B12 B23 B X1 X2 X3 V12 V23 : Type} [TopologicalSpace X1]
  [TopologicalSpace X2] [TopologicalSpace X3] [TopologicalSpace V12] [TopologicalSpace V23]
  {T1 : Set X1} {T2 : Set X2} {T3 : Set X3} {U12 : Set V12} {U23 : Set V23}
  {ι1 ι2 ι3 ι12 ι23 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
  [DecidableEq ι3] [Fintype ι3] [DecidableEq ι12] [Fintype ι12] [DecidableEq ι23]
  [Fintype ι23]
  {L1 : GA.Labels.{0,0} ι1} {L2 : GA.Labels.{0,0} ι2} {L3 : GA.Labels.{0,0} ι3}
  {LB12 : GA.Labels.{0,0} ι12} {LB23 : GA.Labels.{0,0} ι23}
  {N12 N23 N3 N1 : Type} [Fintype N12] [Fintype N23] [Fintype N3] [Fintype N1]
  {M1 : MFPairModel Y1 A1 T1 R} {M2 : MFPairModel Y2 A2 T2 R} {M3 : MFPairModel Y3 A3 T3 R}
  {P12 : MFPairModel Z12 B12 U12 R} {P23 : MFPairModel Z23 B23 U23 R}
  {act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C)}
  {act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C)}
  {act3 : GA.Gamma L3 Finset.univ → (M3.C ⟶ M3.C)}
  {act12 : GA.Gamma LB12 Finset.univ → (P12.C ⟶ P12.C)}
  {act23 : GA.Gamma LB23 Finset.univ → (P23.C ⟶ P23.C)}
  {col1 col2 col3 col12 col23 : ℤ} {ε12 ε23 ε3 ε1 : ℕ → R}
  {μ12 : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z12.toFaceIndex} {h12 : μ12.Valid}
  {μ23 : (Y2.toFaceIndex.prod Y3.toFaceIndex).Hom Z23.toFaceIndex} {h23 : μ23.Valid}
  {ν : (Z12.toFaceIndex.prod Y3.toFaceIndex).Hom Z.toFaceIndex} {hν : ν.Valid}
  {ν' : (Y1.toFaceIndex.prod Z23.toFaceIndex).Hom Z.toFaceIndex} {hν' : ν'.Valid}
  {K : Type} {V4 : K → Type} [∀ k, TopologicalSpace (V4 k)] {U4 : ∀ k, Set (V4 k)}
  {ι4 : K → Type} [∀ k, DecidableEq (ι4 k)] [∀ k, Fintype (ι4 k)]
  {LB4 : ∀ k, GA.Labels.{0,0} (ι4 k)} {N4 : ∀ k, MFPairModel Z B (U4 k) R}
  {act4 : ∀ k, GA.Gamma (LB4 k) Finset.univ → ((N4 k).C ⟶ (N4 k).C)} {col4 : K → ℤ}

/-- `assoc_chain` with the targets of the two composites indexed by `k = k'`. -/
theorem assoc_chain_heq {k k' : K} (hk : k = k')
    {κ12 : StepData R Z12 Z12 (A1 ⊕ₗ A2) B12 (X1 × X2) V12 (prodSub T1 T2) U12
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB12) N12}
    {κ3 : StepData R Z Z (B12 ⊕ₗ A3) B (V12 × X3) (V4 k) (prodSub U12 T3) (U4 k)
      ((CellSteps.obsSpace LB12).prod (CellSteps.obsSpace L3)) (CellSteps.obsSpace (LB4 k)) N3}
    {κ23 : StepData R Z23 Z23 (A2 ⊕ₗ A3) B23 (X2 × X3) V23 (prodSub T2 T3) U23
      ((CellSteps.obsSpace L2).prod (CellSteps.obsSpace L3)) (CellSteps.obsSpace LB23) N23}
    {κ1 : StepData R Z Z (A1 ⊕ₗ B23) B (X1 × V23) (V4 k') (prodSub T1 U23) (U4 k')
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace LB23)) (CellSteps.obsSpace (LB4 k')) N1}
    (F12 : ProdStepFormula μ12 h12 L1 L2 LB12 κ12 M1 M2 P12 act1 act2 act12 col1 col2 col12 ε12)
    (F23 : ProdStepFormula μ23 h23 L2 L3 LB23 κ23 M2 M3 P23 act2 act3 act23 col2 col3 col23 ε23)
    (F3 : ProdStepFormula ν hν LB12 L3 (LB4 k) κ3 P12 M3 (N4 k) act12 act3 (act4 k) col12 col3
      (col4 k) ε3)
    (F1 : ProdStepFormula ν' hν' L1 LB23 (LB4 k') κ1 M1 P23 (N4 k') act1 act23 (act4 k') col1
      col23 (col4 k') ε1)
    (hc : (ν.comp (prodHom κ12.φ (FaceIndex.Hom.id Y3.toFaceIndex))).comp
        (prodHom μ12 (FaceIndex.Hom.id Y3.toFaceIndex)) =
      ((ν'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ23.φ)).comp
        (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) μ23)).comp
          (FaceIndex.assoc Y1.toFaceIndex Y2.toFaceIndex Y3.toFaceIndex))
    (σ : N12 ⊕ N3 ≃ Empty ⊕ (N23 ⊕ N1))
    (hm : letI := M1.horiz.indexOrder; letI := M2.horiz.indexOrder; letI := M3.horiz.indexOrder
      HMatching
      ((timesRight (A2 := A3) κ12 T3 (CellSteps.obsSpace L3) Z Z
        (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z)).comp κ3)
      ((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 (CellSteps.obsSpace L1)
        (CellSteps.obsSpace L2) (CellSteps.obsSpace L3) Z Z (FaceIndex.Hom.id Z.toFaceIndex)
        (valid_id Z)).comp
        ((timesLeft (A1 := A1) κ23 T1 (CellSteps.obsSpace L1) Z Z
          (FaceIndex.Hom.id Z.toFaceIndex) (valid_id Z)).comp κ1)) σ)
    (s : R)
    (hε : ∀ q r, ε3 r * ε12 q * (-1 : R) ^ (κ12.degree * (r + (CellSteps.obsSpace L3).dim)) =
      s * (ε1 (q + r + κ23.degree) * ε23 r)) :
    HEq (HA.tensorMap F12.comp (𝟙 _) ≫ F3.comp)
      (s • ((assocIso _ _ _).hom ≫ HA.tensorMap (𝟙 _) F23.comp ≫ F1.comp)) := by
  subst hk
  exact heq_of_eq (assoc_chain F12 F23 F3 F1 hc σ
    ⟨hm.1, hm.2.1, hm.2.2.1, fun x v v' hv => eq_of_heq (hm.2.2.2.1 x v v' hv),
      fun x v v' hv => eq_of_heq (hm.2.2.2.2 x v v' hv)⟩ s hε)

end AssocH

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
