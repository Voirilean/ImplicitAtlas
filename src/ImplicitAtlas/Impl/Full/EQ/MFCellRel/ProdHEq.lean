import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdStep

/-! Pardon, arXiv:1309.2370v6, §7.3: the Leibniz rule of a face step on one factor of a
product step, when the two targets are only propositionally equal strata. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
  (Matching timesRight timesLeft)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

section Prod
variable {I1 I1' I2 I2' K0 K0' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'} {Y2 : MFSet I2}
  {Y2' : MFSet I2'} {Z : MFSet K0} {Z' : MFSet K0'}
  {A1 A1' A2 A2' B B' X1 X1' X2 X2' V : Type} [TopologicalSpace X1] [TopologicalSpace X1']
  [TopologicalSpace X2] [TopologicalSpace X2'] [TopologicalSpace V]
  {T1 : Set X1} {T1' : Set X1'} {T2 : Set X2} {T2' : Set X2'} {U : Set V}
  {ι1 ι1' ι2 ι2' ι : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι1'] [Fintype ι1']
  [DecidableEq ι2] [Fintype ι2] [DecidableEq ι2'] [Fintype ι2'] [DecidableEq ι] [Fintype ι]
  {L1 : GA.Labels.{0,0} ι1} {L1' : GA.Labels.{0,0} ι1'} {L2 : GA.Labels.{0,0} ι2}
  {L2' : GA.Labels.{0,0} ι2'} {LB : GA.Labels.{0,0} ι}
  {Nf P : Type} [Fintype Nf] [Fintype P]
  {M1 : MFPairModel Y1 A1 T1 R} {M1' : MFPairModel Y1' A1' T1' R}
  {M2 : MFPairModel Y2 A2 T2 R} {M2' : MFPairModel Y2' A2' T2' R}
  {N3 : MFPairModel Z B U R}
  {act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C)}
  {act1' : GA.Gamma L1' Finset.univ → (M1'.C ⟶ M1'.C)}
  {act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C)}
  {act2' : GA.Gamma L2' Finset.univ → (M2'.C ⟶ M2'.C)}
  {act3 : GA.Gamma LB Finset.univ → (N3.C ⟶ N3.C)}
  {col1 col1' col2 col2' col3 : ℤ} {ε1 ε2 : ℕ → R}
  {μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex} {hμ : μ.Valid}
  {K : Type} {ι4 : K → Type} [∀ k, DecidableEq (ι4 k)] [∀ k, Fintype (ι4 k)]
  {LB4 : ∀ k, GA.Labels.{0,0} (ι4 k)} {V4 : K → Type} [∀ k, TopologicalSpace (V4 k)]
  {U4 : ∀ k, Set (V4 k)} {N4 : ∀ k, MFPairModel Z' B' (U4 k) R}
  {act4 : ∀ k, GA.Gamma (LB4 k) Finset.univ → ((N4 k).C ⟶ (N4 k).C)} {col4 : K → ℤ}
  {P' Nf' : K → Type} [∀ k, Fintype (P' k)] [∀ k, Fintype (Nf' k)]

theorem prodL_chain_heq
    {μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex} {hμ' : μ'.Valid}
    {ψ : Z.toFaceIndex.Hom Z'.toFaceIndex} (hψ : ψ.Valid)
    {κf : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' (CellSteps.obsSpace L1)
      (CellSteps.obsSpace L1') Nf}
    {κp : StepData R Z Z (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB) P}
    {k k' : K} (hk : k = k')
    {κp' : StepData R Z' Z' (A1' ⊕ₗ A2) B' (X1' × X2) (V4 k') (prodSub T1' T2) (U4 k')
      ((CellSteps.obsSpace L1').prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace (LB4 k'))
      (P' k')}
    {κf' : StepData R Z Z' B B' V (V4 k) U (U4 k) (CellSteps.obsSpace LB)
      (CellSteps.obsSpace (LB4 k)) (Nf' k)}
    (F1 : ProdStepFormula μ hμ L1 L2 LB κp M1 M2 N3 act1 act2 act3 col1 col2 col3 ε1)
    (F2 : FixedStepFormula 0 LB (LB4 k) κf' N3 (N4 k) act3 (act4 k) col3 (col4 k))
    (G : FixedStepFormula 0 L1 L1' κf M1 M1' act1 act1' col1 col1')
    (H : ProdStepFormula μ' hμ' L1' L2 (LB4 k') κp' M1' M2 (N4 k') act1' act2 (act4 k')
      col1' col2 (col4 k') ε2)
    (hc : ψ.comp μ = μ'.comp (prodHom κf.φ (FaceIndex.Hom.id Y2.toFaceIndex)))
    (σ : Nf ⊕ P' k' ≃ P ⊕ Nf' k)
    (hm : HMatching ((timesRight (A2 := A2) κf T2 (CellSteps.obsSpace L2) Z Z' ψ hψ).comp κp')
      (κp.comp κf') σ)
    (s : R)
    (hε : ∀ q, ε2 q * (-1 : R) ^ (κf.degree * (q + (CellSteps.obsSpace L2).dim)) = s * ε1 q) :
    HEq (HA.tensorMap (G.comp ≫ (shiftCxZeroIso _).hom) (𝟙 _) ≫ H.comp)
      (s • (F1.comp ≫ F2.comp ≫ (shiftCxZeroIso _).hom)) := by
  subst hk
  exact heq_of_eq (prodL_chain hψ F1 F2 G H hc σ
    ⟨hm.1, hm.2.1, hm.2.2.1, fun x v v' hv => eq_of_heq (hm.2.2.2.1 x v v' hv),
      fun x v v' hv => eq_of_heq (hm.2.2.2.2 x v v' hv)⟩ s hε)

theorem prodR_chain_heq
    {μ' : (Y1.toFaceIndex.prod Y2'.toFaceIndex).Hom Z'.toFaceIndex} {hμ' : μ'.Valid}
    {ψ : Z.toFaceIndex.Hom Z'.toFaceIndex} (hψ : ψ.Valid)
    {κf : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' (CellSteps.obsSpace L2)
      (CellSteps.obsSpace L2') Nf}
    {κp : StepData R Z Z (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB) P}
    {k k' : K} (hk : k = k')
    {κp' : StepData R Z' Z' (A1 ⊕ₗ A2') B' (X1 × X2') (V4 k') (prodSub T1 T2') (U4 k')
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2')) (CellSteps.obsSpace (LB4 k'))
      (P' k')}
    {κf' : StepData R Z Z' B B' V (V4 k) U (U4 k) (CellSteps.obsSpace LB)
      (CellSteps.obsSpace (LB4 k)) (Nf' k)}
    (F1 : ProdStepFormula μ hμ L1 L2 LB κp M1 M2 N3 act1 act2 act3 col1 col2 col3 ε1)
    (F2 : FixedStepFormula 0 LB (LB4 k) κf' N3 (N4 k) act3 (act4 k) col3 (col4 k))
    (G : FixedStepFormula 0 L2 L2' κf M2 M2' act2 act2' col2 col2')
    (H : ProdStepFormula μ' hμ' L1 L2' (LB4 k') κp' M1 M2' (N4 k') act1 act2' (act4 k')
      col1 col2' (col4 k') ε2)
    (hc : ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κf.φ))
    (σ : Nf ⊕ P' k' ≃ P ⊕ Nf' k)
    (hm : HMatching ((timesLeft (A1 := A1) κf T1 (CellSteps.obsSpace L1) Z Z' ψ hψ).comp κp')
      (κp.comp κf') σ)
    (s : R)
    (hε : ∀ q, ε2 (q + κf.degree) = s * ε1 q) :
    HEq (HA.tensorMap (𝟙 _) (G.comp ≫ (shiftCxZeroIso _).hom) ≫ H.comp)
      (s • (F1.comp ≫ F2.comp ≫ (shiftCxZeroIso _).hom)) := by
  subst hk
  exact heq_of_eq (prodR_chain hψ F1 F2 G H hc σ
    ⟨hm.1, hm.2.1, hm.2.2.1, fun x v v' hv => eq_of_heq (hm.2.2.2.1 x v v' hv),
      fun x v v' hv => eq_of_heq (hm.2.2.2.2 x v v' hv)⟩ s hε)

end Prod

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
