import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic

/-! Pardon, arXiv:1309.2370v6, §7.3: the obstruction identification of the two composites of the
product steps of a triple, for abstract steps. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace (timesRight timesLeft)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc (assocData)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

section
variable {R : Type} [CommRing R] {I1 I1' K0 K1 K2 : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
  {Z0 : MFSet K0} {Z1 : MFSet K1} {Z2 : MFSet K2}
  {A1 A1' A2 A'' X1 X1' X2 X'' : Type} [TopologicalSpace X1] [TopologicalSpace X1']
  [TopologicalSpace X2] [TopologicalSpace X''] {T1 : Set X1} {T1' : Set X1'} {T2 : Set X2}
  {T'' : Set X''} {F1 F1' F2 F'' : ObsSpace} {N N' : Type} [Fintype N] [Fintype N']

theorem obs_timesRight_comp (κ : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' F1 F1' N)
    (ψ : Z0.toFaceIndex.Hom Z1.toFaceIndex) (hψ : ψ.Valid)
    (κ' : StepData R Z1 Z2 (A1' ⊕ₗ A2) A'' (X1' × X2) X'' (prodSub T1' T2) T'' (F1'.prod F2)
      F'' N')
    (x : (F1.prod F2).V)
    (v : (m : N ⊕ N') → (((timesRight κ T2 F2 Z0 Z1 ψ hψ).comp κ').seed m).obs.V) :
    ((timesRight κ T2 F2 Z0 Z1 ψ hψ).comp κ').obsEquiv (x, v) =
      κ'.obsEquiv ((κ.obsEquiv (Prod.fst x, fun c => v (Sum.inl c)), Prod.snd x),
        fun c => v (Sum.inr c)) := rfl

end

section
variable {R : Type} [CommRing R] {I2 I2' K0 K1 K2 K3 : Type} {Y2 : MFSet I2} {Y2' : MFSet I2'}
  {Z0 : MFSet K0} {Z1 : MFSet K1} {Z2 : MFSet K2} {Z3 : MFSet K3}
  {A1 A2 A3 A2' A'' X1 X2 X3 X2' X'' : Type} [LinearOrder A1] [LinearOrder A2] [LinearOrder A3]
  [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3] [TopologicalSpace X2']
  [TopologicalSpace X''] {T1 : Set X1} {T2 : Set X2} {T3 : Set X3} {T2' : Set X2'}
  {T'' : Set X''} {F1 F2 F3 F2' F'' : ObsSpace} {N N' : Type} [Fintype N] [Fintype N']

theorem obs_assoc_timesLeft_comp (ψ : Z0.toFaceIndex.Hom Z1.toFaceIndex) (hψ : ψ.Valid)
    (κ : StepData R Y2 Y2' (A2 ⊕ₗ A3) A2' (X2 × X3) X2' (prodSub T2 T3) T2' (F2.prod F3) F2' N)
    (φ : Z1.toFaceIndex.Hom Z2.toFaceIndex) (hφ : φ.Valid)
    (κ' : StepData R Z2 Z3 (A1 ⊕ₗ A2') A'' (X1 × X2') X'' (prodSub T1 T2') T'' (F1.prod F2')
      F'' N')
    (x : ((F1.prod F2).prod F3).V)
    (v : (m : Empty ⊕ (N ⊕ N')) → (((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1
      F2 F3 Z0 Z1 ψ hψ).comp ((timesLeft κ T1 F1 Z1 Z2 φ hφ).comp κ')).seed m).obs.V) :
    ((assocData R (A1 := A1) (A2 := A2) (A3 := A3) T1 T2 T3 F1 F2 F3 Z0 Z1 ψ hψ).comp
        ((timesLeft κ T1 F1 Z1 Z2 φ hφ).comp κ')).obsEquiv (x, v) =
      κ'.obsEquiv ((Prod.fst (Prod.fst x),
          κ.obsEquiv ((Prod.snd (Prod.fst x), Prod.snd x), fun c => v (Sum.inr (Sum.inl c)))),
        fun c => v (Sum.inr (Sum.inr c))) := rfl

end

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
