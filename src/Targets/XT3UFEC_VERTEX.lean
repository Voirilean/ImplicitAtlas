import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.VertexClass

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory TopologicalSpace
open scoped TensorProduct

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem verify_XT3UFEC_VERTEX :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (x : X), x ∈ A.regularImage I →
      ∀ hN : (chainIndex (chainShift A)).f (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0,
        Function.Surjective fun c : (sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) =>
          (relVertexClass A R h I ⟨{x}, isCompact_singleton⟩ _ hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c) :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.VertexClass.proved
