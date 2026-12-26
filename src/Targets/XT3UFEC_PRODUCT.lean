import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory TopologicalSpace
open scoped TensorProduct

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem verify_XT3UFEC_PRODUCT :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
        (u : GA.NormalProductLaws A R) (u' : GA.NormalProductLaws (A.restrict S g) R)
        (I : Finset ↥S) (K : KSet X) (x : X) (hx : x ∈ K.1),
      ∀ (y : (A.restrict S g).Regular I)
        (p : GA.Foot (A.restrict S g).transitions ∅ I y.val ((A.restrict S g).base x))
        (hy : y.val ∉ (A.restrict S g).charts.bd I) (hyA : y.val ∉ A.charts.bd (GA.upSet S I))
        (hN : (chainIndex (chainShift (A.restrict S g))).f (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)) = 0)
        (hN' : (chainIndex (chainShift A)).f (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)) = 0)
        (c : (sliceChains (A.restrict S g) R I K).homology (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I)))
        (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles 0)
        (t : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homology (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
        (hk : (chainIndex (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) = 0),
        IsVectorFundamental R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) t →
        ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ 0).hom z =
          (((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendHomologyIso
            (chainIndex (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) hk).inv).hom t →
      ∀ (xc : ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).cycles 0),
        (((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).homologyπ 0).hom xc =
          (relVertexClass (A.restrict S g) R (unitsAt_restrict A S g R h) I K _ hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap (A.restrict S g) R I K) (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom c) →
      ∀ (w : ((virtualRel A R h).obj K).cycles 0),
        (((virtualRel A R h).obj K).iCycles 0).hom w =
          ((extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K).f 0).hom
            (HA.tensorIn ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0 (by omega)
              (((((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).iCycles 0).hom xc) ⊗ₜ[R]
                (((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom z))) →
      ∃ c' : (sliceChains A R (GA.upSet S I) K).homology (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I)),
        (((virtualRel A R h).obj K).homologyπ 0).hom w =
          (relVertexClass A R h (GA.upSet S I) K _ hN').hom
            ((HomologicalComplex.homologyMap (sliceChainMap A R (GA.upSet S I) K) (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I))).hom c') ∧
        ∀ (η : GA.ObsLine A.lab (GA.upSet S I) R →ₗ[R] GA.chartLine A (GA.upSet S I) y R),
          (∀ (w₁ : GA.ObsLine (A.restrict S g).lab I R) (v₁ : GA.ObsLine (A.restrict S g).lab (Finset.univ \ I) R),
            (HomologicalComplex.homologyMap
                (evalChains (A.restrict S g).lab Finset.univ _ (sliceChainAct (A.restrict S g) R I K)
                    (obsCross (A.restrict S g) R u' I w₁ v₁) ≫
                  toPoint (sliceSupport (A.restrict S g) I K) (y, 0) (slice_point_mem (A.restrict S g) I K x hx y p))
                (GA.regDim (A.restrict S g) I + GA.dimE (A.restrict S g).lab (Finset.univ \ I))).hom c =
              HA.pointCross R u'.leibniz y (0 : GA.E (A.restrict S g).lab (Finset.univ \ I))
                (GA.regDim (A.restrict S g) I) (GA.dimE (A.restrict S g).lab (Finset.univ \ I))
                ((eqToHom (GA.chartLine_of_not_bd (A.restrict S g) I y hy R)).hom
                  ((GA.UniversalIdent.kap g I y).symm
                    (η (obsReindex A.lab S I R w₁))) ⊗ₜ[R] v₁)) →
          ∀ (w₂ : GA.ObsLine A.lab (GA.upSet S I) R)
            (v₂ : GA.ObsLine A.lab (Finset.univ \ GA.upSet S I) R),
            (HomologicalComplex.homologyMap
                (evalChains A.lab Finset.univ _ (sliceChainAct A R (GA.upSet S I) K)
                    (obsCross A R u (GA.upSet S I) w₂ v₂) ≫
                  toPoint (sliceSupport A (GA.upSet S I) K) (y, 0)
                    (slice_point_mem A (GA.upSet S I) K x hx y (restrict_foot A S g p)))
                (GA.regDim A (GA.upSet S I) + GA.dimE A.lab (Finset.univ \ GA.upSet S I))).hom c' =
              HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ GA.upSet S I))
                (GA.regDim A (GA.upSet S I)) (GA.dimE A.lab (Finset.univ \ GA.upSet S I))
                ((eqToHom (GA.chartLine_of_not_bd A (GA.upSet S I) y hyA R)).hom (η w₂) ⊗ₜ[R] v₂) :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct.proved
