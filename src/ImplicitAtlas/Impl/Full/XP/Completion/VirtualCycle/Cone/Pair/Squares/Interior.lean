import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points

/-!
# The first square at a point

At a boundary point the relative value vanishes.  At an interior point the relative class comes
from one diagonal slice, and the relative and absolute local descriptions read the same local
homology class, so their values agree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)

/-- A value is determined by its pairing with the two generators of the normal lines. -/
theorem value_cancel {R : Type} [CommRing R] {V W Vc L M H : Type}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup Vc] [Module R Vc]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H]
    (P : M ⊗[R] Vc →ₗ[R] H) (hP : Function.Injective P) (q : L →ₗ[R] M)
    (hq : Function.Injective q) (E : V ≃ₗ[R] (W →ₗ[R] L)) (fI : W ≃ₗ[R] R) (fc : Vc ≃ₗ[R] R)
    (a b : V)
    (h : P (q (E a (fI.symm 1)) ⊗ₜ[R] fc.symm 1) =
      P (q (E b (fI.symm 1)) ⊗ₜ[R] fc.symm 1)) : a = b := by
  have h2 := congrArg (fun t => (TensorProduct.rid R M)
    (TensorProduct.map LinearMap.id fc.toLinearMap t)) (hP h)
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] at h2
  have h3 := hq h2
  apply E.injective
  refine LinearMap.ext fun w => ?_
  have hw : w = fI w • fI.symm 1 := by
    apply fI.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hw, map_smul, map_smul, h3]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem valueAt_coeff {R : Type} [CommRing R] (O : GA.OrientationSystem X R) {B B' : Set X}
    (h : B' ⊆ B) (y : X)
    (t : (orientationSections O B).obj ⟨{y}, isCompact_singleton⟩) :
    valueAt O B' ⟨{y}, isCompact_singleton⟩ y rfl
        ((HA.alphaToCompactMap (coeffInclusion O h)).app (op ⟨{y}, isCompact_singleton⟩) t) =
      valueAt O B ⟨{y}, isCompact_singleton⟩ y rfl t := by
  have r1 : (orientationSections O B').res ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ := (orientationSections O B').res_id _
  have r2 : (orientationSections O B).res ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ := (orientationSections O B).res_id _
  unfold valueAt
  rw [r1, r2, Category.id_comp, Category.id_comp]
  exact around_incl_coeffInclusion O h y t

theorem square_incl (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hjr : IsRelativeOrientationIdentification A R h O u e jr)
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (φ : VirtualCone A R h) (y : X)
    (z : ((virtualRel A R h).obj ⟨{y}, isCompact_singleton⟩).homology 0) :
    zerothMap ja ⟨{y}, isCompact_singleton⟩
        (HomologicalComplex.homologyMap
          ((virtualIncl A R h).app ⟨{y}, isCompact_singleton⟩) 0 z) =
      (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app
        (op ⟨{y}, isCompact_singleton⟩) (zerothMap jr ⟨{y}, isCompact_singleton⟩ z) := by
  classical
  let Ky : KSet X := ⟨{y}, isCompact_singleton⟩
  by_cases hy : y ∈ A.boundary
  · haveI : Subsingleton ((orientationSections O A.boundary).obj Ky) :=
      DiagVanish.stalk_subsingleton O A.boundary y hy
    have hz : z = 0 := (hjr.1 Ky).1 (Subsingleton.elim _ _)
    subst hz
    refine (congrArg (zerothMap ja Ky)
      (map_zero (HomologicalComplex.homologyMap ((virtualIncl A R h).app Ky) 0).hom)).trans ?_
    refine (map_zero (zerothMap ja Ky).hom).trans ?_
    exact ((congrArg _ (map_zero (zerothMap jr Ky).hom)).trans (map_zero _)).symm
  have hKx : ∀ z ∈ Ky.1, z ∉ A.boundary := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hy
  obtain ⟨I, hyI⟩ := A.cover y
  have hv := vertex_bijective A R h O hlo u e he ja hja I y hyI
  obtain ⟨y0, hy0, p⟩ := hyI
  let y' : A.Regular I := ⟨y0, hy0⟩
  have hbd : y'.val ∉ A.charts.bd I := fun hb =>
    hy ((A.compatible.2.2.2.2.2.2 ∅ I y0 (A.base y) p).1 hb)
  have hN := chainDeg_zero A I y'
  obtain ⟨w, hw⟩ := hv.2 (HomologicalComplex.homologyMap ((virtualIncl A R h).app Ky) 0 z)
  obtain ⟨m, hm⟩ := (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.PI_bijective
    A R I I Ky hKx).2 w
  have hzm : z = HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h Ky) I) 0 m := by
    apply (incl_bijective A R h φ Ky hKx).1
    have hvi := congrArg (fun f => HomologicalComplex.homologyMap f 0)
      (virtualIncl_vertex A R h Ky I)
    simp only [HomologicalComplex.homologyMap_comp] at hvi
    have h1 := ConcreteCategory.congr_hom hvi m
    refine hw.symm.trans (Eq.trans ?_ h1.symm)
    exact congrArg (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h Ky) I) 0)
      hm.symm
  have hqi := ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d A R) h hlo I Ky).1
  have hb1 : Function.Bijective (HomologicalComplex.homologyMap (sliceChainMap A R I Ky)
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))) := by
    haveI := hqi
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (sliceChainMap A R I Ky)
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
  obtain ⟨c, hc⟩ := hb1.2 (((twistedChains A R I I Ky).extendHomologyIso
    (chainIndex (chainShift A)) hN).hom m)
  obtain ⟨b, hb, rfl⟩ := DiagPoint.cls_surj _ _ c
  have hminv : ((twistedChains A R I I Ky).extendHomologyIso
      (chainIndex (chainShift A)) hN).inv
        (HomologicalComplex.homologyMap (sliceChainMap A R I Ky) _ (DiagPoint.cls _ _ b hb)) =
      m := by
    rw [hc]
    exact ((twistedChains A R I I Ky).extendHomologyIso
      (chainIndex (chainShift A)) hN).hom_inv_id_apply m
  have hzc : relVertexClass A R h I Ky _ hN
      (HomologicalComplex.homologyMap (sliceChainMap A R I Ky) _ (DiagPoint.cls _ _ b hb)) =
      z := by
    refine Eq.trans ?_ hzm.symm
    exact congrArg (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h Ky) I) 0)
      hminv
  obtain ⟨zc, hzc1, hzc2⟩ := Stokes.ext_inv_cls (twistedChains A R I I Ky) (chainShift A) _
    hN _ (DiagPoint.map_cycle _ _ (sliceChainMap A R I Ky) b hb)
  have hmzc : m = (((partialRel A R I I).obj Ky).homologyπ 0) zc := by
    refine hminv.symm.trans (Eq.trans ?_ hzc2)
    exact congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap A R I Ky) b hb
      (DiagPoint.map_cycle _ _ _ b hb))
  let zy := HomologicalComplex.cyclesMap ((partialIncl A R I I).app Ky) 0 zc
  have hzy : ((partialAbs A R I I).obj Ky).iCycles 0 zy =
      ((0, ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I Ky).f _).hom b)) :
        ((boundaryK A R I I).obj Ky).X (0 + 1) × ((partialRel A R I I).obj Ky).X 0) :=
    (Stokes.map_cycle0 _ _).trans ((congrArg _ hzc1).trans (partialIncl_apply A R I I Ky 0 _))
  have hwzy : w = (((partialAbs A R I I).obj Ky).homologyπ 0) zy :=
    hm.symm.trans ((congrArg _ hmzc).trans (Stokes.map_pi0 ((partialIncl A R I I).app Ky) zc))
  have hs : zerothMap ja Ky (HomologicalComplex.homologyMap
        (HA.vertexIncl (absDiagram A R h Ky) I) 0
          ((((partialAbs A R I I).obj Ky).homologyπ 0).hom zy)) =
      zerothMap ja Ky (HomologicalComplex.homologyMap ((virtualIncl A R h).app Ky) 0 z) :=
    congrArg (zerothMap ja Ky) ((congrArg
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h Ky) I) 0)
        hwzy.symm).trans hw)
  obtain ⟨fI⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab I R
  obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
  let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I Ky)
      (obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
    toPoint (sliceSupport A I Ky) (y', 0) (slice_point_mem A I Ky y rfl y' p)
  have hcyc := DiagPoint.map_cycle _ _ fx b hb
  obtain ⟨ζ, hζ⟩ := lift_cycle (slicePair A R I y') _ (fx.f _ b) hcyc
  have habs := hja.2.1 I Ky _ hN zy 0 b hzy y rfl y' p hbd rfl (fI.symm 1) (fc.symm 1) ζ b
    HEq.rfl hζ
  have hrel := hjr.2 I Ky y rfl y' p hbd hN (DiagPoint.cls _ _ b hb) (fI.symm 1) (fc.symm 1)
  rw [hzc] at hrel
  have hfx : HomologicalComplex.homologyMap fx _ (DiagPoint.cls _ _ b hb) =
      (slicePair A R I y').homologyπ _ ζ :=
    (DiagPoint.map_cls _ _ fx b hb hcyc).trans
      (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.homologyπ_eq_cls R _ _ ζ _ hcyc
        hζ).symm
  have hboth := habs.symm.trans (hfx.symm.trans hrel)
  have hval := value_cancel _ (DiagPoint.cross_bij A R I u y' hbd).1
    (eqToHom (GA.chartLine_of_not_bd A I y' hbd R)).hom
    ((ConcreteCategory.isIso_iff_bijective
      (eqToHom (GA.chartLine_of_not_bd A I y' hbd R))).1 inferInstance).1
    (e I y y' p) fI fc _ _ hboth
  apply (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O y).1
  exact (congrArg _ hs.symm).trans
    (hval.trans (valueAt_coeff O (Set.empty_subset A.boundary) y _).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
