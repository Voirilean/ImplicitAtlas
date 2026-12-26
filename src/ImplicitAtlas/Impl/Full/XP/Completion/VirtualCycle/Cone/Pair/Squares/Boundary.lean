import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Interior
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Representative
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Cross
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Projection

/-!
# The second square of (4.4.4) at a point
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem square_proj (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
    (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (φ : VirtualCone A R h)
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)))
    (hjb : IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb) (y : X)
    (z : ((virtualAbs A R h).obj ⟨{y}, isCompact_singleton⟩).homology 0) :
    zerothMap jb ⟨{y}, isCompact_singleton⟩
        (HomologicalComplex.homologyMap
          (virtualProjection A R h φ ⟨{y}, isCompact_singleton⟩) 0 z) =
      (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app
        (op ⟨{y}, isCompact_singleton⟩) (zerothMap ja ⟨{y}, isCompact_singleton⟩ z) := by
  classical
  let Ky : KSet X := ⟨{y}, isCompact_singleton⟩
  by_cases hy : y ∈ A.boundary
  swap
  · have hKx : ∀ z ∈ Ky.1, z ∉ A.boundary := fun z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact hy
    have hs : Subsingleton (((virtualBoundary A R h).obj Ky).X 0) :=
      bd_subsingleton A R h Ky hKx (0 + 1)
    have hH : Subsingleton (((virtualBoundary A R h).obj Ky).homology 0) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a', rfl⟩ :=
        ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.π_surjective
          (C := (virtualBoundary A R h).obj Ky) 0 a
      obtain ⟨b', rfl⟩ :=
        ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.π_surjective
          (C := (virtualBoundary A R h).obj Ky) 0 b
      have hi := (ModuleCat.mono_iff_injective
        (((virtualBoundary A R h).obj Ky).iCycles 0)).1 inferInstance
      exact congrArg _ (hi (hs.elim _ _))
    have hsec : Subsingleton ((boundarySections A R Obd).obj Ky) :=
      ⟨fun a b => by
        obtain ⟨a', rfl⟩ := (hjb.1 Ky).2 a
        obtain ⟨b', rfl⟩ := (hjb.1 Ky).2 b
        exact congrArg _ (hH.elim _ _)⟩
    exact hsec.elim _ _
  obtain ⟨I, hyI⟩ := A.cover y
  have hv := vertex_bijective A R h O hlo u e he ja hja I y hyI
  obtain ⟨y0, hy0, p⟩ := hyI
  let y' : A.Regular I := ⟨y0, hy0⟩
  have hbd : y'.val ∈ A.charts.bd I :=
    (A.compatible.2.2.2.2.2.2 ∅ I y0 (A.base y) p).2 hy
  let yb : GA.BoundaryRegular A I := ⟨y', hbd⟩
  have hreg : 1 ≤ GA.regDim A I := by
    have := (A.regular_dimension I y0 hy0).2 hbd
    unfold GA.regDim
    omega
  let M : ℕ := GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)
  have hN := chainDeg_zero A I y'
  have hM1 : (chainIndex (chainShift A)).f (M + 1) = 0 := by
    have e1 : M + 1 = GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) := by
      dsimp only [M]
      omega
    rw [e1]
    exact hN
  have hM : (chainIndex (chainShift A)).f M = 1 := by
    change chainShift A - ((M + 1 : ℕ) : ℤ) = 0 at hM1
    change chainShift A - (M : ℤ) = 1
    omega
  obtain ⟨w, hw⟩ := hv.2 z
  obtain ⟨a, b, zP, ha, hzP, hπ⟩ := representative A R h hlo I y hy M hM hM1 w
  let zbd := HomologicalComplex.cyclesMap (virtualProjection A R h φ Ky) 0
    (HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram A R h Ky) I) 0 zP)
  have hproj : HomologicalComplex.homologyMap (virtualProjection A R h φ Ky) 0 z =
      (((virtualBoundary A R h).obj Ky).homologyπ 0) zbd := by
    have h1 : z = (((virtualAbs A R h).obj Ky).homologyπ 0)
        (HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram A R h Ky) I) 0 zP) := by
      refine hw.symm.trans ((congrArg _ hπ.symm).trans ?_)
      exact Stokes.map_pi0 (HA.vertexIncl (absDiagram A R h Ky) I) zP
    rw [h1]
    exact Stokes.map_pi0 (virtualProjection A R h φ Ky) _
  have hbdcyc : HEq ((((virtualBoundary A R h).obj Ky).iCycles 0).hom zbd)
      (((HA.vertexIncl (bdDiagram A R h Ky) I).f 1).hom
        (((boundaryChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hM).inv.hom
          (((boundarySliceChainMap A R I Ky).f M).hom a))) := by
    refine heq_of_eq ?_
    refine (Stokes.map_cycle0 _ _).trans ?_
    refine (congrArg _ (Stokes.map_cycle0 _ _)).trans ?_
    refine (congrArg _ (congrArg _ hzP)).trans ?_
    change ((HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app Ky).f 0
      (((φ.iso Ky).hom.f 0) ((HA.vertexIncl (absDiagram A R h Ky) I).f 0 _)) = _
    refine (congrArg _ (φ.vertex I Ky 0 _ _)).trans ?_
    exact HA.coneProj_apply ((virtualBoundaryArrow A R h).app Ky) 0 _ _
  obtain ⟨fI⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab I R
  obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
  let fx := evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I Ky)
      (obsCross A R u I (fI.symm 1) (fc.symm 1)) ≫
    toPoint (boundarySliceSupport A I Ky) (yb, 0)
      (boundarySlice_point_mem A I Ky y rfl yb p)
  have hcyc := DiagPoint.map_cycle _ _ fx a ha
  obtain ⟨ζ, hζ⟩ := lift_cycle (boundarySlicePair A R I yb) _ (fx.f M a) hcyc
  have habs := hja.2.2 I Ky (M + 1) M hM1 hM zP a b hzP y rfl yb p rfl
    (fI.symm 1) (fc.symm 1) ζ a HEq.rfl hζ
  have hbdry := hjb.2 I Ky M hM zbd a hbdcyc ⟨y, hy⟩ rfl yb p rfl
    (fI.symm 1) (fc.symm 1) ζ a HEq.rfl hζ
  have hs : zerothMap ja Ky (HomologicalComplex.homologyMap
        (HA.vertexIncl (absDiagram A R h Ky) I) 0
          ((((partialAbs A R I I).obj Ky).homologyπ 0).hom zP)) =
      zerothMap ja Ky z :=
    congrArg (zerothMap ja Ky) ((congrArg
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h Ky) I) 0) hπ).trans hw)
  have hboth := habs.symm.trans hbdry
  have hval := value_cancel _ (boundary_cross_bij A R hb u I yb).1
    (eqToHom (GA.chartLine_of_bd A I y' hbd R)).hom
    ((ConcreteCategory.isIso_iff_bijective
      (eqToHom (GA.chartLine_of_bd A I y' hbd R))).1 inferInstance).1
    (e I y y' p) fI fc _ _ hboth
  -- compare the two sections at the point of the boundary
  let x' : ↥A.boundary := ⟨y, hy⟩
  have rb : (boundarySections A R Obd).res Ky Ky (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ :=
    (boundarySections A R Obd).res_id _
  have ro : (orientationSections O ∅).res Ky Ky (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ :=
    (orientationSections O ∅).res_id _
  have inj : Function.Injective (boundaryValueAt A R Obd Ky x' rfl) := by
    intro s t hst
    unfold boundaryValueAt at hst
    have h1 := (GA.boundaryDirectIso A Obd x').injective hst
    have h2 : ((boundarySections A R Obd).res Ky Ky (Set.singleton_subset_iff.mpr rfl)).hom s =
        ((boundarySections A R Obd).res Ky Ky (Set.singleton_subset_iff.mpr rfl)).hom t := h1
    rw [rb] at h2
    exact h2
  have hv2 : ∀ t : (orientationSections O ∅).obj Ky,
      boundaryValueAt A R Obd Ky x' rfl
          ((HA.alphaToCompactMap (vanishingIncl O ∅ ≫
              GA.boundaryRestriction A hb O Obd e he eb heb)).app (op Ky) t) =
        GA.boundaryFiber A hb O Obd e he eb heb x' (valueAt O ∅ Ky y rfl t) := by
    intro t
    unfold boundaryValueAt
    have hv3 : valueAt O ∅ Ky y rfl t =
        (HA.aroundStalkMap (vanishingIncl O ∅) {y}).hom t := by
      unfold valueAt
      rw [ro, Category.id_comp]
      try rfl
    rw [rb, hv3]
    change GA.boundaryDirectIso A Obd x'
      ((HA.aroundStalkMap (vanishingIncl O ∅ ≫
        GA.boundaryRestriction A hb O Obd e he eb heb) {y}).hom t) = _
    rw [HA.aroundStalkMap_comp]
    exact GA.boundaryRestriction_stalk A hb O Obd e he eb heb x' _
  apply inj
  rw [hv2, hproj]
  have hval' : (GA.boundaryFiber A hb O Obd e he eb heb x').symm
      (boundaryValueAt A R Obd Ky x' rfl (zerothMap jb Ky
        ((((virtualBoundary A R h).obj Ky).homologyπ 0).hom zbd))) =
      valueAt O ∅ Ky y rfl (zerothMap ja Ky z) :=
    hval.symm.trans (congrArg _ hs)
  exact (LinearEquiv.symm_apply_eq _).1 hval'

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
