import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Basic
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.ObsChart
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic

/-! # Point lemmas for the enlargement comparison (Pardon, (5.1.2)) -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.PointLemmas

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

/-- Orientation sections over a boundary point vanish. -/
theorem section_point_subsingleton {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (p : X) (hp : p ∈ B)
    (hc : IsCompact ({p} : Set X)) :
    Subsingleton ((orientationSections O B).obj ⟨{p}, hc⟩) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.stalk_subsingleton O B p hp

/-- A section over a point is determined by its value. -/
theorem valueAt_point_injective {X R : Type} [TopologicalSpace X] [T2Space X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (p : X) (hc : IsCompact ({p} : Set X)) :
    Function.Injective (valueAt O B ⟨{p}, hc⟩ p rfl).hom := by
  intro a b h
  have r1 : (orientationSections O B).res ⟨{p}, hc⟩ ⟨{p}, hc⟩ (Set.Subset.refl _) = 𝟙 _ :=
    (orientationSections O B).res_id _
  have v : ∀ c, (valueAt O B ⟨{p}, hc⟩ p rfl).hom c =
      (HA.aroundStalkMap (vanishingIncl O B) {p}).hom c := by
    intro c
    change (HA.aroundStalkMap (vanishingIncl O B) {p}).hom
      (((orientationSections O B).res ⟨{p}, hc⟩ ⟨{p}, hc⟩ (Set.Subset.refl _)).hom c) = _
    rw [r1]
    rfl
  exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.around_vanishing_injective
    O B p ((v a).symm.trans (h.trans (v b)))

/-- An injective pairing with a free rank one second factor cancels that factor. -/
theorem tensor_cancel {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (T : TensorProduct R M N →ₗ[R] P) (hT : Function.Injective T) (φ : N ≃ₗ[R] R) (a b : M)
    (H : ∀ v : N, T (a ⊗ₜ[R] v) = T (b ⊗ₜ[R] v)) : a = b := by
  have hb := hT (H (φ.symm 1))
  have h := congrArg (fun t => TensorProduct.rid R M
    (TensorProduct.map LinearMap.id φ.toLinearMap t)) hb
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] using h

/-- The point cross product with the obstruction directions is injective at interior points. -/
theorem pointCross_obs_injective {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (l : HA.RelativeShuffleLeibniz R) (J : Finset ι) (y : A.Regular J)
    (hy : y.val ∉ A.charts.bd J) :
    Function.Injective (HA.pointCross R l y (0 : GA.E A.lab (Finset.univ \ J)) (GA.regDim A J)
      (GA.dimE A.lab (Finset.univ \ J))) := by
  obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart A J y hy
  obtain ⟨_, f, hf⟩ := ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.ObsChart.exists_obs_chart
    A.lab (Finset.univ \ J)
  exact (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso (R := R) l y
    (0 : GA.E A.lab (Finset.univ \ J)) (GA.regDim A J) (GA.dimE A.lab (Finset.univ \ J)) e f he
    hf).injective

/-- The point cross product with the obstruction directions cancels at interior points. -/
theorem cross_obs_cancel {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (l : HA.RelativeShuffleLeibniz R) (J : Finset ι) (y : A.Regular J) (hy : y.val ∉ A.charts.bd J)
    (a b : HA.pointH R y (GA.regDim A J))
    (H : ∀ v : HA.pointH R (0 : GA.E A.lab (Finset.univ \ J)) (GA.dimE A.lab (Finset.univ \ J)),
      HA.pointCross R l y (0 : GA.E A.lab (Finset.univ \ J)) (GA.regDim A J)
          (GA.dimE A.lab (Finset.univ \ J)) (a ⊗ₜ[R] v) =
        HA.pointCross R l y (0 : GA.E A.lab (Finset.univ \ J)) (GA.regDim A J)
          (GA.dimE A.lab (Finset.univ \ J)) (b ⊗ₜ[R] v)) :
    a = b := by
  obtain ⟨φ⟩ : Nonempty (HA.pointH R (0 : GA.E A.lab (Finset.univ \ J))
      (GA.dimE A.lab (Finset.univ \ J)) ≃ₗ[R] R) :=
    ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ J) R
  exact tensor_cancel _ (pointCross_obs_injective A R l J y hy) φ a b H

/-- Restriction of an identification applied to a homology class. -/
theorem res_zerothMap_class {X R : Type} [TopologicalSpace X] [CommRing R]
    {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (K P : KSet X)
    (hPK : P.1 ⊆ K.1) (w : (F.obj K).cycles 0) :
    (G.res K P hPK).hom ((zerothMap j K).hom (((F.obj K).homologyπ 0).hom w)) =
      (zerothMap j P).hom (((F.obj P).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (F.res K P hPK) 0).hom w)) := by
  have n : (HomologicalComplex.homologyMap (F.res K P hPK) 0).hom
        (((F.obj K).homologyπ 0).hom w) =
      ((F.obj P).homologyπ 0).hom ((HomologicalComplex.cyclesMap (F.res K P hPK) 0).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (F.res K P hPK) 0) w
  rw [← n]
  exact (ConcreteCategory.congr_hom
    (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res j K P hPK) _).symm

/-- A relation `w = E (x ⊗ z)` between cycles is preserved by compatible chain maps. -/
theorem restrict_exterior_relation {R : Type} [CommRing R]
    {C C' D D' V : HA.ComplexOf R} (ρ : C ⟶ C') (r : D ⟶ D')
    (E : HA.tensorCx D V ⟶ C) (E' : HA.tensorCx D' V ⟶ C')
    (hE : HA.tensorMap r (𝟙 V) ≫ E' = E ≫ ρ)
    (x : D.cycles 0) (z : V.cycles 0) (w : C.cycles 0)
    (hw : (C.iCycles 0).hom w = (E.f 0).hom (HA.tensorIn D V 0 0 0 (by omega)
      ((D.iCycles 0).hom x ⊗ₜ[R] (V.iCycles 0).hom z))) :
    (C'.iCycles 0).hom ((HomologicalComplex.cyclesMap ρ 0).hom w) =
      (E'.f 0).hom (HA.tensorIn D' V 0 0 0 (by omega)
        ((D'.iCycles 0).hom ((HomologicalComplex.cyclesMap r 0).hom x) ⊗ₜ[R]
          (V.iCycles 0).hom z)) := by
  have i1 : (C'.iCycles 0).hom ((HomologicalComplex.cyclesMap ρ 0).hom w) =
      (ρ.f 0).hom ((C.iCycles 0).hom w) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ρ 0) w
  have i2 : (D'.iCycles 0).hom ((HomologicalComplex.cyclesMap r 0).hom x) =
      (r.f 0).hom ((D.iCycles 0).hom x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i r 0) x
  rw [i1, i2, hw]
  have s := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hE 0)
    (HA.tensorIn D V 0 0 0 (by omega) ((D.iCycles 0).hom x ⊗ₜ[R] (V.iCycles 0).hom z))
  refine s.symm.trans (congrArg (E'.f 0).hom ?_)
  exact HA.tensorMapAux_in r (𝟙 V) 0 0 0 (by omega) _ _

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.PointLemmas
end
