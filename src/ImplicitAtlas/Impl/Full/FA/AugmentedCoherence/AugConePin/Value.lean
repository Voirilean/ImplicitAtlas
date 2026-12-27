import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueInterior
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueBoundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Cross

/-!
# The local description of the class of a cone cycle

For a global degree zero cycle `W` of the virtual cone, the section of `o_X` given by the
identification (4.3.2) of the class of `W` satisfies `IsConeValueAt` at every point, and it is
the only value doing so.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)

variable (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
  (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

include he hlo hja in
/-- **The local description of the section of a cone cycle**, as an equivalence. -/
theorem isConeValueAt_iff (x : X)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop) :
    IsConeValueAt A R h u W x int bdv ↔
      (∀ (I : Finset ι) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
          (hy : y.val ∉ A.charts.bd I) (w : GA.ObsLine A.lab I R)
          (c : GA.interiorLine A I y R), int I y p hy w c →
          (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
            (e I x y p (valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
              (coneSection A R h φ O ja W)) w) = c) ∧
      (∀ (I : Finset ι) (y : GA.BoundaryRegular A I)
          (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
          (w : GA.ObsLine A.lab I R) (c : GA.boundaryLine A I y.val y.property R),
          bdv I y p w c →
          (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
            (e I x y.val p (valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
              (coneSection A R h φ O ja W)) w) = c) := by
  have cancel : ∀ (I : Finset ι) (M : Type) [AddCommGroup M] [Module R M] (a b : M),
      (∀ v : GA.ObsLine A.lab (Finset.univ \ I) R, a ⊗ₜ[R] v = b ⊗ₜ[R] v) → a = b := by
    intro I M _ _ a b hab
    obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
    have h2 := congrArg (fun t => (TensorProduct.rid R M)
      (TensorProduct.map LinearMap.id fc.toLinearMap t)) (hab (fc.symm 1))
    simpa only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] using h2
  constructor
  · intro H
    constructor
    · intro I y p hy w c hint
      obtain ⟨hN, b, Wx, hWx, hres, hζ⟩ :=
        exists_interior A R h φ O u e ja W he hlo hja x I y p hy
      refine (cancel I _ _ _ fun v => ?_).symm
      obtain ⟨ζ, hz⟩ := hζ w v
      have h1 := H.1 I y p hy hN b Wx hWx hres w c hint v ζ hz
      have h2 := key_interior A R h φ O u e ja W hja x I y p hy hN b Wx hWx hres w v ζ hz
      exact (DiagPoint.cross_bij A R I u y hy).1 (h1.symm.trans h2)
    · intro I y p w c hbd
      obtain ⟨hM, a, Wx, hWx, hres, hζ⟩ :=
        exists_boundary A R h φ O u e ja W he hlo hja x I y p
      refine (cancel I _ _ _ fun v => ?_).symm
      obtain ⟨ζ, hz⟩ := hζ w v
      have h1 := H.2 I y p hM a Wx hWx hres w c hbd v ζ hz
      have h2 := key_boundary A R h φ O u e ja W he hlo hja x I y p hM a Wx hWx hres w v ζ hz
      have hb : GA.BoundaryRestrictionValid A := GA.boundaryRestrictionValid A
      exact (Pair.Squares.boundary_cross_bij A R hb u I y).1 (h1.symm.trans h2)
  · intro H
    constructor
    · intro I y p hy hN b Wx hWx hres w c hint v ζ hz
      rw [← H.1 I y p hy w c hint]
      exact key_interior A R h φ O u e ja W hja x I y p hy hN b Wx hWx hres w v ζ hz
    · intro I y p hM a Wx hWx hres w c hbd v ζ hz
      rw [← H.2 I y p w c hbd]
      exact key_boundary A R h φ O u e ja W he hlo hja x I y p hM a Wx hWx hres w v ζ hz

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
