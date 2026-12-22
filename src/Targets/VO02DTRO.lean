import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I) :
    Impl.BoundaryExact.edgeLine A h R I y = (by
      let f : BoundaryRegular A I ≃ₜ (boundaryAtlas A h).Regular I :=
        { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
          invFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
          continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
      have hd : regDim (boundaryAtlas A h) I = regDim A I - 1 := by
        change (d - 1 + (dimE A.lab I : ℤ)).toNat = (d + (dimE A.lab I : ℤ)).toNat - 1
        omega
      have hn : y.val ∉ (boundaryAtlas A h).charts.bd I := by exact fun h0 => h0
      rw [chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R,
          chartLine_of_not_bd (boundaryAtlas A h) I y hn R]
      rw [show interiorLine (boundaryAtlas A h) I y R = HA.pointH R y (regDim A I - 1) from
        congrArg (HA.pointH R y) hd]
      exact HA.pointHomeomorph R f (⟨⟨y.val.val,y.property⟩,y.val.property⟩ : BoundaryRegular A I)
        (regDim A I - 1)) := rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)) :
    Impl.BoundaryExact.viaEdge A h O Obd e eb x I y p = (show O.fiber x.val ≃ₗ[R] Obd.fiber x from by
      have hf : Foot A.transitions ∅ I y.val.val (A.base x.val) := by
        obtain ⟨i,j,k⟩ := p
        exact ⟨i,j,congrArg Subtype.val k⟩
      exact (e I x.val ⟨y.val.val,y.property⟩ hf).trans
        ((LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R))
          (Impl.BoundaryExact.edgeLine A h R I y)).trans (eb I x y p).symm)) := rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    (x : ↥A.boundary) (I : Finset ι) (y z : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (q : Foot (boundaryAtlas A h).transitions ∅ I z.val ((boundaryAtlas A h).base x)) :
    Impl.BoundaryExact.viaEdge A h O Obd e eb x I y p =
      Impl.BoundaryExact.viaEdge A h O Obd e eb x I z q :=
  Impl.BoundaryExact.edgeOrbit A h O Obd e he eb heb x I y z p q

end ImplicitAtlas.Full.GA
end
