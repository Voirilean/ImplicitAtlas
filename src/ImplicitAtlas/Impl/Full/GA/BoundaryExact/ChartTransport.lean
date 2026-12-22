import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.StalkIso
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.LineIso

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The boundary transport of Pardon (4.4.2) preserves sections and, in each
chart, acts by postcomposition with the comparison of orientation lines.
The same stalk map is used for both assertions. -/
theorem chartTransport {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    ∃ (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
      (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
        chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
      (∀ (U : Opens X) (a : O.openModule.obj U),
        IsSection Obd (Subtype.val ⁻¹' U.1 : Set ↥A.boundary)
          (fun x => τ x.val (HA.openGerm O.openModule U x.val.val x.property a))) ∧
      (∀ (x : ↥A.boundary) (I : Finset ι) (y' : (boundaryAtlas A h).Regular I)
          (hf : Foot A.transitions ∅ I y'.val.val (A.base x.val))
          (hfb : Foot (boundaryAtlas A h).transitions ∅ I y'.val ((boundaryAtlas A h).base x))
          (L : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y'.val.val, y'.property⟩ R),
        eb I x y' hfb (τ x ((e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)) =
          (β I y').toLinearMap ∘ₗ L) := by
  obtain ⟨τ, hτ, hsections⟩ := stalkIso A h O Obd e he eb heb
  obtain ⟨β, hcompare⟩ := lineIso A h O Obd e eb τ hτ
  exact ⟨τ, β, hsections, hcompare⟩

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
