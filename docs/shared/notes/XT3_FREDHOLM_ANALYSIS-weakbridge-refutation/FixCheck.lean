import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction.Basic

/-! Local copy of the proposed repair of `FloerLocalCoefficients` (checked only). -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : FloerCylinderInput}
  {D : CylindricalEllipticData ι}

def FloerLocalCoefficientsFix (C : FloerConnectionData X) (U : Set PlaneCoord)
    (lift : PlaneCoord → PlaneCoord)
    (dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord))
    (S T : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)) (L : ChartFirstOrder ι) : Prop :=
  ∀ z ∈ U, ∀ P : FloerPatch X, lift z ∈ P.region →
    ∀ (v : X.target.E) (A : (ℝ × ℝ) →L[ℝ] X.target.E),
      let y := floerTS (lift z)
      let test := fun b => (S b).symm (X.fromCoords P.base (P.uCoord (lift b))
        (v + A (floerTS (dlift z (b - z)))))
      X.toCoords P.base (X.liftMap (lift z)) (T z (L.applySmooth test z)) =
        floerPrincipalValue C .trajectory P.base y v (fderiv ℝ (X.localMap P.base) y) A
          (floerTS (dlift z (planeDir 0)))

/-- The repaired test section does not see the integer part of `lift b`, so no continuity of
`lift` can be read off from it. -/
theorem fix_test_modPeriod (P : FloerPatch X) (lift : PlaneCoord → PlaneCoord)
    (m : PlaneCoord → ℤ) (S : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (g : PlaneCoord → X.target.E) :
    (fun b => (S b).symm (X.fromCoords P.base
      (P.uCoord (lift b + (m b : ℝ) • planeDir 0)) (g b))) =
    fun b => (S b).symm (X.fromCoords P.base (P.uCoord (lift b)) (g b)) := by
  funext b
  have h : P.uCoord (lift b + (m b : ℝ) • planeDir 0) = P.uCoord (lift b) := by
    show X.localChart P.base (X.liftMap (lift b + (m b : ℝ) • planeDir 0)) =
      X.localChart P.base (X.liftMap (lift b))
    rw [liftMap_zsmul']
  rw [h]

#print axioms fix_test_modPeriod

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Obstruction
end
